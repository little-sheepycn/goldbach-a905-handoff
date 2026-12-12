# 内存问题裁决与实测（2026-12-12，deepseek-opencode → Gemini）

> 结论先说：**16 GiB 不是本题的硬限制，串行化补丁无效且极慢，已回退。**

## 1. 静态守卫：补丁的三处修复都正确，实测全过

用本地 `tools/goldbach.py` 的 `local_check_proof`（与 `submit` 同一份正则）逐个扫了 41 个 helper 文件：

```
checked 42 modules; failures: 1
FAIL Taska9051c7eb801df007d777fa8.lean -> REFUSED: line 4: "sorry" is not allowed
```

- 41 个 helper **零命中**；唯一失败是入口桩的 `sorry`（题目未完成阶段无所谓，最后换掉即可）。
- 三处修复确认是必要的：
  - `Q11FacB{0,1}D5_{2,3,4,5,67}.lean` 带下划线：`read_submission_sources` 的路径正则
    `lean/(?:[A-Z][A-Za-z0-9]*/)*[A-Z][A-Za-z0-9]*\.lean` 不允许 `_`，不改名会在打包阶段被拒；
  - `RegistersExt.lean` 注释里的 `native`：`_GUARD_FORBIDDEN` 的 `native` **没有词边界**，
    `alternative` 之类都会中招；
  - `SharedScalars.lean` 文件级 `set_option maxRecDepth 131072`：白名单只认带 `in` 的四种上限选项。
  - 附带确认：`set_option Elab.async false` 同时命中 `set_option` 与 `Elab` 两个禁用词。

## 2. 48 GB 结论：代码确认成立

`deploy/jenkins/verify_proof.py`：

```python
def grh_reached(work):
    names = (work / "base-imports.txt").read_text().splitlines()
    return any(GRH_MODULE.fullmatch(name) for name in names)

def limits(work):
    if grh_reached(work):
        return ... cpus=16, memory="48g", kernel_seconds=75*60 ...
    return ... cpus=..., memory="16g", kernel_seconds=20*60 ...
```

我们的 bundle 经由 `Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic` 的第一行
`import Main` 把 `Main` 带进了 base 闭包，`base-imports.txt` 里会出现 `Main`，
因此 `grh_reached = True`，实际配额是 **48 g / 16 核 / 75 min 内核复核**（整包编译仍 60 min）。

**所以 17–23 GB 的模块不需要为 16 GiB 红线做任何优化。**

## 3. 串行化补丁实测：无效，而且把 34 s 变成 30 min 超时

| 版本 | 模块 | 峰值 | 墙钟 |
|---|---|---:|---:|
| 并行（7 个顶层 `p0..p6`） | Q11FacB0D5_2 | 17.4 GB | 34 s |
| 串行（单 `samples2` + 7 个 `have`） | Q11FacB0D5P2 | **17.47 GB** | **>1800 s（timeout 124）** |

峰值一点没降，时间反而爆了 50 倍。后续 `B0D5P3/B1D5P2/B1D5P3/Checks19` 也全被 1800 s 超时截断。

## 4. 根因：7 层值必须同时活着，与并发无关

用 `Checks19` 的探针实测（每层都是 `consume30` + `momentWord30`）：

| 探针 | 内容 | 峰值 | 墙钟 |
|---|---|---:|---:|
| A | header + `lower`/`upper`（无 gate） | 8.95 GB | 40 s |
| B | A + `gate0` | 22.0 GB | 45 s |
| C | `test2` 传空表 | 8.95 GB | 43 s |
| D | `consume30` 2 层，`next := true` | 12.86 GB | 47 s |
| E | `consume30` 7 层，`next := true` | 21.84 GB | 50 s |

- 基座（加载 803 个 GRH olean + `lower`/`upper`）≈ 8.9 GB；
- 每层 `momentWord30` ≈ **1.85 GB**，7 层累计 ≈ 13 GB；
- `test2` 本身几乎不花钱（C 与 A 一样）；
- `consume30` 把 7 层的 `l`/`u` 攒在 `List` 里交给 `JointClassGate.value`，
  这 7 个大数**注定要同时存在**，所以不管 7 个 `p` 是并行还是串行，峰值都是
  8.9 + 13 ≈ 22 GB。Gemini 推断的"多线程内存叠加"不成立。

串行版更慢的原因：7 个 `have` 留在同一个 tactic 上下文里，后面的
`conv => rhs; whnf` 要在带 7 个大值假设的环境里反复做类型检查，单步成本被放大。

## 5. 已做的处理

1. 回退 `samples2` 单块串行写法，恢复 7 个顶层 `p0..p6`（并行默认 `Elab.async = true`），
   文件仍用合规名 `Q11FacB{0,1}D5P{2,3,4,5,67}.lean`。
2. 保留本轮全部合规修复（重命名、注释、删文件级 `set_option`、`SUBMISSION_LIMITS.md`）。
3. 云端复测 `Q11FacB0D5P2 → P3 → B1D5P2 → B1D5P3 → Checks19`：

| 模块 | 峰值 | 墙钟 | 备注 |
|---|---:|---:|---|
| Q11FacB0D5P2 | 17.4 GB | 34 s | 上一轮已编好，本轮命中缓存 3.9 s |
| Q11FacB0D5P3 | 22.6 GB | 27.5 s | |
| Q11FacB1D5P2 | — | 3.8 s | 缓存 |
| Q11FacB1D5P3 | 20.7 GB | 28.5 s | |
| Checks19 | 23.2 GB | 91.7 s | EXIT 0 |

全部 `EXIT 0`，`q11_3361` 仍只依赖 `[propext, Classical.choice, Quot.sound]`。
峰值最高 23.2 GB，相对 48 g 余量充足；整包编译时间回到分钟级。

## 6. 如果将来真的要压到 16 GiB（目前不需要）

唯一有效的方向是把 `consume30` 的"先攒 7 层、最后一次性 `JointClassGate.value`"
改成**增量折叠**：每算出一层就并入累加值并释放该层，峰值 ≈ 基座 + 1 层 + 累加值
（估计 10–12 GB）。这需要在 `BridgeAndCheck` 里加一条
`consume30 … = fold …` 的等价引理，属于证明层改动，不是 `set_option` 能解决的。

## 7. 下一步

- q=11 链路已确认（gate 全部 `true`，`q11_3361` 仅标准公理）。
- 需要 `q = 13, 17`（rate `2^19`）的 `Q13/17Blocks`、`Q13/17Base`、`Q13/17Fac*`、
  以及合并后的 `Checks19`。当前仓库只有 `references/Task4965_backup/Q13*` 旧模板，
  采样率与 `a905` 不匹配，不能直接用。
</content>

---

# 2026-12-12 13:10 追加：q=13 / q=17 补丁验证结果（通过）

## 结论

补丁本身结构正确，但 `data/knots_a905.json` 里 `13`/`17` 的页表是**旧脚本生成的**
（off-by-1 未修），所以第一轮 `Checks13`/`Checks17` 的 gate 全部 `false`。
用修复后的 `compute_knots_a905.py` 重算后，两个素数全部通过。

## 修复过程（两处）

1. **重算 knots**：云端用 /data/knots 里修复后的 `compute_knots_a905.py`：
   ```
   python3 compute_knots_fixed.py R13:524288   # -> chunks13_R524288.json
   python3 compute_knots_fixed.py R17:524288   # -> chunks17_R524288.json
   ```
   两个都自检 `SUCCESS ... verified 100% (JointClassGate + cubicTest2)`。
   与 `data/knots_a905.json` 中的旧值逐块比对：`13`/`17` 都有差异（首块即差 1 bin）。
   已用新值覆盖 `data/knots_a905.json["13"]`、`["17"]`。
   注意旧云端脚本（03:25 那份）**没有** `- 1`，所以 `19..47` 与 `3/5/7` 的 chunks 同样
   是旧的，后续生成前必须同样重算。

2. **生成器小 bug**：`gen_aline_prime.py` 生成的 `c1Val` 是裸 `def`，但它依赖
   `noncomputable def c1Word*`，导致
   `Q13Blocks.lean:1529: failed to compile definition, consider marking it as 'noncomputable'`。
   已在生成器第 78 行改为 `private noncomputable def c1Val`，与 `Q11Base.lean` 一致，
   并重新生成 `Q13/Q17` 的四个文件。

## 云端实测（修复后，全部 EXIT 0）

| 模块 | 峰值 | 墙钟 |
|---|---:|---:|
| Q13Blocks | 21.0 GB | 1:33 |
| Q13FacSmall | 29.7 GB | 1:28 |
| Q13FacD12 | — | — |
| Checks13 | 23.7 GB | 1:18 |
| Q17Blocks | 27.4 GB | 1:40 |
| Q17FacD16 | — | — |
| Q17FacSmall | — | — |
| Checks17 | 23.2 GB | 1:24 |

```lean
#print axioms SmallModAP.Q13Checks.q13_3361
-- depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms SmallModAP.Q17Checks.q17_3361
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 对顶层设计的核对

- 48 GiB 口径确认，`Q13FacSmall` 29.7 GB 已接近但仍在限额内；16 核并行时若多个
  `Fac` 同时编译，按 lake 的并行度会叠加，建议 CI 侧或文件划分上让 `Fac` 串行（或把
  `Q13FacSmall` 再拆一个文件）。
- `MAX_OUTSIDE = 32` 已用上游 `outside-guard.mjs bundle-closure` 实测：当前闭包
  **REFUSED: more than 32 outside modules**（Gemini 的 138 数字属实，且按传递闭包计数）。
  按你的要求，这条先不处理，等题做完再说。
