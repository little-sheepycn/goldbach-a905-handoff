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

---

# 2026-12-12 15:30 追加：q=19 打通，r=2 模板必须换

## 关键结论：2^18/2^17 档不能套用 Q11Blocks 模板

`gen_aline_prime.py` 最初直接把 `Q11Blocks.lean`（refMod 9、`B 7`、t 步长 128）改名生成
`Q19Blocks.lean`，结果 **单条 `b0` 就 >90 s 不结束**（整个文件 13 min 无进展，内存只有 0.8 GB
——是 kernel 在 `e30 19`/`permute30` 上退化，不是内存问题）。

原因：不同 refMod 的 band 分解不同：

| refMod | rate | `B k` | t 步长 | block 名 | 参考模板 |
|---|---:|---:|---:|---|---|
| 9  | `2^19` | `B 7` | 128 | `b{k}7` | `Q11Blocks.lean`（本仓） |
| 25 | `2^18` | `B 6` | 64  | `hb{k}7` | `references/Task4965_backup/Q19Blocks.lean` |
| 49 | `2^17` | `B 5` | 32  | `ub{k}7` | `Task1e6f865/Q35Blocks.lean`（但用 `CompositeAP.*` 基础设施，需要移植） |

r=2 模板与我们的 `PrimePowerAP`/`Block30`/`e30`/`permute30` **同名同构**，只需替换
`q`、`DirectMod`、`e_group2 (q := …) (r := 2)`，再追加本仓的 `Q{q}Base` 段即可。

## 已实现

`gen_aline_prime.py::gen_blocks_from_r2_ref`：从 Task4965 的 `Q19Blocks.lean` 复制 r=2 模板，
换 q 后追加 `Q{q}Base`（c1Word/c1Val/c1）。q=19 实测：

| 模块 | 峰值 | 墙钟 |
|---|---:|---:|
| Q19Blocks | 14.9 GB | 1:15 |
| Q19FacB0（未拆） | 47.9 GB | 1:16 |
| Q19FacB1（未拆） | **51.2 GB** | 1:13 |
| Checks19 | 16.7 GB | 0:53 |

`Checks19 EXIT 0` → **q=19 数学全链路已通**，只是 Fac 超 48 GB。

## Fac 拆分（按层）

把最大因子 `d = 9`（φ=6，每层 11 个 Toom-Cook 样本）拆成 `…BigL2`（layer1+layer2 样本）
和 `…BigL3`（layer3 样本 + layer4..7），中间用 `…Big.lean` 只做 import 转发。
小因子（d=1,3）留在 `…Small`。生成器已自动化这套拆分。

## 文件命名冲突（已修）

`gen_aline_prime.py` 生成的 `Checks{q}.lean` 在 q=19 时**覆盖了 q=11 的 `Checks19.lean`**
（q=11 的检查文件历史上叫 `Checks19`）。已把 q=11 的改名为 `Checks11.lean`（namespace 不变），
`Checks19.lean` 现在归 q=19。

## 待办

1. r=4（`31,37,41`）需要从 `Task1e6f865/Q35Blocks.lean` 移植 band 模板（`CompositeAP.*`
   → 本仓 `PrimePowerAP.*`，`Block2`→`Block30`，`e2`→`e30`，`permute2`→`permute30`）。
2. `q=23`（φ(11)=10，每层 19 样本）、`q=29`（φ(28)=12，每层 23 样本）按每样本 ~2 GB 估算，
   `BigL2/BigL3` 仍可能 38–46 GB，必要时再把样本对半分。
3. 文件数：当前 60 个模块，已接近 64；正式收口前必须按设计合并
   `Q11Fac*`（12→2）、`Bridge*`（4→1）、`SharedPins*`（5→1）等。


## 15:55 更新：q=19 拆分后实测（全部 EXIT 0）

| 模块 | 峰值 | 墙钟 |
|---|---:|---:|
| Q19FacB0Small | 16.0 GB | 1:16（首轮） |
| Q19FacB0BigL2 | 20.1 GB | 0:25（首轮） |
| Q19FacB0BigL3 | 40.3 GB | 0:43 |
| Q19FacB1Small | 16.1 GB | 0:23 |
| Q19FacB1BigL2 | 20.2 GB | 0:25 |
| Q19FacB1BigL3 | 39.1 GB | 0:44 |
| Checks19 | 16.7 GB | 0:53 |

```lean
#print axioms SmallModAP.Q19Checks.q19_3361
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

q=19 已闭环。注意 `BigL3` 已到 40 GB（48 g 余量 ~8 GB），
`q=23`（每层 19 样本）与 `q=29`（每层 23 样本）预计会超，需要把 L3 的样本再对半分。

---

# 2026-12-12 16:40 追加：q=23 撞上 48 GB 上限（需要架构决策）

## 实测

| 模块 | 峰值 | 墙钟 |
|---|---:|---:|
| Q23Blocks | 16.4 GB | 1:17 |
| Q23FacB0Small | 12.5 GB | 0:11 |
| Q23FacB0BigL2 | **61.8 GB** | 0:54 |
| Q23FacB0BigL3 | **105.2 GB** | 1:27 |

q=23 的 `d = 11`（φ=10）每层需要 `2·10−1 = 19` 个 Toom-Cook 样本，而 q=19 的
`d = 9`（φ=6）只有 11 个。实测内存近似随「样本数 × 坐标数」线性增长：

- q=19：11 样本 × 6 坐标 = 66 个乘积 → 40.3 GB（≈0.6 GB/乘积）
- q=23：19 样本 × 10 坐标 = 190 个乘积 → 61.8 GB（layer2）/ **105.2 GB（layer3）**；
  layer3 的样本是 `layer1 × layer2`，比 layer2 的 `layer1 × layer1` 更大，所以更高

按这个趋势：`q=29`（d=28，φ=12，23 样本）会到 **75–90 GB**，必然 OOM。

## 可行的两条路

1. **按坐标再拆**（不改数学）：`combineSamples30` 是 `listFin (fun r => …)`，每个坐标
   `r` 只依赖全部样本值（字面量，很便宜）和 `M.up r`/`M.down r` 的权重。
   把 φ(d) 个坐标对半拆成两个文件，再加一个文件用拼接引理组装 `List ℕ`，
   峰值大约减半（q=23 L2 → ~31 GB，q=29 → ~40 GB）。
   代价：每个 `Fac` 变成 4–6 个文件，文件数会进一步膨胀（现在已经 70 个模块，
   必须在收口前合并 `Q11Fac*`/`Bridge*`/`SharedPins*` 腾槽位）。

2. **减少样本数**（改数学）：`combineSamples30` 走的是「多项式插值」，
   样本数 = 2φ(d)−1。若改成两段乘法（例如把 d 分成互素因子）或用更省点的插值，
   可以把样本数降下来，但要重写 `sampleProd30`/`fromSampleProds30` 的证明。

## 结论

q=19 已闭环（40.3 GB，勉强在 48 GB 内）；q=23/29 需要先做上面二选一，
否则无法通过 CI 的 48 GB 限制。这属于代数层的决策，建议由 Gemini 定方案。
