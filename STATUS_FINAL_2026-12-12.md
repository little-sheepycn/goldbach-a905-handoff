# Task a905 停止归档（2026-12-12）

> 该题已由其他人完成，本工作树停止推进，作为过程记录与可复用资产保留。

## 1. 已经验证通过的成果

| 素数 | 主定理 | 峰值 | 墙钟 | 公理 |
|---|---|---:|---:|---|
| 11 | `SmallModAP.Q11Checks.q11_3361` | 23.2 GB (Checks11) | 91.7 s | `[propext, Classical.choice, Quot.sound]` |
| 13 | `SmallModAP.Q13Checks.q13_3361` | 23.7 GB | 78.4 s | 同上 |
| 17 | `SmallModAP.Q17Checks.q17_3361` | 23.2 GB | 83.9 s | 同上 |
| 19 | `SmallModAP.Q19Checks.q19_3361` | 40.3 GB（BigL3） | 53 s (Checks19) | 同上 |

- 11 个非素数模数的 3361 界（`AllNonPrime.lean`）与全部 25 个奇数模的高区（`AnalyticHigh`/`Slabs`）都在树内。
- 入口桩 `Taska9051c7eb801df007d777fa8.lean` 未填（题目已被他人完成，无需继续）。

## 2. 关键工程结论（可复用到同类题）

1. **CI 内存口径**：本题经 `Task0ad539d.Analytic` 触及 `Main`，`grh_reached = True`，
   Jenkins 实际给 **48 g / 16 核 / 75 min 内核复核**（`deploy/jenkins/verify_proof.py`）。
   16 GiB 不是本题红线；原先为压 16 GiB 做的 `Elab.async false` 补丁既违规（静态守卫禁
   `Elab`/`set_option`）又无效（见第 3 条），已回退。
2. **静态守卫**：`goldbach.py` 与 `outside-guard.mjs` 都禁 4 类以外 `set_option`、禁
   `native`（无词边界）、禁带下划线的模块路径。本树 42→71 个模块已全部清理过一遍，
   除入口桩 `sorry` 外零命中。
3. **串行化不等于省内存**：把 7 个顶层 `p0..p6` 收进一个 `by` 块后
   `Q11FacB0D5P2` 从 34 s/17.4 GB 变成 **30 min 超时/17.47 GB**；
   `Checks19` 的 gate 内存也证明是「基座 8.9 GB + 每层 ~1.85 GB」，
   与并发无关。
4. **rate 档的 band 模板不同**（本轮最大的坑）：
   - refMod 9（2^19）：`B 7`，t 步长 128，模板 = 本仓 `Q11Blocks`
   - refMod 25（2^18）：`B 6`，步长 64，模板 = `references/Task4965_backup/Q19Blocks`（含 `h_e` 桥）
   - refMod 49（2^17）：`B 5`，步长 32，模板 = `Task1e6f865/Q35Blocks`（`CompositeAP.*` 需移植）
   直接拿 `Q11Blocks` 改名会在 `e30/permute30` 上退化，13 分钟无进展。
5. **高 φ(d) 的内存墙**：`combineSamples30` 单次 `whnf` 会同时求值全部 φ(d) 个坐标，
   峰值 ≈ 样本数 × 坐标数。实测 q=19（11×6）40 GB、q=23（19×10）L2 61.8 GB / L3 105.2 GB。
   最后补丁 `FactorCoord.lean` 用 `combineCoord30` + `seqGate` 把坐标逐个串行求值，
   `Q23FacB0BigL2` 已从 61.8 GB 降到 **32.0 GB**（L3 正在验证时收到停止指令）。

## 3. 交付物清单

- `scripts/gen_aline_prime.py`：A 线素数生成器，支持
  - `--qs 13 17`：2^19 档（`Q{q}Blocks`+`FacSmall`+`FacD{maxd}`+`Checks{q}`）
  - `--qs 19 23 29`：2^18 档（r=2 模板 + 按奇偶/因子/层拆 `Fac`）
  - 自动遵守无下划线、无禁用词、`set_option ... in` 白名单
- `scripts/compute_knots_a905.py`：已修 off-by-1；云端配套 `fast_hist1.c` 已修 q=11/13/17 速率。
- `data/knots_a905.json`：`11,13,17,19,23,29,31,37,41` 全部用修复版重算并自检 100% 通过。
- `next-steps/deepseek-opencode/REPORT_2026-12-12_MEM_VERDICT.md`：逐次实测记录。
- `next-steps/Gemini task/`：Gemini 的路线图、顶层设计、提交限制文档。

## 4. 未完成部分（停止时状态）

- `q=23`：`Q23Blocks`、`FacB*Small`、`FacB0BigL2`（32 GB）已过；
  `FacB0BigL3` 的 `layer3..7` 刚加 `maxRecDepth` 修正，未及验证。
- `q=29` 及 `31/37/41`（r=4）、`43/47`（扩轮）、`3/5/7`（分块）未开始。
- 文件数 71 > 64，需要按顶层设计合并 `Q11Fac*`（12→2）、`Bridge*`（4→1）、
  `SharedPins*`（5→1）后才能满足提交预算。
- `outside-guard.mjs bundle-closure` 实测：当前外部闭包 > 32，会被 `REFUSED`，
  需要按设计 §3.1 收口（或在题目已完成的情况下不再处理）。

## 5. 复现命令（云端）

```bash
# 依赖
cd lean && lake exe cache get

# q=13 / 17
python3 scripts/gen_aline_prime.py --qs 13 17
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Checks13
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Checks17

# q=19
python3 scripts/gen_aline_prime.py --qs 19
lake build ...Q19Blocks ...Q19FacB0Small ...Q19FacB0BigL2 ...Q19FacB0BigL3 ...Checks19

# 公理检查
lake env lean --stdin <<< "import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Checks19
#print axioms SmallModAP.Q19Checks.q19_3361"
```
