# `L-goldbach-cut-a9051c7eb801df007d777fa8` 核验与修正记录

> 核验时间：2026-12-11
> 核验范围：`lean/`（10 个文件）、`data/`（5 个 JSON）、`scripts/`（17 个脚本）、`README.md` 与 `docs/HANDOFF_Taska905_NEXT.md`。

## 1. 已验证通过的成果（可直接复用，勿轻易重写）

| 资产 | 核验结论 |
|---|---|
| `AllNonPrime.lean` + `Composites.lean` | ✅ 11 个非素数模数 `{9,15,21,25,27,33,35,39,45,49,51}` 完整 3361 证明，无 `sorry`/`axiom`/`native_decide`。 |
| `Slabs.lean` + `AnalyticHigh.lean` | ✅ 全部 25 个奇数模数的高段（GRH）3361 证明已通过，`Slabs.thr` 与 `Parameters.threshold` 逐项一致。 |
| `MeshExt.lean` + `RegistersExt.lean` | ✅ `2^20`/`2^21` 的 seed、`Covers`、`baseBin/capBin/startBin` 证书与 `table21`/`table20` 已编译通过。 |
| `Parameters.lean` + `GroupAll.lean` | ✅ 对 `Good = {11,13,17,19,23,29,31,37,41}` 编译通过（2.8 s / 34 s）；`pin_constants` 已改纯重写转发 `PrimePowerAP.Mesh.pin_constants`；`gapCapRate` 的 `477`/`955` 数学上界正确。 |
| `data/knots_a905.json` | ✅ 14 个素数全部对齐提频后的 `cellCount`（每 chunk 2048 格，总格数均覆盖 `cellCount`）。 |
| `data/group_cyclo_a905.json` + `data/plans_a905.json` | ✅ 14 个素数的循环分解与生成元经程序逐一验真；所有 `s3` 因子均在 `coord_words` 中，且不在 `Task0ad539d.FactorAlgebra` 与 `plan8/12/16` 中的阶 `[11,15,18,20,21,23,28,36,40]` 全部齐备。 |

## 2. 本轮发现并修正的错误与隐患

### 2.1 `data/params_a905_raw.json` 数据过期（已修正）
- **问题**：原文件仍保留提频前的旧参数（`q=3,5` 为 `2^19`，`q=7,11` 为 `2^18`，`q=13,17` 为 `2^17`，`cellCount` 为旧值），与 `Parameters.lean` 和 `knots_a905.json` 严重冲突。若后续生成器读取该文件会产出错误的 `rate`/`cellCount`。
- **修正**：已用与 `Mesh`/`MeshExt` 完全一致的精确整数 `atIndex` 算术更新 `data/params_a905_raw.json`，补齐 `gridDepth`/`baseBin`/`capBin`/`startBin`，并验证全部 14 个素数均满足 `topNode ≥ threshold`。

### 2.2 `README.md` §5.A.2 对 `q = 11, 13, 17` 的 Blocks 路线写错（已修正）
- **问题**：原 `README.md` 写“11,13,17：复用 `PrimePowerAP.Q9Hist`（refMod 9 / 2^19）”。这在数学上**不可行**：`11 ∤ 9`、`13 ∤ 9`、`17 ∤ 9`，不能用 `of_divisor30` 从 `Q9Hist` 聚合同余类；也不能像 `Task4965` 那样复用 `Task1e6f865` 的 `Q33/Q39/Q51Blocks`（它们的网格速率是 `2^18`/`2^17`，不是 `2^19`）。
- **修正**：`Q11Blocks`/`Q13Blocks`/`Q17Blocks` 必须直接基于 `CommonBands`（速率 `2^19`，分组步长 `r = 1`）构建，模板参考 `Task1e6f865/Q15Blocks.lean`（或 `references/Task4965_backup/Q12Blocks.lean`）。

### 2.3 忽略了平台 CI 的 64 文件硬上限（已补充到计划）
- **问题**：CI 限制单次提交总文件数 **≤ 64**（总大小 **≤ 8 MiB**）。若对 14 个素数机械拆成 `Q*Blocks` + `Q*Base` + `Q*Fac` + `Q*Checks`（56 个文件），加上公共模块（约 15 个）将达到 **~71 个文件，直接超限被拒**。
- **修正**：在 `next-steps/Gemini task/PLAN.md` 中固化了 **≤ 50 文件** 的合并布局（按速率合并 `Checks`，合并小型 `Base+Fac`，精简 `SharedScalars`）。

### 2.4 `Parameters.lean` 注释与跨线隔离提醒（已修正注释）
- `Parameters.lean` 中 `denFactor` 的注释原写“except `q = 43, 47` where `q` itself divides the wheel”，容易误解；实际原因是 `43, 47 ∤ W`，扩展轮子为 `W * q` 后密度分母为 `W * q`（非 `W * φ(q)`）。已修正注释（未改动任何证明项，编译结果不变）。
- **注意**：`Parameters.lean` 当前对 `3, 5, 7` 写了 `refMod => 9`（导致 `rate 3/5/7 = 2^19`，与 `gridDepth 3 = 21`、`gridDepth 5/7 = 20` 不一致）。对当前 `Good = {11..41}` 无影响，但 **C 线（3,5,7）严禁直接并入 `SmallModAP.Good`**，必须走独立的分块命名空间并使用 `MeshExt` 的 `2^20`/`2^21` 常量。
- `GroupAll.lean` 顶部 `s1/s2/s3/gen1/gen2/gen3` 仍有少量 `Task4965` 遗留偶数分支（如 `4, 8, 12, 16, 20, 24, 28`），不影响编译与正确性，但暂未包含 `43, 47`（B 线按需补充即可）。

### 2.5 `scripts/` 中多个 `gen_*.py` 仍是 `Task4965` 原版脚本（已标注警告）
- `gen_algebra_all.py`、`gen_analytic_wheel.py`、`gen_blocks_base_fac.py`、`gen_bridge_and_check.py`、`gen_group_all.py`、`regen_parameters.py`、`patch_analytic_high_slabs.py`、`update_params_refmod.py`、`compute_plans.py` 内部仍硬编码 `Task4965` 路径和 `params_4965.json`。
- **严禁直接运行它们覆盖 `lean/` 下已编译文件**；它们仅作代码模板参考，修改输入路径、包名和 `Good` 列表后再用。
