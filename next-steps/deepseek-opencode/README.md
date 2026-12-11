# 角色：`deepseek-opencode`

> 接手时间：2026-12-11 14:40（北京时间）
> 依据：`AGENTS.md` 的多角色约定，以及 `next-steps/Gemini task/PLAN.md` 的三线收口计划。

## 1. 角色定位

- 本角色负责**继续执行** `next-steps/Gemini task/PLAN.md` 的工程落地，不改动已核验资产的数学结论。
- 工作顺序：**A 线（9 个素数 11…41）→ B 线（43,47）→ C 线（3,5,7）→ 入口合龙**。
- 所有新增的阶段性指令、进度与偏差记录写在 `next-steps/deepseek-opencode/`，并在
  `next-steps/SUMMARY.md` 的“角色索引”中登记。

## 2. 本角色执行日志

| 时间 | 动作 | 结果 |
|---|---|---|
| 14:40 | 应用 `goldbach-a905-handoff-audit-fixes.patch` | `eb7b871`，params JSON / 注释 / next-steps 已更新 |
| 14:45 | 开始 A 线 Step 1.1：适配 `AlgebraAll.lean` | 进行中 |

## 3. 约束（与 `AGENTS.md` 一致）

- Lean 4.36.0；禁止 `sorry`/`admit`/`axiom`/`native_decide`（入口桩除外，完成前不得提交）。
- 总文件数 ≤ 64，总包 ≤ 8 MiB，内存 ≤ 16 GiB，单文件编译 ≤ 30 min。
- 3/5/7 走独立分块模块，不并入 `SmallModAP.Good`。
- 严禁 `pkill -9 -x lean`；主仓提交只走 `python3 tools/goldbach.py submit`，严禁 `git push`。

## 4. 2026-12-11 16:40 进度（A 线 Step 1.1）

### 新增并编译通过

| 文件 | 内容 | 结果 |
|---|---|---|
| `CycloAlg.lean` | 把 `Task0ad539d/FactorAlgebra` 的 `ComponentCyclo` 代数框架（`Supported/height/coordinateWord/lowerCoeff/recurrence/factorization/remainder/coordinate_mul`）扩展到 `d=36,40`（`height` 放宽到 16），仍用 `decide +kernel` 校验小表 | **5 s / 7 GB 基线**，通过 |
| `AlgebraCyclo.lean` | `Cyclo30 + Plans30`：`Supported30` 20 个 d、9 个 prime shapes；新增 `plan15/18/20/36/40`（来自 `plans_a905.json`），`plan10` 复用 `IntegerPlans.plan10` | **96 s**，18000+ jobs，通过 |
| `AlgebraAll.lean` | 现在只是 `import AlgebraCyclo/AlgebraFactor/AlgebraTrace` 的薄壳 | — |

关键点：
- `baseMult_table` 不再对 `d=36/40` 做 1600×256 项的 `decide`，改用
  `CycloAlg.coordinate_mul`（`baseCoord = CycloAlg.coord` 由 `baseCoord_eq_coord` 桥接）；
  这样避开了单条 `decide` 需要 18.6 GB / 60 s 的内核内存墙。
- `diagonal30` 改为每个 shape `interval_cases c <;> interval_cases b <;> decide +kernel`
  （小规模有限验证），并加 `set_option maxHeartbeats 0`；不再依赖易错的 `subst`/`nlinarith` 模板。
- 4-bit 权重槽位：`entry` 绝对值最大为 16（d=40 的 φ=16），在 `positive30/negative30`
  生成时把 16 拆成 15+1；`j` 对 A 线仍 <16（B 线的 d=23 需要另改 8-bit）。

### 尚未通过：`AlgebraFactor.lean`（`FactorCyclo30`）

`AlgebraFactor` 仍是 4965 时代的旧 `FactorCyclo` 架构，与当前 `Task0ad539d/FactorAlgebra`
的 API 有 7 类错误：

1. `FactorMixer.difference` → 当前是 `TraceMachine.difference`（已机械替换）；
2. 本地 `packFin : List ℕ → ℕ` 与当前 `FactorMachine.run` 的
   `consume : (Fin h → ℕ) → α` 类型不符；
3. `unpackFin_packFin_list` / `read_reverse_ofFn` 等旧 List 证明被 Mathlib 版本变化打断
   （`Nat.shiftRight_add`、`List.getElem_reverse` 等 simp 形态改变）。

**建议下一步（按性价比）**：
- 直接复用当前 `Task1e6f865/AlgebraC2Cm.lean` 的 `CompositeAP.FactorCyclo2.packFin/unpackFin/unpackFin_packFin`
  （已是 Fin 基、与当前 `FactorMachine.run` 匹配），删除本文件里的旧 `packFin` 基础设施；
- 或按当前 `Task0ad539d/FactorAlgebra` 的 `PrimePowerAP.FactorCyclo`（`initialWord`/`initialCached`/`fromSamples`）
  重写 `FactorCyclo30` 的层推进部分；
- 之后 `AlgebraTrace`（`TraceTables30` + `TraceIdentities30`）才能编译。

### 生成/修复脚本（已随仓库提交）

- `make_gen_a905.py`：从 4965 模板生成 `scripts/gen_algebra_all_a905.py`（Good=9、plans、baseMult、entry 修正）；
- `make_cycloalg.py`：生成 `CycloAlg.lean`（扩展 Supported/height/lowerCoeff，含 d=36,40）；
- `scripts/fix_algebra.py`：生成后修正 `diagonal30`、`TraceMachine.difference`、`packFin` 包装；
- `scripts/split_algebra.py`：把 `AlgebraAll` 拆成 `AlgebraCyclo/AlgebraFactor/AlgebraTrace`。

## 5. 16:55 追加：`FactorCyclo30` 的 packFin 迁移试验（未完成）

尝试把旧版 list 基 `packFin` 换成当前 `AlgebraC2Cm` 的 Fin 基实现：

- 已用 `scripts/fix_factor.py` 把 `packFinAux/packFin/unpackFin/unpackFin_packFin/collect_read`
  整块替换为 `CompositeAP.FactorCyclo2` 风格的当前实现，并把 consume 恢复成
  `(packFin (bits…))`（Fin 基，与 `FactorMachine.run` 类型匹配）。
- 仍剩 8 处错误：
  1. `packFinAux_eq` 里的 `simp` 对 `PrimePowerAP.WordOps.packed` / `PrimePowerAP.Packing.word`
     的展开仍不干净（`unsolved goals`）；
  2. `initialWord30_eq` 的 `TraceMachine.difference_eq` 重写模式不匹配；
  3. `packedOutputsFrom1/1With` 的 `rw [collect_read …]` 模式不匹配；
  4. 结尾 `failed to synthesize instance`（`NeZero`/`Fin` 类）。
- **建议**：不要继续在旧文件上打补丁；直接 import
  `Conjectures.Cuts.Task1e6f865cb896baafce502f88.AlgebraC2Cm`，用
  `CompositeAP.FactorCyclo2.packFin/unpackFin/unpackFin_packFin/collect_read`
  为模板重写 `FactorCyclo30` 的层推进（约 300 行），或按当前
  `PrimePowerAP.FactorCyclo` 的 `initialCached/fromSamples` 架构重写。

> 当前 `AlgebraFactor.lean` / `AlgebraTrace.lean` 已同步到仓库供参考；它们**未编译通过**，
> 不影响已通过的 `CycloAlg` 与 `AlgebraCyclo`。

## 6. 2026-12-11 17:10：应用 `algebra-fix` 补丁后的两处适配

`Gemini task` 的 `goldbach-a905-handoff-algebra-fix.patch` 已用 `git am` 应用（提交 `db35cf5`）。
在本机工具链上另需两处小适配（已直接改在 `AlgebraFactor.lean`）：

1. `packed` 实际在 `PrimePowerAP.WordOps`（不是 `Packing`），文件头补
   `open PrimePowerAP.WordOps`，否则 `packFinAux_eq` 报 `Function expected at packed`；
2. 补丁里的 `dsimp only at hcoll` 在本文件的上下文已无 beta-redex，
   `dsimp` 会报 "made no progress"，改为 `try dsimp only at hcoll`。

> 注意：`AlgebraFactor.lean` / `AlgebraTrace.lean` 现在以补丁后的版本为准；
> **不要**再运行 `scripts/gen_algebra_all_a905.py` + `scripts/split_algebra.py` 覆盖它们
> （除非把补丁内容回写进生成器）。
