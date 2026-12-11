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
