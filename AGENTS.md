# AGENTS.md — 接手开发必读

> **下一步执行指令与核验修正已放在 `next-steps/` 目录（按角色分目录存放，当前执行角色为 `deepseek-opencode`），开工前请务必先读：**
> 1. **[`next-steps/SUMMARY.md`](next-steps/SUMMARY.md)** — 本轮核验与修改总览与角色索引。
> 2. **[`next-steps/Gemini task/PLAN.md`](next-steps/Gemini%20task/PLAN.md)** — 三线收口（A: `11…41` / B: `43,47` / C: `3,5,7`）的精确执行步骤与文件数预算。
> 3. **[`next-steps/Gemini task/AUDIT_AND_FIXES.md`](next-steps/Gemini%20task/AUDIT_AND_FIXES.md)** — 已核验模块清单与本轮修正的错误/隐患。
> 4. **[`next-steps/deepseek-opencode/README.md`](next-steps/deepseek-opencode/README.md)** — 当前执行角色的定位、执行日志与约束。
>
> *多角色协作约定：后续其他角色新增阶段指令时，请存入 `next-steps/<角色名>/` 并在 `next-steps/SUMMARY.md` 更新索引。*

## 关键红线（防止踩坑）

1. **CI 硬约束**：Lean 4.36.0、禁止 `sorry`/`admit`/`axiom`/`native_decide`、总文件数 **≤ 64**（必须按 `next-steps/Gemini task/PLAN.md` §0 合并文件，禁止 14 素数各建 4 个文件）、总包 **≤ 8 MiB**、内存 **≤ 16 GiB**、单文件编译 **≤ 30 min**、Lean 内核 `Nat` 上限 **2^29 bit**。
2. **`q = 11, 13, 17` 的 Blocks**：**不能**复用 `PrimePowerAP.Q9Hist`（`q ∤ 9`）或 `Task1e6f865` 的 `Q33/39/51Blocks`（速率不对）；必须用 `CommonBands`（`rate = 2^19, r = 1`），模板看 `Task1e6f865/Q15Blocks.lean` 或 `references/Task4965_backup/Q12Blocks.lean`。
3. **脚本警告**：`scripts/gen_*.py`、`regen_parameters.py`、`patch_analytic_high_slabs.py`、`update_params_refmod.py`、`compute_plans.py` 仍是 `Task4965` 模板（硬编码 `params_4965.json`），**严禁直接运行覆盖 `lean/`**。
4. **C 线隔离**：`3, 5, 7` 走独立的 `L = 2^23` 分块模块（用 `MeshExt` 的 `2^20/2^21`），**不要并入 `SmallModAP.Good`**。
5. **构建与提交**：严禁 `pkill -9 -x lean`（会破坏依赖 `.olean`）；Goldbach 主仓提交只用 `python3 tools/goldbach.py submit`，严禁 `git push`。
