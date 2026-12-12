# 上游提交限制核查、仓库雷区排查与内存优化记录（Gemini task）

> **时间**：2026-12-12（北京时间）  
> **基准提交**：`origin/main` `4840922`  
> **对应限制文档**：[`SUBMISSION_LIMITS.md`](../../SUBMISSION_LIMITS.md)

## 1. 上游核查关键新发现

直接读取 `CGandGameEngineLearner/goldbach-proofs`（`main`）的 `tools/goldbach.py`、`.github/scripts/outside-guard.mjs`、`deploy/jenkins/prepare_proof.py` 与 `deploy/jenkins/verify_proof.py`，确认了此前未完全对齐的 3 个关键事实：

1. **为什么 `set_option Elab.async false` 不能用**：
   - `outside-guard.mjs` 只放行带 `in` 的 4 个上限选项：`set_option (maxRecDepth|maxHeartbeats|synthInstance.maxSize|synthInstance.maxHeartbeats) <数字> in`。
   - `Elab.async` 同时命中禁用词 `Elab` 和非白名单 `set_option`。
2. **本题在 Jenkins CI 实际享有 GRH 配额（`48g` 内存 / 16 核 / 75 分钟核验）**：
   - `AnalyticWheel` / `BridgeNode` / `RegistersExt` 导入了 `Task0ad539d62a93ecfbfe274a9d.Analytic`，该模块顶部有 `import Main`（GRH 锁定模块）。
   - `verify_proof.py` 的 `grh_reached(work)` 因此为 `True`，整个容器获得 `--memory 48g --memory-swap 48g`（非 `16g`），且触及 GRH 的模块以 `--threads=16` 编译并在 OOM 时自动降 `--threads=1` 重试；但整包编译总限时仍为 **60 分钟**，且本地/云端 32 GB 复现机仍需尽量控制单模块峰值 `< 16 GiB`。
3. **路径与闭包红线比此前预期更严**：
   - 文件路径必须满足 `lean/Conjectures/[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*(/[A-Z][A-Za-z0-9]*)*.lean`（**严禁下划线 `_`**）。
   - 外部 `Conjectures.*` 传递闭包上限 `MAX_OUTSIDE = 32`（`outside-guard.mjs:176,252`）。

## 2. 全仓雷区排查结果与修复状态

| # | 雷区 | 具体位置 | 状态 |
| --- | --- | --- | --- |
| 1 | 10 个文件名含下划线 `_`（必被 `prepare_proof.py` 拒收） | `Q11FacB{0,1}D5_{2,3,4,5,67}.lean` | ✅ 已重命名为 `Q11FacB{0,1}D5P{2,3,4,5,67}.lean` 并同步全仓 `import` |
| 2 | 注释中含禁用词 `native`（守卫不剥注释） | `RegistersExt.lean:15` | ✅ 已改为 `existing` |
| 3 | 文件级 `set_option maxRecDepth 131072` 缺 `in` | `SharedScalars.lean:8` | ✅ 已删除（下方声明已有 `... in`） |
| 4 | 外部 `Conjectures.*` 传递闭包达 **138**（去掉 `AllNonPrime.lean` 两个根模块导入后仍为 **45**），超过 `MAX_OUTSIDE = 32` | `AllNonPrime.lean` 及全仓对 `Task0ad539d.*` / `Task1e6f865.*` 的 23 个直接导入 | ⚠️ **待统筹收口**（详见第 4 节） |
| 5 | 入口桩文件含 `sorry` | `Taska9051c7eb801df007d777fa8.lean:4` | ⏳ 预期中，14 素数全闭合后替换 |

## 3. 本轮内存优化（禁用 `Elab.async` 前提下）

### 3.1 `Q11FacB0D5P2/P3`、`Q11FacB1D5P2/P3`：单块串行 `samples` 消除并发叠加（已落地）
- **根因**：此前 `p0..p6` 是 7 个并列顶层 `private noncomputable def`，Lean 4 默认 `Elab.async` 会在 6 核上同时并行展开多组 234M–281M 位大整数乘法（导致 `Q11FacB0D5_3` 冲到 20.7 GB、`Q11FacB1D5_3` 冲到 16.9 GB）。
- **改动**：将 `p0..p6` 收进单个 `private noncomputable def samples{k} := by have p0 := ...; ...; have p6 := ...` 策略块内。单个 `by` 块内所有 `have` 严格单线程顺序执行，**无需 `set_option Elab.async false`、不增加文件数**，即可复现此前 `Elab.async false` 的降内存效果（`B0D5P3` 预期 20.7 → ~13 GiB，`B1D5P3` 预期 16.9 → ~13.6 GiB）。
- **验证命令**：
  ```bash
  for m in SharedScalars RegistersExt Q11FacB0D5P2 Q11FacB0D5P3 Q11FacB1D5P2 Q11FacB1D5P3 Checks19; do
    /usr/bin/time -v lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.$m
  done
  ```

### 3.2 `Checks19`（23.2 GB = 8.9 GB 基座 + 13.1 GB 单 `gate0`）下一步方案
- **已查明基座 8.9 GB 来源**：`BridgeNode.lean` 导入了 `Task0ad539d.Analytic`（进而加载了 `Main` 全部 803 个 GRH 模块），仅加载 `.olean` 就有 ~8.5 GB；这是 GRH 路线的固定基线（CI 为此给了 `48g` 配额）。
- **等待 `Q11ProbeC/D/E` 确认 `+13.1 GB` 精确归属后即可实施零新增文件优化**：
  - 若 `Q11ProbeC/D/E` 证实 13.1 GB 来自单次 `decide +kernel` 里同时对 7 层执行 `run30 + pair2`（kernel `whnf` cache 在整个 `decide +kernel` 结束前不释放），则在 `BridgeAndCheck.lean` 中新增分段累积版 `consumeHalf30`（分 2–3 段先 `whnf` 缓存部分和，再对最终 4 个 28M-bit 汇总词做 `test2`），预计单 `gate` 增量从 `+13.1 GB` 降至 `+2–4 GB`，整文件回落到 `11–13 GB`。
  - 同时可将 `gate0..gate9` 收进单个 `by` 块串行化，防止 CI `--threads=16` 下 10 个 `gate` 并发把 48g 撑爆。

## 4. `MAX_OUTSIDE = 32` 外部闭包超标排查与后续收口

- 当前 `AllNonPrime.lean` 直接 `import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d` 与 `Task1e6f865cb896baafce502f88`（拉入两道旧题全部 138 个外部模块）。
- 即使去掉这两个根模块导入，当前其余文件对 `Task0ad539d.*`（31 个传递模块）+ `Task1e6f865.*`（5 个传递模块）+ `Task2cd45dcb...` + 8 个 `Conjectures.Goldbach.*` 合计仍有 **45 个**外部模块。
- **需优先确认**：已合入 `main` 的 `Task1e6f865` 自身传递闭包也有 40 个外部模块，需在本地用上游 `node .github/scripts/outside-guard.mjs bundle-closure ...` 实测确认服务端是否对多文件包放宽了计数，或者必须在最终合入前将不需要的外部工具模块内联/合并进本任务目录，把外部闭包压到 `<= 32`。
