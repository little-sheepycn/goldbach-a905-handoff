# Task a905 后续全链路路线图与分工指南

> 角色：`Gemini task` | 基准提交：`92b24ac` + 本轮 `SharedScalars` / `AlgebraTrace` 修复 | 更新时间：2026-12-11

---

## 一、本轮故障根因与修复核对

### 1. `SharedScalars.lean`（4 处全部根治）
| 原报错 | 根因 | 修复方案 |
|---|---|---|
| `L22:19` `base_total30` 递归超限 & `L98:95` `next30` 递归超限 | `SP30 q 1` 与 `SmallModAP.refMod q`（14 分支 `match`）在 `isDefEq` 核对 `base_total` 时触发深层展开；而 `sp_eval_lt` 中直接对自由变量 `r0` 调用 `PackedPower.base_total r0` 已零错通过 | 删除多余的 `base_total30`；在 `next30` 的 `wide` 中先 `unfold SP30` + `generalize SmallModAP.refMod q = r0 at hprev ⊢`，再直接复用 `PackedPower.base_total r0` + `norm_num [PrimePowerAP.HistTile.bound]` |
| `L55:11` & `L57:19` `fromPrimePower1` `rw` 失败 | `Exact` 内部使用 `Nat.mod`（`.mod`），`Nat.mod_eq_of_lt` 使用 `%`（`HMod.hMod`），两者定义相等但语法不同，`rw` 无法匹配 | 改为显式 `have hmod : Nat.mod ... = ... := Nat.mod_eq_of_lt ...`，直接用 `hc.trans hmod` 与 `hmod2.symm` 闭合，彻底绕开 `rw` 模式匹配 |

### 2. `AlgebraTrace.lean`（3 处全部根治）
| 原报错 | 根因 | 修复方案 |
|---|---|---|
| `L604 / 606` `hp1_eq` / `hp2_eq` `omega` 失败 | `combinedData30` 中写的是 `Nat.mod ... 2`，`omega` 只识别 `%` 不识别 `Nat.mod` | 拆成 3 条干净的私有引理 `tagOf_div4 / tagOf_p1 / tagOf_p2`，先 `change decide (... % 2 = 1) = ...` 再 `unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega`（无需 `interval_cases d`） |
| `L607` `hval` 依赖 `dite` 重写报 `motive not type correct` | `layers p1 p2 h.1 h.2.1 d h.2.2` 的类型依赖于 `d / p1 / p2`，无法直接原地 `rw` 或 `generalize` | 引入局部全称辅助断言 `haux : ∀ d' p1' p2', d' = d → p1' = p1 → p2' = p2 → ...`，用 `rintro _ _ _ rfl rfl rfl` 一次性同步替换依赖项，再 `rw [dif_pos ⟨hp1, hp2, hd⟩]; simp only [FactorBasis.extend, dif_pos hj]` |
| `L662` `split_ifs` 分支 `h2` 命名错位 | `split_ifs` 自动命名分支顺序不透明 | 在 `combined30_eq` 与 `output30_eq` 两处均改为显式 `by_cases h1 : ... = 2 <;> by_cases h2 : ... = 2` 搭配 `simp only [if_pos/if_neg]` 与 `Or.inr h1 / Or.inr h2` |

---

## 二、当前进度盘点与 CI 预算

- **已编译通过（14/18 文件）**：`MeshRate`、`MeshExt`、`Parameters`、`Slabs`、`AnalyticHigh`、`Composites`、`AllNonPrime`、`GroupAll`、`RegistersExt`、`CycloAlg`、`AlgebraCyclo`、`AlgebraFactor`、`CompositeBand`、`Q11Blocks`。
- **本轮解堵（3 文件）**：`SharedScalars`、`AlgebraTrace`、`AlgebraAll`（4 行导出文件）。
- **排队验证（4 文件）**：`Q11BaseFac`（已在仓库）+ `q11-close.patch` 中的 `AnalyticWheel`、`BridgeAndCheck`、`Checks19`。

### 文件数与资源预算（红线：≤ 64 文件、≤ 8 MiB、≤ 16 GiB RAM、≤ 30 min）
| 板块 | 规划文件清单 | 文件数 | 备注 |
|---|---|---:|---|
| 公共基础与合数 | `MeshRate/Ext`, `Parameters`, `Slabs`, `AnalyticHigh`, `Composites`, `AllNonPrime`, `GroupAll`, `CycloAlg`, `AlgebraCyclo/Factor/Trace/All`, `SharedScalars`, `CompositeBand`, `AnalyticWheel`, `BridgeAndCheck` | 17 | `BridgeAndCheck` 已改用 `Task0ad539d` 原生寄存器，最终提交前若 B/C 线不用 `RegistersExt.lean`（364 KB）可安全移除 |
| **A 线（9 素数）** `11,13,17,19,23,29,31,37,41` | 9×`Q{q}Blocks` + 9×`Q{q}BaseFac` + 3×合并检查（`Checks19/18/17`） | 21 | 速率分桶：`2^19`（11/13/17）、`2^18`（19/23/29）、`2^17`（31/37/41） |
| **B 线（2 素数）** `43, 47` | `WheelAnalytic43_47`, `Algebra43_47`, `Q43/47Blocks`, `Q43/47BaseFac`, `Checks43_47` | 7 | `s3 = 42, 46`（`d = 23` 需 8-bit 槽位），独立命名空间不改 `Parameters.lean` |
| **C 线（3 小素数）** `3, 5, 7` | `ChunkedCore`, `Q3Checks`, `Q5Checks`, `Q7Checks`（含分块数据或拆 1–2 个数据文件） | 5–6 | `q=3` 用 `L=2^22`，`q=5,7` 用 `L=2^23`，复用 `AnalyticHigh` 高段 |
| 总装入口 | `AllPrimes.lean` + 最终 Cut 入口 | 2 | 汇总 A(9) + B(2) + C(3) + `AllNonPrime`（全部奇数 $3 \le q \le 52$） |
| **合计** | | **52–53** | 距离 64 上限留有 **11–12 个文件余量** |

---

## 三、五阶段推进路线图与并行分工

### Phase 1：打通 `q = 11` 端到端首闭环（当前最高优先）
- **`deepseek-opencode`（云端）**：
  1. 应用本补丁，依次编译 `SharedScalars` → `AlgebraTrace` → `AlgebraAll`（记录 `tables30` 内存；若 `s3=36,40` 偏高则拆成 `tables30_small/36/40`）。
  2. 编译 `Q11BaseFac`，实测 `box2..box7` 的 `conv => rhs; whnf` 峰值 RSS 与耗时。
  3. 合入 `q11-close.patch`，并行编译 `AnalyticWheel`、`BridgeAndCheck`，最后编译 `Checks19`。
- **`Gemini task`**：随时秒修云端日志中的类型细节；同时准备 A 线剩余 8 素数批量生成脚本。
- **里程碑 M1**：`Q11Checks.q11_3361` 零 `sorry` 通过，确认全链路单素数内存/耗时基线。

### Phase 2：A 线剩余 8 素数批量复制（预计最快提速段）
按速率分三批推进，每批由 `Gemini task` 生成 Lean 源码、`deepseek-opencode` 云端并行编译验证：
1. **Batch 2a（`rate = 2^19`）**：`q = 13, 17` → `Q13/17Blocks` + `Q13/17BaseFac` → 合并进 `Checks19.lean`。
2. **Batch 2b（`rate = 2^18`）**：`q = 19, 23, 29` → 复用 `Task4965_backup` 的 `Q19/23/29Blocks` 结构 + `a905` 新 knots → 合并进 `Checks18.lean`。
3. **Batch 2c（`rate = 2^17`）**：`q = 31, 37, 41` → 参照 `Task1e6f865` 的 `Q35/39/51Blocks` 结构 → 合并进 `Checks17.lean`。
- **里程碑 M2**：9 个 A 线素数全部通过 `3361` 定理。

### Phase 3：B 线（`q = 43, 47`）
- **`Gemini task`**：
  - 编写 `WheelAnalytic43_47.lean`（定义独立 `GoodB` 与 43/47 的 `errNum/endpointError/uniform/SharedPins`，**严禁修改 `Parameters.lean`** 以免破坏 A 线缓存）。
  - 编写 `Algebra43_47.lean`（支持 `s3 = 42, 46`，为 `d = 23` 启用 8-bit 槽位）。
  - 生成 `Q43/47Blocks`、`Q43/47BaseFac` 与 `Checks43_47.lean`。
- **`deepseek-opencode`**：云端编译并监控 `d = 23` 下的 `tables` 与 `whnf` 峰值内存。
- **里程碑 M3**：`q = 43, 47` 通过 `3361` 定理。

### Phase 4：C 线（`q = 3, 5, 7` 分块核心）
- **`Gemini task`**：编写 `ChunkedCore.lean`（`q=3` 用 `L=2^22`，`q=5,7` 用 `L=2^23`），并生成 `Q3/5/7` 的检查与边界衔接模块（复用 `AnalyticHigh`）。
- **`deepseek-opencode`**：云端实测大窗口分块校验的耗时与内存，必要时按块拆分以保持单模块 < 8 GiB。
- **里程碑 M4**：`q = 3, 5, 7` 通过 `3361` 定理。

### Phase 5：总装、瘦身与提交前 CI 压测
1. 编写总装定理：合并 A(9) + B(2) + C(3) 全部 14 个奇素数 + `AllNonPrime.lean`（全部奇合数 $9 \le q \le 51$），完整覆盖奇模 $3 \le q \le 52$、$x \ge 10^{12}$。
2. 清理冗余文件（如确认未引用的 `RegistersExt.lean`），全库扫描确认零 `sorry / admit / axiom / native_decide`。
3. 云端干净构建全量验证：总文件数 ≤ 64、总大小 ≤ 8 MiB、峰值 RSS ≤ 16 GiB、总时长 ≤ 30 min。

---

## 四、关键护栏（避免返工）
1. **冻结 `Parameters.lean`**：B/C 线新增定义一律放各自模块，避免触发全库重编。
2. **禁止在大 packed Nat 上对 `Finset.sum` 做 `conv => rhs; whnf`**：标量层一律复用 `Q*Family.s1` + `decide +kernel`，避免重演 105 GB OOM。
3. **优先用 `Nat.mod` 显式引理与 `rfl` 替换**：遇到 `Exact`（`.mod`）与 `%` 混用或依赖 `dite` 重写，直接用 `trans`/`symm` 与全称 `rintro ... rfl` 辅助引理，不与 `rw` / `generalize` 硬碰。

---

## 五、云端快验工作流与 Lean 4.36 实战避坑经验

### 1. 云端 3 秒快验（避免为单条引理等待 171s 全量重编）
对 `BridgeAndCheck.lean`（1,370 行，含 84 个 `SharedPins` tile）这类大文件，修改头部引理（如 `node_eq_ref`、`endpoints`）后，**先用 `--stdin` 秒验头部再跑全量 `lake build`**：
```bash
# 1) 先跑轻模块（~15s）
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraTrace

# 2) 仅截取 BridgeAndCheck 前 45 行快验 node_eq_ref / endpoints（~3s）
head -n 45 Conjectures/Cuts/Taska9051c7eb801df007d777fa8/BridgeAndCheck.lean | lake env lean --stdin

# 3) 快验零错后再跑完整 BridgeAndCheck 与下游闭环
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll \
           Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck \
           Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11BaseFac \
           Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Checks19
```

### 2. 已踩坑与标准写法清单（后续 A/B/C 线直接复用）
1. **切勿把条件等式塞进 `simp only [h1, h2]`**：`by_cases h1 : s1 = 2` 后若写 `simp only [h1, ite_true]`，会把目标里 `positive30`/`entry30` 的参数 `s1` 一并改成字面量 `2`，导致与假设失配。统一抽局部展开引理（如 `paritySum_two` / `paritySum_other`），只重写目标算子、不污染外部参数。
2. **禁止用裸 `rfl` 在 kernel 跨分支展开多路 `match` 函数（严禁靠 `maxRecDepth` 规避）**：`node_eq_ref` 这类对 `Good q` 的 9 路映射，应拆成顶层字面量引理并用 `by simp [node]` 走方程引理 `node.eq_*`，外层先 `rw [show refMod q = r by decide]` 再分发。
3. **`Nat.mod` 与 `%` 语法隔离**：`Exact` 与 `combinedData30` 使用 `Nat.mod`，而 `Nat.mod_eq_of_lt` 与 `omega` 识别 `%`。遇 `rw` 失配时用显式 `have hmod : Nat.mod ... = ... := Nat.mod_eq_of_lt ...` + `trans`/`symm`；遇 `omega` 失配时先 `change` 转 `%`。
4. **`simp only [hterm]` 顺序陷阱**：`simp` 会先将 `index t = index t` 化为 `True`，导致条件里含 `index t = index t` 的引理 `hterm` 匹配不到。先 `dsimp only` + `simp only [eq_self, and_true]`，引理前提直接写成化简后的最简形式。
5. **依赖 `dite` 替换**：对 `combinedData30` 等依赖 `dite` 禁止直接 `rw` 或 `generalize`，统一用局部全称引理 + `rintro _ _ _ rfl rfl rfl` 同步替换。
6. **`GRHHyp` 完整路径**：`GRHHyp` 位于 `Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp`，不在 `SmallModAP.AnalyticHigh` 下（B/C 线新建 `Checks*` 时直接沿用全限定名）。
7. **严禁用 `packFin` 把多坐标大字拼成单个 `Nat`（`LEAN_NAT_MAX_SIZE` 2^30 位红线 + 54 GB OOM 根因）**：当 `rate ≥ 2^19`（单坐标 `bits30 q 2 ≈ 281M` 位 ≈ 35 MB）且 `φ(d) ≥ 4` 时，`packFin` 会把 `φ(d)` 个 35 MB 大数位移拼成一个 `> 1.124G` 位（`> 2^30`）的超级 `Nat`，直接触发 `(kernel) the kernel refused a Nat numeral because its size exceeds the maximum`，同时 `unpackFin` 每次读取都要对 140 MB 大数做位移+掩码，导致 GMP 内存飙至 54 GB。**标准写法**：`AlgebraFactor.lean` 统一改用 `listFin`（内部用 `IntegerMachine.force` 逐项强制归约，返回 `List ℕ`，每项 ≤ 35 MB）+ `IntegerMachine.read` O(1) 读取，彻底通吃所有高采样率与大 `φ(d)`（含 `q=17` 的 `φ(16)=8`、`q=23` 的 `φ(11)=10`、B 线 `q=43/47` 的 `φ(23)=22`）。
8. **禁止在逻辑桥接文件里塞全量 `SharedPins` 8,009 个 tile（2400s 超时 + 30 GB RSS 根因）**：`BridgeAndCheck.lean` 的逻辑代码仅需 ~10s / < 2 GB，但原文件末尾内嵌了 84 批 `testTiles`（`48 + 24 + 12 = 8,009` 个 tile = 205 万次 `exactEdge` kernel 归约），单文件串行跑满 2400s 超时。**标准写法**：
   - 将 `SharedPins` 独立拆出为 `SharedPins.lean`，在 `BridgeAndCheck.lean` 提供 `pins_extend`（已有 `Pins` + 尾部 `Tiles` 拼接引理）；
   - 优先复用 `Task0ad539d` 已编好的 `Pins 9/25/49`（`r=9` 覆盖 294,113 ≥ 292,480 需 **0 个 tile**；`r=25` 从 144,650 延到 146,560 仅需 **31 个尾部 tile**；`r=49` 从 72,145 延到 73,344 仅需 **20 个尾部 tile**；总计 51 个 tile，**157× 提速**至 ~15s / < 2 GB）；
   - 若 `Task0ad539d` 未公开导出 `Pins`，则按速率拆成 `SharedPins19A/B`、`SharedPins18`、`SharedPins17` 并行编译。
9. **排查日志必须从第 1 行 `error:` 读起，区分根因与级联报错**：`Q11BaseFac.lean` 日志中第 1–2 行是 line 256 (`box2`) 的 `LEAN_NAT_MAX_SIZE` 拒收，随后 line 262/268/274 (`box3/4/5`) 才出现 `(kernel) deep recursion`——后者是 `box2` 失败污染下游 `layer2` 引起的级联爆炸，而非递归深度不够。修任何报错先看首条错误，避免被级联症状误导。
10. **警惕 `simp only [..., ← quick_eq]` 静默未命中导致 `atIndex` 百万步死算**：`BridgeAndCheck.endpoints` 原写 `simp only [node_eq_ref hm, PrimePowerAP.Mesh.node, ← PrimePowerAP.TileEdges.quick_eq]`，因 `PrimePowerAP.Mesh.node` 展开后未直接暴露 `atIndex`，`← quick_eq` 静默未触发，`decide +kernel` 直接在内核线性跑 1,565 万步 `atIndex`（341s+ / 29.9 GB）。**标准写法**：凡加速重写一律用 `rw`（不命中立刻报错，绝不用静默的 `simp only`），对 `node q i` 统一走 `rw [h, ← posNode_eq, ← FastEnd.value_eq]` 切到 `FastEnd.value`，并拆成每模数独立顶层引理。
11. **高内存/超时排查必加 `set_option profiler true` + 核对日志目标**：切勿仅凭进程 RSS 猜瓶颈，也需确认日志文件名与实际运行的 `lake build` 目标一致。对 `BridgeAndCheck.lean` 等单文件异常，直接用以下 10 秒命令精准定位到具体声明：
```bash
# A) 仅测 BridgeAndCheck 头部 endpoints11..41（set_option 必须在 import 之后，预期 ~3s）
head -n 155 Conjectures/Cuts/Taska9051c7eb801df007d777fa8/BridgeAndCheck.lean | awk 'NR==11{print "set_option profiler true"}1' | timeout 60 lake env lean --stdin

# B) 若头部秒过，测完整 BridgeAndCheck 并输出每条声明耗时
cat Conjectures/Cuts/Taska9051c7eb801df007d777fa8/BridgeAndCheck.lean | awk 'NR==11{print "set_option profiler true"}1' | timeout 180 /usr/bin/time -v lake env lean --stdin
```
12. **`Q*Fac` 单文件 16 GiB CI 预算经验值**：`rate = 2^19` 时每 12 个 box-lane（如 2 个 `d=1` 命名空间 × 6 box，或 1 个 `d=5` 命名空间 × 3 box）约占 ~11–13 GiB RSS，正好安全落在 16 GiB 红线内；设计 `Q13/Q17/Q19..41` 拆分粒度时直接按 **≤ 12 box-lanes/文件**（`rate = 2^18` 可放宽到 24，`rate = 2^17` 可放宽到 48）估算，一次命中 CI 预算且不浪费 64 文件名额。
13. **Lean 4.36 kernel 端点求值禁用 `TileEdges.quick` / `FastEnd.value`，一律直用 `Edges.atIndex`**：实测 `TileEdges.quick` 在 Lean 4.36 kernel 中对单个 `nodeBin 9 0` 即卡死 180 s / 25.8 GB，而 `Edges.atIndex` 已在 `MeshExt.lean` 验证对 `57,946,451` 秒级通过。凡 `decide +kernel` 端点/下界引理一律直接写 `Edges.atIndex`，不要经 `quick_eq` 重写。
14. **`FactorMachine.run` 输入预截断 + `layer1` 缓存**：`packedOutputs2` 在进乘法机前先用 `IntegerMachine.collect` 对输入做 `Nat.mod _ (period30 q (a + b))` 强制截断，且对 `d ≥ 5` 命名空间先缓存 `layer1`（`packedLayer1`）再算 `box2`/`box3`，避免重复展开 `Q*Base.c1` 与超高位宽乘法。
