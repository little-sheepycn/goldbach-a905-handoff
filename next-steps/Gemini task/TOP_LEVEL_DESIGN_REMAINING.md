# Task `a905` 剩余部分顶层架构设计（13 个剩余素数 + 合规收口）

> **基准提交**：`origin/main` `916e23f`（2026-12-12）  
> **已确认约束**（详见 [`SUBMISSION_LIMITS.md`](../../SUBMISSION_LIMITS.md) 与 [`REPORT_2026-12-12_MEM_VERDICT.md`](../deepseek-opencode/REPORT_2026-12-12_MEM_VERDICT.md)）：
> - **文件数上限**：`2 .. 64` 个 `.lean` 文件（当前已占 **42 / 64**，仅余 **22** 个槽位！）
> - **体积上限**：单文件 `<= 2 MiB`，整包 `<= 8 MiB`（当前 **1.15 MiB**）
> - **路径与守卫**：文件名严禁下划线 `_`；全文件（含注释）禁 `native`/`Elab`/`Meta`/`IO`/`sorry` 等；`set_option` 仅允许白名单 4 项且必须带 `in`
> - **CI 配额**：因经 `Task0ad539d.Analytic` 触及 `Main`（GRH），享有 **`48 GiB` 内存 / 16 核 / 整包编译 60 分钟 / 核验 75 分钟**；**16 GiB 不再是硬阻塞**
> - **外部依赖闭包**：`outside-guard.mjs` 存在 `MAX_OUTSIDE = 32` 规则（需 P0 实测确认）

---

## 1. 现状盘点与核心瓶颈

| 维度 | 当前状态（`916e23f`） | 剩余工作 |
| --- | --- | --- |
| 非素数模（11 个：`9,15,21,25,27,33,35,39,45,49,51`） | ✅ `AllNonPrime.lean` 已闭合（⚠️ 含根模块导入，需 P0 核验 `MAX_OUTSIDE`） | 外部闭包合规核验与收口 |
| 高区解析（`n ≥ threshold q`） | ✅ `AnalyticHigh.lean` + `Slabs.lean` 已覆盖全部 25 个奇数模 | 无需重写 |
| A 线公共基础设施（`Good = {11,13,17,19,23,29,31,37,41}`） | ✅ `Parameters`, `GroupAll`, `Algebra*`, `AnalyticWheel`, `Bridge*`, `SharedPins*`, `SharedScalars`, `CompositeBand` 全就绪 | 合并文件以腾出 64 文件预算 |
| A 线 `q = 11`（`2^19`, `r=1`） | ✅ 端到端 `EXIT 0`，峰值 `23.2 GB`，`Checks19` `91.7 s`，仅标准公理 | 合并 `Q11Fac*`（12 文件 → 1–2 文件） |
| **A 线剩余 8 个素数** | ⏳ `13, 17`（`2^19`）；`19, 23, 29`（`2^18`）；`31, 37, 41`（`2^17`） | 模板化批量生成 `Blocks/Base/Fac/Checks` |
| **B 线 2 个素数** | ⏳ `43, 47`（`2^17`, `r=4`, 扩轮 `W·q`, `den_factor = q`） | 扩轮解析 + 群/分圆扩表（`21, 23`）+ `Blocks/Fac/Checks` |
| **C 线 3 个素数** | ⏳ `3`（`2^21`, 603 块）、`5`（`2^20`, 289 块）、`7`（`2^20`, 286 块） | `L = 2^23` 分块框架 `ChunkedCore` + 3 素数 `Blocks/Fac/Checks` |
| 入口总定理 | ⏳ `Taska9051c7eb801df007d777fa8.lean` 仍为 `sorry` 桩 | 汇总 `AllNonPrime` + 14 个素数定理 |

**两大硬约束决定了顶层架构必须先于细化敲定**：
1. **64 文件硬上限**：当前仅 `q = 11` 自己就占了 15 个文件（其中 10 个 `Q11FacB{0,1}D5P*` 是为压 16 GB 拆出来的）。若不合并，剩余 13 个素数绝无可能塞进剩下的 22 个文件槽。
2. **整包 60 分钟编译与 `48 GiB` 并发峰值**：14 个素数在核心层之后是完全并行的 14 条独立分支，必须设计好文件粒度，既不超 64 文件，又让 16 核并行编译时既不 OOM 也不超 60 分钟。

---

## 2. 64 文件预算与模块合并蓝图（目标：`51 / 64` 文件，`~4.6 MiB / 8 MiB`）

### 2.1 现有 42 文件瘦身计划（42 → 14 文件，直接释放 28 个槽位）

在 `48 GiB` CI 配额确认后，原先为冲 `16 GiB` 拆出的细碎文件可以安全合并：

| 现有模块组 | 当前文件数 | 合并后目标 | 释放槽位 | 体积估算 | 说明 |
| --- | ---: | --- | ---: | ---: | --- |
| `MeshExt` + `MeshRate` + `Parameters` | 3 | `Parameters.lean`（1） | **+2** | ~12 KiB | 同属网格与参数定义，无大计算 |
| `Composites` + `AllNonPrime` | 2 | `AllNonPrime.lean`（1） | **+1** | ~10 KiB | 同属非素数路径 |
| `Slabs` + `AnalyticHigh` | 2 | 保持 2 个或合并（暂留 2） | 0 | ~62 KiB | 保持清晰 |
| `CompositeBand` + `RegistersExt` + `AnalyticWheel` + `GroupAll` | 4 | 保持 4 个 | 0 | ~503 KiB | `RegistersExt` 372 KiB 独立保留 |
| `CycloAlg` + `AlgebraCyclo` + `AlgebraFactor` + `AlgebraTrace` + `AlgebraAll` | 5 | `AlgebraCyclo.lean` + `AlgebraAll.lean`（2） | **+3** | ~217 KiB | 拆成 2 文件即可，远低于 2 MiB |
| `BridgeEndpoints` + `BridgeNode` + `BridgePages` + `BridgeAndCheck` | 4 | `BridgeAndCheck.lean`（1） | **+3** | ~67 KiB | 无 `decide +kernel` 重负载 |
| `SharedPins` + `17` + `18` + `19A` + `19B` | 5 | `SharedPins.lean`（1） | **+4** | ~50 KiB | 若编译耗时高可保留 2 文件（仍省 3） |
| `SharedScalars` | 1 | 保持 1 个 | 0 | ~11 KiB | 独立保留 |
| `Q11Blocks` + `Q11Base` | 2 | `Q11Blocks.lean`（含 `Base`，1） | **+1** | ~75 KiB | `Q11Base` 仅 3 KiB |
| `Q11FacD1` + `D5Init` + `B0D5P2..P67` + `B1D5P2..P67` | 12 | `Q11Fac.lean`（或 `B0/B1` 2 文件） | **+10~11** | ~18 KiB | 48G 下实测 1 或 2 文件最稳 |
| `Checks19` | 1 | `Checks11.lean`（1，或合并入 `Checks19`） | 0 | ~176 KiB | 见 2.2 节统一规划 |
| 入口文件 `Taska905...lean` | 1 | 保持 1 个 | 0 | ~2 KiB | 最终汇总 25 个模 |
| **小计（含 `q=11`）** | **42** | **16 文件**（Core 12 + Q11 3 + Entry 1） | **+26** | **~1.18 MiB** | **剩余 48 个槽位给 13 个素数！** |

### 2.2 全量 14 素数文件分配表（总计 `51 / 64` 文件，预留 13 个应急槽）

| 分组 | 素数 | 网格 / 步长 | 文件布局 | 文件数 | 预估新增体积 |
| --- | --- | --- | --- | ---: | ---: |
| **Core 公共层** | — | — | `Parameters`, `Slabs`, `AnalyticHigh`, `AllNonPrime`, `CompositeBand`, `RegistersExt`, `AnalyticWheel`, `GroupAll`, `AlgebraCyclo`, `AlgebraAll`, `BridgeAndCheck`, `SharedPins`, `SharedScalars` | 13 | 已有（~0.92 MiB） |
| **A 线 `2^19`** | `11, 13, 17` | `r=1`, 143 块 | 每素数 `Q{q}Blocks`(含Base) + `Q{q}Fac` + `Checks{q}`（独立 Checks 利于 16 核并行且避免单文件 OOM） | 9 | ~0.78 MiB（含 Q11） |
| **A 线 `2^18`** | `19, 23, 29` | `r=2`, 72 块 | 每素数 `Q{q}Blocks`(含Base) + `Q{q}Fac`（6）+ 共用 `Checks18.lean`（1，~270 KiB） | 7 | ~0.55 MiB |
| **A 线 `2^17`** | `31, 37, 41` | `r=4`, 36 块 | 每素数 `Q{q}Blocks`(含Base) + `Q{q}Fac`（6）+ 共用 `Checks17.lean`（1，~150 KiB） | 7 | ~0.35 MiB |
| **B 线 `2^17`** | `43, 47` | `r=4`, 36 块, `W·q` | `WheelExt4347.lean`（1）+ `Q43Blocks/Fac`、`Q47Blocks/Fac`（4）+ `Checks4347.lean`（1，~100 KiB） | 6 | ~0.28 MiB |
| **C 线分块** | `3, 5, 7` | `L=2^23`, `2^21`/`2^20` | `ChunkedCore.lean`（1）+ 每素数 `Q{q}Blocks`(含Base/Fac，或 `Q5/Q7` 拆 `Fac`) + 独立 `Checks3/5/7`（`Q3` 603 块 ~740 KiB，`Q5/7` 各 ~355 KiB） | 8–10 | ~1.75 MiB |
| **入口文件** | 全部 25 模 | — | `Taska9051c7eb801df007d777fa8.lean` | 1 | ~3 KiB |
| **总计** | **14 素 + 11 合** | — | **全无下划线、单文件均 `< 1 MiB`** | **51–53 / 64** | **~4.6 MiB / 8 MiB** |

> **关键余量**：哪怕 `q=11, 13, 17` 个别重素数的 `Fac` 需要拆成 2 个文件（`Q{q}FacA` / `Q{q}FacB`），总文件数也仅 54–56 个，仍稳在 64 文件硬上限之下。

---

## 3. 四大技术板块顶层设计

### 3.1 P0 守卫门禁：`MAX_OUTSIDE = 32` 外部闭包核验与收口

- **问题**：`AllNonPrime.lean` 当前直接导入 `Task0ad539d` 与 `Task1e6f865` 两个根模块，导致传递外部 `Conjectures.*` 闭包高达 **138**；即使去掉两个根导入，其余 21 个子模块导入的传递闭包仍为 **45**（而 `outside-guard.mjs` 写了 `MAX_OUTSIDE = 32`）。
- **P0 动作（必须最先验证）**：在云端或本地直接用上游 `outside-guard.mjs` 对当前 `Taska905`（及已合入的 `Task1e6f865`）跑一次 `bundle-closure` 实测，确认：
  1. 服务端是按**传递闭包**还是**直接导入数**计数（当前直接导入仅 23 个 `< 32`！）；
  2. `AllNonPrime.lean` 去掉根模块导入、改仅导入实际用到的 `Q*Checks` 子模块后精确数值是多少。
- **预案**：若确认严格按传递闭包 `<= 32` 拦截，则将 `AllNonPrime` 所需的非素数检查或底层轻量工具模块（如 `Cyclic`/`Hadamard`/`Seventh` 等小模块）按需内联到本包预留的 ~10 个文件槽中，确保提交前零红线。

### 3.2 A 线剩余 8 个素数（`13, 17, 19, 23, 29, 31, 37, 41`）

全部 8 个素数已纳入现有 `Parameters.Good`、`GroupAll`、`AlgebraAll`、`AnalyticWheel`、`SharedPins`、`SharedScalars`、`BridgeAndCheck`，**零框架改动，纯流水线生成**：

| 素数 | 网格 | `(s1, s2, s3)` | `s3` 因子数 | 节点块数 | `Q{q}Blocks` 复用源 | `Fac` / `Checks` 估算峰值 |
| --- | --- | --- | --- | ---: | --- | --- |
| `13` | `2^19` (`r=1`) | `(1, 1, 12)` | `{1,2,3,4,6,12}`（6 个，无 `s2` 奇偶） | 143 | `CompositeBand.CommonBands` (`r=1`) | `Fac`: ~20–28 GB；`Checks13`: ~23 GB |
| `17` | `2^19` (`r=1`) | `(1, 1, 16)` | `{1,2,4,8,16}`（5 个，无 `s2` 奇偶） | 143 | `CompositeBand.CommonBands` (`r=1`) | `Fac`: ~20–28 GB；`Checks17`: ~23 GB |
| `19` | `2^18` (`r=2`) | `(1, 2, 9)` | `{1,3,9}` × 2 奇偶（6 个） | 72 | `CompositeBand.CommonBands` (`r=2`) | 词长减半，`Fac`/`Checks`: ~12–16 GB |
| `23` | `2^18` (`r=2`) | `(1, 2, 11)` | `{1,11}` × 2 奇偶（4 个） | 72 | `CompositeBand.CommonBands` (`r=2`) | 词长减半，`Fac`/`Checks`: ~12–16 GB |
| `29` | `2^18` (`r=2`) | `(1, 1, 28)` | `{1,2,4,7,14,28}`（6 个） | 72 | `CompositeBand.CommonBands` (`r=2`) | 词长减半，`Fac`/`Checks`: ~12–16 GB |
| `31` | `2^17` (`r=4`) | `(1, 2, 15)` | `{1,3,5,15}` × 2 奇偶（8 个） | 36 | `CompositeBand.CommonBands` (`r=4`) | 词长 1/4，`Fac`/`Checks`: ~10–13 GB |
| `37` | `2^17` (`r=4`) | `(1, 1, 36)` | `{1,2,3,4,6,9,12,18,36}`（9 个） | 36 | `CompositeBand.CommonBands` (`r=4`) | 词长 1/4，`Fac`/`Checks`: ~10–13 GB |
| `41` | `2^17` (`r=4`) | `(1, 1, 40)` | `{1,2,4,5,8,10,20,40}`（8 个） | 36 | `CompositeBand.CommonBands` (`r=4`) | 词长 1/4，`Fac`/`Checks`: ~10–13 GB |

**关键前置核查（必须做）**：
- `data/knots_a905.json` 已包含全部 14 个素数的十六进制页表，但需先用 Python 脚本对照 `q=11` 修复 off-by-1 后的逻辑，抽检 `13..47` 及 `3,5,7` 的边界单调性与端点一致性，避免生成后再返工。
- 编写统一生成器 `scripts/gen_aline_prime.py`（支持指定 `--q` 生成 `Q{q}Blocks` + `Q{q}Fac` + `Checks{q}`，自动遵守无下划线、无 `native`、带 `in` 的 `set_option`），一键覆盖全部 8 个 A 线素数。

### 3.3 B 线 2 个素数（`q = 43, 47`，`2^17` 扩轮 `W · q`）

为什么 `43, 47` 不在现有 `Good` 中？因为基础轮 $W = \prod_{p \le 41} p$ 不整除 $43, 47$，且 `params_a905_raw.json` 中它们的 `den_factor` 是 `43, 47`（而非 $\varphi(q) = 42, 46$），`lifts = [19, 23, 29, 31, 37, 41]`：
- **最小增量改动设计**：
  1. **参数与群/分圆扩表**：`data/group_cyclo_a905.json` **已经算好了** `43: [1, 2, 21, 1, 42, 9]`、`47: [1, 2, 23, 1, 46, 2]` 以及 `coord_words[21], coord_words[23]`！只需将 `Parameters.lean`、`GroupAll.lean`、`AlgebraCyclo.lean`、`AlgebraAll.lean` 扩展纳入 `43, 47`（或者新建 `WheelExt4347.lean` 隔离扩轮逻辑，不扰动已编译的 A 线缓存）。
  2. **解析扩轮 `WheelExt4347.lean`**：在现有 `AnalyticWheel.lean` 基础上，为 $q \in \{43, 47\}$ 增加 $W \cdot q$ 轮筛密度引理（与 `AnalyticWheel` 结构完全同构，只需把 `q ∣ W` 的整除路径换成 `Nat.Coprime W q` 的中国剩余定理直积路径）。
  3. **网格与检查**：`43, 47` 网格均为 `2^17`（`r=4`，仅 36 块，和 `31, 37, 41` 完全同尺寸），直接复用 `SharedPins17`、`CompositeBand`（`r=4`）与 `BridgeAndCheck`，内存峰值极低（~10–13 GB）。

### 3.4 C 线 3 个素数（`q = 3, 5, 7`，`L = 2^23` 分块架构）

这是剩余部分中唯一需要新建核心抽象的板块，也是体积与算力大头：

| 素数 | 网格 | `cellCount` | 节点块数（32 页/块） | `(s1, s2, s3)` | `s3` 因子 | 特点与风险 |
| --- | --- | ---: | ---: | --- | --- | --- |
| `3` | `2^21` | `1,234,304` | **603 块**（~740 KiB） | `(1, 2, 1)` | `{1}` × 2 | 代数极简（无非平凡分圆因子！），但页数最多 |
| `5` | `2^20` | `591,040` | **289 块**（~355 KiB） | `(1, 1, 4)` | `{1, 2, 4}` | 代数简单（3 因子），页数约为 `q=11` 的 2 倍 |
| `7` | `2^20` | `585,728` | **286 块**（~350 KiB） | `(1, 2, 3)` | `{1, 3}` × 2 | 代数简单（2×2 因子），页数约为 `q=11` 的 2 倍 |

**架构设计 (`ChunkedCore.lean`)**：
1. **为什么必须分块 `L = 2^23`**：在 `2^20`/`2^21` 网格下，若像 A 线那样把整个 `[startBin, topBin]` 打包成单根超大 `Nat` 位串，单字长达 $6\times 10^5 \sim 1.23\times 10^6$ 格 × 多层，会突破单次 `decide +kernel` 的 48 GB 内存或单模块耗时预算。
2. **分块方案**：将 `[startBin, topBin]` 按固定宽度 $L$（对应每块可控词长，对齐 `RegistersExt` 中已写好的 `2^20`/`2^21` 寄存器表与 `MeshExt` 网格）切分为若干独立区间块，每块独立运行 `BridgeAndCheck` 的 `pageTest` + 分圆 `check`，最后在 `ChunkedCore.lean` 用一段轻量区间拼接定理把各块合并为全区间 `[0, cellCount q)` 的 `finite_checks`。
3. **验证顺序**：**先攻 `q = 7` 或 `q = 5`**（`2^20`、286 块、体积减半，最快打通 `ChunkedCore` 端到端），再扩展到 `q = 3`（`2^21`、603 块、代数最简）。

---

## 4. 60 分钟 CI 总编译时间与分阶段推进路线

在 Jenkins 16 核 / `48 GiB` 下，按“先扫清红线 → 快速量产 A 线 → 补齐 B 线 → 攻坚 C 线 → 合并收口”五阶段推进：

| 阶段 | 目标 | 核心交付 | 预估云端验证耗时 |
| --- | --- | --- | --- |
| **Phase 0（门禁）** | 实测 `MAX_OUTSIDE = 32` 真实判定规则 + 校验 `knots_a905.json` 其余 13 素数数据无 off-by-1 | 确认外部闭包策略；确认 `knots_a905.json` 100% 干净 | ~2 min |
| **Phase 1（文件瘦身 + A 线 `2^19`）** | ① 合并 `Q11Fac*` / `Bridge*` / `SharedPins*` 释放 18+ 文件槽；② 写统一生成器 `gen_aline_prime.py` 生成并跑通 `q = 13, 17` | 3/14 素数通关（`11, 13, 17`），A 线最重规格全部落地 | ~6–8 min |
| **Phase 2（A 线 `2^18` + `2^17`）** | 用同一生成器一键生成 `19, 23, 29`（`Checks18`）与 `31, 37, 41`（`Checks17`）并批量验证 | **9/14 素数通关**（A 线全军闭合！） | ~10–12 min |
| **Phase 3（B 线 `43, 47`）** | 落地 `WheelExt4347.lean` + 扩 `Group/Algebra` 支持 `43, 47` + 生成 `Q43/Q47` 与 `Checks4347` | **11/14 素数通关** | ~5 min |
| **Phase 4（C 线 `3, 5, 7`）** | 落地 `ChunkedCore.lean` + 先跑通 `q = 5, 7`（`2^20`），再跑通 `q = 3`（`2^21`） | **14/14 素数全通关** | ~15–20 min |
| **Phase 5（总装与全检）** | 填实入口 `Taska9051c7eb801df007d777fa8.lean`，跑完整 `goldbach.py` 静态守卫、`outside-guard.mjs`、`#print axioms` 与全量干净编译计时 | 提交就绪（`<= 56` 文件，`< 5 MiB`，`< 60 min`，标准 3 公理） | ~25–35 min（16 核） |

---

## 5. 下一步立即细化项（Phase 0 + Phase 1 启动）

1. **我方（Gemini）立即可做**：
   - 检查 `data/knots_a905.json` 中其余 13 个素数的编码与 `q = 11` 修复版是否同源一致；
   - 细化 `Q11Fac*`（12 文件 → 1–2 文件）与 `Bridge*` / `SharedPins*` 合并补丁，以及 `scripts/gen_aline_prime.py` 生成 `q = 13`（先单点打通 `q = 13`，再批量铺 `17..41`）。
2. **云端（DeepSeek）配合**：
   - 用上游 `outside-guard.mjs` 实测 `Taska905` 当前外部依赖闭包数，给出 `MAX_OUTSIDE = 32` 的最终裁决；
   - 验证合并后的 `Q11Fac` 与新生成的 `q = 13` 在 `48g` 口径下的峰值内存与耗时。
