# 下一步执行指令（`L-goldbach-cut-a9051c7eb801df007d777fa8`）

> 任何接手本仓库的 Agent 请先阅读本文件与 `next-steps/Gemini task/AUDIT_AND_FIXES.md` 与 `next-steps/SUMMARY.md`。
> **硬性红线**：Lean 4.36.0、禁止 `native_decide` / `sorry` / `axiom`、总文件数 **≤ 64**、总包体积 **≤ 8 MiB**、CI 内存 **≤ 16 GiB**、单文件/构建超时 **≤ 30 min**、Lean 内核 `Nat` 上限 **2^29 bit**、提交严禁 `git push`（主仓只走 `python3 tools/goldbach.py submit`）。

## 0. 文件数预算（必须控制在 ≤ 52 个文件，留足余量）

不要为 14 个素数逐一建 4 个文件（那样会达 ~71 个文件，超 64 上限）。按以下布局控制总数：

| 分组 | 文件清单 | 数量 |
|---|---|---|
| 入口 + 已有核心 | 入口、`MeshExt`、`MeshRate`、`Parameters`、`RegistersExt`、`Slabs`、`AnalyticHigh`、`Composites`、`AllNonPrime`、`GroupAll` | 10 |
| A 线公共层 | `AlgebraAll`、`AnalyticWheel`、`BridgeAndCheck`、`SharedScalars`（合并为 1–2 个文件） | 4–5 |
| A 线 9 素数（11…41） | `Q{q}Blocks`（9）+ `Q{q}Fac`（合并 Base+Fac，9；若单文件偏重则只对 11,13,17 拆 Base/Fac，+3）+ 按速率合并 `Checks19`/`Checks18`/`Checks17`（3） | 21–24 |
| B 线（43, 47） | `WheelExt4347`（参数化 `W·q`）+ `Q43Fac` + `Q47Fac`（复用 `Q43/47` 的 `r=4` 非零类直方图，合并到 `Checks17` 或单建 `Checks4347`） | 4 |
| C 线（3, 5, 7） | `ChunkedCore`（`L=2^23` 分块 `Rows`/`PackedPower`/`sampleWord`）+ `Q3Chunks`/`Q5Chunks`/`Q7Chunks` + `Checks357`（若 q=3 编译偏紧可拆 `Q3ChecksA/B`） | 5–6 |
| **合计** | | **44–49 ≤ 64** |

---

## 1. 阶段一：打通 A 线（9 个素数 `11, 13, 17, 19, 23, 29, 31, 37, 41`）

### Step 1.1：`AlgebraAll.lean`
- 以 `references/Task4965_backup/AlgebraAll.lean` 和 `scripts/gen_algebra_all.py` 为模板（**先改脚本输入为 `data/group_cyclo_a905.json` 与 `data/plans_a905.json`，包名改为 `Taska9051c7eb801df007d777fa8`**）。
- `Good` 列表严格为 9 素数 `[11, 13, 17, 19, 23, 29, 31, 37, 41]`。
- 复用 `Task0ad539d.FactorAlgebra` 的小因子 + `Task4965` 的 `plan8/plan12/plan16` + `plans_a905.json` 中的 `[11, 15, 18, 20, 28, 36, 40]`（`21, 23` 留给 B 线 `43, 47`）。
- 验收：`lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll`。

### Step 1.2：`AnalyticWheel.lean`、`BridgeAndCheck.lean`、`SharedScalars.lean`
- `AnalyticWheel.lean`：参考 `references/Task4965_backup/AnalyticWheel.lean`，使用更新后的 `data/params_a905_raw.json` 中的 `errNum/ps/lifts/V/ph/A/B/e/z/u_num/u_den`（已核验）。
- `BridgeAndCheck.lean`：参考 `references/Task4965_backup/BridgeAndCheck.lean`，注意目标常数统一为 **`3361`**（直接 `FiniteBand.interpolate 3361`，不要走 `3360` + `log_reserve`）。
- `SharedScalars.lean`：为 `refMod ∈ {9, 25, 49}` 构造共享标量层（`cellCount` 取同组最大值：`refMod 9` 用 `292480`、`refMod 25` 用 `146560`、`refMod 49` 用 `73344`），同组其余模数通过 `GroupAll.ScalarLayers30.trimScalar30` 裁剪。
- 验收：上述 3 个模块全部 `lake build` 通过。

### Step 1.3：9 素数 `Blocks` + `Base/Fac` + `Checks`
- **`Blocks` 模板严禁弄混**（注意 `11, 13, 17` 不能复用 `Q9Hist`）：
  - `11, 13, 17`（`rate = 2^19, r = 1`）：参考 `Task1e6f865/Q15Blocks.lean`（或 `references/Task4965_backup/Q12Blocks.lean`），直接从 `CommonBands` 构建。
  - `19, 23, 29`（`rate = 2^18, r = 2`）：直接适配 `references/Task4965_backup/Q19Blocks.lean`、`Q23Blocks.lean`、`Q29Blocks.lean`。
  - `31, 37, 41`（`rate = 2^17, r = 4`）：适配 `Task1e6f865/Q35Blocks.lean`（或 `Q39Blocks`/`Q51Blocks`）。
- `Base` + `Fac`：优先按模数合并或保持轻量，逐个测试内存（峰值须 < 16 GiB）。
- `Checks`：从 `data/knots_a905.json` 读取对应素数的 116-bit 页证书，按速率合并为 `Checks19.lean`（11,13,17）、`Checks18.lean`（19,23,29）、`Checks17.lean`（31,37,41）。
- 验收：先用 `q = 31` 跑通单素数全链路（`Q31Blocks → Q31Fac → Checks17` 中的 `q=31`），确认耗时与内存后再批量展开其余 8 个素数。

---

## 2. 阶段二：攻克 B 线（`q = 43, 47`）

- **根因**：`43, 47 ∤ W`（`W = 304250263527210`），`FiniteBridge.sharp_bounds` 与 `GroupAll.product_unit` 均要求 `q ∣ wheel`。
- **零新数据方案**：
  1. 在 `WheelExt4347.lean` 中将 `sharp_bounds` 与 `Rank` 的轮子参数化为 `W_q = W * q`，密度为 `φ(W) / (W * q)`（与 `Parameters.denFactor 43 = 43`、`47 = 47` 严格对应）。
  2. 对素数 `q ∈ {43, 47}` 且 `a.Coprime q`，有 `{m | m.Coprime (W * q) ∧ m % q = a} = {m | m.Coprime W ∧ m % q = a}`，因此 `refMod = 49`（`rate = 2^17, r = 4`）的非零同余类直方图逐格不变，直接用 `CommonBands`（`r = 4`）即可。
  3. 在 `GroupAll`/`AlgebraAll` 中补充 `43`（`1 × 2 × 21`）与 `47`（`1 × 2 × 23`）的群分解与 `plans_a905.json` 的 `plan21`/`plan23`，并用 `data/knots_a905.json` 中已算好的 `43`/`47` 证书闭合。

---

## 3. 阶段三：攻克 C 线（`q = 3, 5, 7`）

- **根因**：`q = 3` 需 `rate = 2^21`、`q = 5, 7` 需 `rate = 2^20`；单 Nat 打包超出 Lean 内核 `2^29 bit` 硬上限（实测 `5.37e8 bit` 通过，`1.07e9 bit` 被拒）。
- **已验证的分块方案（`L = 2^23`）**：
  1. 保留 `2^20`/`2^21` 的 band 缓存（约 0.8 MB，勿回退成 `raw` 全算，否则逼近 30 min 超时）。
  2. 新建独立模块 `ChunkedCore.lean`（**不要把 `3, 5, 7` 并入 `SmallModAP.Good`**），直接使用 `MeshExt` 的 `2^20`/`2^21` 常量与 `RegistersExt.table20`/`table21`。
  3. 将 `Rows`/`PackedPower`/`sampleWord` 按 `L = 2^23 = 8,388,608` bins 切块（单块 `2.01e8 bit`、块乘积 `4.03e8 bit < 2^29 bit`；实测单次块乘 `3.98 s / 6.9 GB RSS`；`q = 3` 全 7 层三角块乘约 108 次 ≈ 7 min；`q = 5, 7` 仅 ≤ 4 块、20 次/通道）。
  4. 同步将 `MeshBridge.lean:901–1064` 与 `CellCheck.lean:2840` 对应的 5 条 `offset/len ≤ 2^24` 约束在 `ChunkedCore` 中放宽至 `2^26`（`1408 * rowCap' < 2^90 < 2^95`，留 5 bit 余量）。
  5. 用 `data/knots_a905.json` 中已算好的 `3`/`5`/`7` 证书闭合；若 `q = 3` 的 Checks 编译接近 20 min，拆为 `Q3ChecksA/B`。

---

## 4. 阶段四：入口合龙与提交前自检

1. 在 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean` 中用 `interval_cases x1` 分派全部 25 个奇数模数：
   - 11 个非素数 → `SmallModAP.AllNonPrime.allNonPrime`
   - 9 个素数（11…41）→ A 线主定理
   - 2 个素数（43, 47）→ B 线主定理
   - 3 个素数（3, 5, 7）→ C 线主定理
2. 提交前必检：
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8` 零报错；
   - `grep -rnE '\bsorry\b|\badmit\b|\baxiom\b|native_decide' lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8*` 为空；
   - 文件总数 ≤ 64、总大小 ≤ 8 MiB；
   - 云端构建峰值内存 < 16 GiB、单文件编译 < 30 min；
   - **切勿 `pkill -9 -x lean`**（避免打断 `.olean` 触发 20–40 min 依赖重编）。
