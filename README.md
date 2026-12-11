# Goldbach 任务 `L-goldbach-cut-a9051c7eb801df007d777fa8` 阶段成果备份

> 快照时间：2026-12-11 14:20（北京时间）；核验修正：2026-12-11 14:35
> 状态：**进行中**，入口文件仍是 `sorry` 桩；本仓库是开发备份，不是已验收证明。
>
> **下一步执行指令与核验修正**：请先阅读 [`AGENTS.md`](AGENTS.md)、[`next-steps/SUMMARY.md`](next-steps/SUMMARY.md)、[`next-steps/Gemini task/PLAN.md`](next-steps/Gemini%20task/PLAN.md) 与 [`next-steps/Gemini task/AUDIT_AND_FIXES.md`](next-steps/Gemini%20task/AUDIT_AND_FIXES.md)。

## 1. 任务目标

对 `3 ≤ x1 ≤ 52`、`Odd x1`、`x2 < x1`、`x2.Coprime x1`、`x3 ≥ 10^12`，证明

```lean
|∑ x10 ∈ range (x3 + 1) with x10 % x1 = x2 % x1, vonMangoldt x10 - x3 / x1.totient|
  ≤ x3 / (3361 * Real.log x3)
```

冻结入口声明位于 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean`
（当前只有 `sorry`）。任务分值约 5,487。

25 个奇数模数分三类：

| 类别 | 模数 | 现状 |
|---|---|---|
| 非素数（11 个） | 9,15,21,25,27,33,35,39,45,49,51 | ✅ 3361 完整证完（`AllNonPrime`） |
| 素数（11…41，9 个） | 11,13,17,19,23,29,31,37,41 | ⏳ 群/代数层已编译；差 Blocks/Base/Fac/Checks/入口 |
| 素数（43,47） | 43,47 | ❌ 需把轮子参数化为 `W·q`（q ∤ W） |
| 素数（3,5,7） | 3,5,7 | ⏳ 单 Nat 打包超 2^29 bit，需 `L=2^23` 分块方案 |

高段（GRH）对**全部 25 个模数**已用一条泛型引理 `AnalyticHigh.high3361` 证完。

## 2. 目录结构

```
README.md                       本文件
AGENTS.md                       Agent 接手必读入口（指向 next-steps/ 与核心红线）
next-steps/SUMMARY.md           本轮核验与修改总结
next-steps/Gemini task/         Gemini task 角色专属下一步指令（PLAN.md / AUDIT_AND_FIXES.md）
docs/HANDOFF_Taska905.md        原始交接手册（Carbon 版）
docs/HANDOFF_Taska905_NEXT.md   精简交接（含 §12–§18 最新修正）
docs/HANDOFF_Taska905_RESUME.md 完整历史（50 节，所有决策/踩坑/实测）
lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean   入口桩（sorry）
lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/       已开发的 9 个模块
data/knots_a905.json            14 个素数的 116-bit 页证书（2003 chunks，1.79 MB）
data/params_a905_raw.json       14 素数参数（threshold/slabs/allowance/...）
data/params_composites.json     11 个非素数的 3361 slab 数据
data/group_cyclo_a905.json      群分解 C1×Cs2×Cs3 与坐标编码
data/plans_a905.json            因子插值计划
scripts/                        knots/参数脚本 + Task4965 参考模板（⚠️ gen_*.py 仍硬编码 4965 路径，勿直接运行覆盖）
references/Task4965_backup/     4965 任务备份（GroupAll/AlgebraAll/Q*Base/Fac 模板，1.4 MB）
```

云端 `/data/knots/` 另有 17 个直方图 `.bin`、逐 q chunk JSON、日志（约 1 GB 量级），
不适合放进 Git；复现命令见第 6 节。

## 3. 已编译通过的模块（10 个）

全部位于 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/`，云端
`lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.<模块>` 验证：

| 模块 | 作用 | 编译耗时 |
|---|---|---|
| `MeshExt.lean` | 新 rate 2^20 / 2^21 的 seed + `Covers` 证书、6 个 bin `pins` 证书、node/step | 2.7 s |
| `Parameters.lean` | 9 个素数的参数表 + `refMod/refGood/seed_ok/pin_constants` + 对齐引理 | 2.8 s |
| `RegistersExt.lean` | 泛型寄存器表 `table21 : TableR 2^21 10531`、`table20 : 9531` | 121 s |
| `Composites.lean` | 11 个非素数的 low 段 3361（复用两个已核验任务的 cells） | 2.5 s |
| `Slabs.lean` | 25 个模数的 3361 slab 表（`checkSlabD` 核验 + 覆盖引理） | 3.4 s |
| `AnalyticHigh.lean` | 25 个模数 high 段 3361（`high3361`） | 16 s |
| `MeshRate.lean` | rate 参数化的网格核心（`startBinAt/e/lowMicro/hist/rowSpec`） | 2.2 s |
| `AllNonPrime.lean` | 11 个非素数模数完整 3361 结论 | 2.8 s |
| `GroupAll.lean` | 群/直方图/打包/类积/节点矩层（9 素数适配） | 34 s |
| 入口 `Taska9051c7eb801df007d777fa8.lean` | 冻结声明 + `sorry` | 桩 |

`GroupAll` 最近一次云端构建：`Build completed successfully (18307 jobs)`（2026-12-11 14:18）。

## 4. 本轮（最近）解决的关键问题

1. **`Parameters.pin_constants` 的“卡死”根因**：旧实现用 `decide +kernel` 直接算
   `logBin (rate q) 10^12`，在前端 elaborator 展开 `atIndex` 的 `WellFounded.fix`，
   出现 `deep recursion`；把 `maxRecDepth` 调到 100000 后变成 632 s / 21 GB 仍不结束。
   改为**纯重写**：
   ```lean
   theorem pin_constants {q} (hm : Good q) : ... := by
     have h := PrimePowerAP.Mesh.pin_constants (refGood hm)
     exact ⟨h.1, h.2.1, h.2.2.1⟩
   ```
   之后 `Parameters` 2.8 s 编译通过。
2. **`rate/baseBin/capBin/startBin/seed` 统一为 `Mesh.* (refMod q)` 形式**。
   早先（RESUME §12）曾因 `pin_constants` 的 `decide` 在此形式下膨胀到 28 GB 而回退；
   在 (1) 把 `pin_constants` 改成纯重写后，该形式恢复正常（`GroupAll` 34 s 通过）。
   同时保留 `rate_eq/baseBin_eq/capBin_eq/startBin_eq` 与
   `startBin_refMod/baseBin_refMod/width_refMod` 作局部改写。
3. **`GroupAll` 的 6 处机械错误全部修完**：
   - `HistBank30.past_cap30`：`e1/e2'` 先证 `hb1/hb2 : bound ≤ ideal (rate q) j - 1`
     （`by omega`），再 `unfold e30 HistTile.e; exact min_eq_left hb1`；
   - `PackedPower30.shifted30`：`rw [rate_eq hm, baseBin_eq hm]` 后转发 `PackedPower.shifted`；
   - `ScalarLayers30.trimScalar30`：加 `Good q`/`Good q0` 参数，用 `*_refMod` 引理改写
     `span/baseBin/width`；
   - `fits_bytes30_direct` 等处 `rcases hm` 的分支数从 8 补到 9。

## 5. 剩余工作（三条线）

### A. 9 个素数 11…41（下一步主线）

1. `AlgebraAll.lean`：从 `references/Task4965_backup/` 适配（1617 行）。
   需要把 16 路 `Good` 分支改成我们的 9 路，import 改到本包。
2. Blocks/Base/Fac（⚠️ 注意总文件数须 **≤ 64**，详见 `next-steps/Gemini task/PLAN.md` §0 的合并布局）：
   - 11,13,17（`rate = 2^19, r = 1`）：**不能**复用 `Q9Hist`（`q ∤ 9`）；需直接从 `CommonBands` 构建，模板参考 `Task1e6f865/Q15Blocks.lean`（或 `references/Task4965_backup/Q12Blocks.lean`）；
   - 19,23,29（`rate = 2^18, r = 2`）：直接适配 `references/Task4965_backup/Q19/Q23/Q29Blocks.lean`；
   - 31,37,41（`rate = 2^17, r = 4`）：适配 `Task1e6f865/Q35Blocks.lean`（或 `Q39/Q51Blocks`）。
3. `Checks`：按速率合并为 `Checks19`/`Checks18`/`Checks17`（读 `data/knots_a905.json` 116-bit 页数据，避免超 64 文件上限）。
4. 入口 `interval_cases`：11 个非素数 → `AllNonPrime.allNonPrime`；9 个素数 → 新的 `allPrime`。

### B. 43,47

`q ∤ wheel` 时 `GroupAll.product_unit` 不成立。零数据方案：
把 `FiniteBridge.sharp_bounds` 的 wheel 参数化为 `W·q`，只取 `a ≠ 0` 类；
refMod-49 的非零类直方图逐格不变，无需新数据。注意 `sharp_bounds` 自身也要求
`q ∣ wheel`（`FiniteBridge.lean:70`），所以是“参数化”而不是绕过。

### C. 3,5,7

精度要求 `R·φ(q) ≳ 4–5×10^6`（q=3 → 2^21，q=5,7 → 2^20），而单 Nat 打包
`width × span` 超过内核 `2^29 bit` 上限（实测：`5.37e8` bit OK，`1.07e9` 被拒）。
方案：`Rows`/`PackedPower`/`sampleWord` 按 `L = 2^23` 分块；实测一次
`2.01e8`-bit 内核乘法 3.98 s / 6.9 GB RSS，q=3 七块约 108 次块乘（~7 min）。
q=5,7 用同样结构（块更少）。

## 6. 复现 / 继续开发

```bash
# 开机（腾讯云竞价实例 ap-nanjing）
~/.local/bin/tccli cvm StartInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]'
# 公网 IP 每次 stop→start 都会变
~/.local/bin/tccli cvm DescribeInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]'
# 挂数据盘（不挂 = /data 为空）
ssh -i /home/ycn/下载/1.pem ubuntu@<IP> 'sudo mount /dev/vdb /data'

# 云端编译单个模块
ssh -i /home/ycn/下载/1.pem ubuntu@<IP> '
  export PATH=/data/elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
  cd /data/goldbach-work/lean
  lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll'

# 生成/重算 knots（云端 /data/knots）
python3 compute_knots_a905.py all
python3 assemble_knots.py

# 关机省钱
~/.local/bin/tccli cvm StopInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' \
  --StoppedMode STOP_CHARGING
```

本地仓库工作树：`/home/ycn/文档/goldbach/goldbach-work`。
心跳：每 180 s 跑一次 `python3 tools/goldbach.py beat`。
**提交任务时严禁 `git push`**，一律用 `python3 tools/goldbach.py submit`（保密核验通道）。

## 7. 关键实测数字 / 坑（避免重复踩）

- **内核 Nat 上限 = 2^29 bit（64 MB）**：`5.37e8` bit OK；`1.07e9` bit 报
  “the kernel refused a `Nat` numeral because its size exceeds the maximum”。
  CI 未设置 `LEAN_NAT_MAX_SIZE`。
- **打包层 `span ≤ 2^24`**：只出现在 5 条短引理（`MeshBridge.lean:901/981/984/1032/1064`、
  `CellCheck.lean:2840`），放宽到 `2^26` 即可支持 q=5/7；但 q=3 的 `span ≈ 6.3e7`
  仍需分块（见 C）。
- **不要用 `pkill -9 -x lean` 打断 build**：会迫使 `lake` 重编依赖链（20–40 min、
  10–30 GB RSS）。用 `timeout` 或只杀 `lake` 进程。
- **`decide +kernel` 与 `maxRecDepth`**：`maxRecDepth` 是前端选项，不是内核选项；
  出现 `deep recursion` 时先怀疑前端在展开 `atIndex` 的 `WellFounded.fix`，
  优先把大计算改成“复用已核验引理 + 重写”。
- **`threshold` 是模式匹配 def**：`simp only [threshold]` 不展开，用
  `change <字面量> ≤ n`。
- **GRH 见证要内联**：`fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne`，
  不要先 `def grh : GRHHyp`（`[NeZero N]` 实例合成会失败）。
- **不要在 `Parameters.lean` 顶部 `open PrimePowerAP.Mesh`**：会遮蔽
  `baseBin/capBin/seed/rate/node`。

## 8. 说明

- 本仓库是**阶段性备份**，用于保存已编译模块、数值证书、生成脚本与交接文档；
  不包含 `sorry` 以外的未完成证明内容，也没有向 Goldbach 主仓提交/推送任何东西。
- 云端的完整直方图与日志（`/data/knots/`）未纳入 Git；如需可另行打包。
