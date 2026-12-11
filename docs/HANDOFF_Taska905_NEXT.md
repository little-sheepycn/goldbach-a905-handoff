# a905 交接（精简版）

> 任务 `L-goldbach-cut-a9051c7eb801df007d777fa8`（约 5,487 分）
> 目标：`3 ≤ x1 ≤ 52`、`Odd x1`、`x3 ≥ 10^12` 时
> `|ψ_AP(x3; x1, x2) − x3/φ(x1)| ≤ x3/(3361·log x3)`
> **完整细节/踩坑记录**见 `HANDOFF_Taska905_RESUME.md`（50 节），本文件只讲"现在在哪、下一步做什么"。

---

## 1. 环境（每次开工先做这三步）

```bash
# 1) 开机（spot 实例，用完立刻关）
~/.local/bin/tccli cvm StartInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]'
# 2) 取当前公网 IP（每次 stop→start 都会变！）
~/.local/bin/tccli cvm DescribeInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' \
  | python3 -c 'import json,sys;d=json.load(sys.stdin)["InstanceSet"][0];print(d["PublicIpAddresses"][0])'
# 3) 挂数据盘（不挂 = 以为环境丢了）
ssh -i /home/ycn/下载/1.pem ubuntu@<IP> 'sudo mount /dev/vdb /data'
# 关机省钱
~/.local/bin/tccli cvm StopInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' --StoppedMode STOP_CHARGING
```

云端：`/data/goldbach-work/lean`（2 万+ 预编译依赖）、`/data/knots`（直方图/脚本/日志）、
工具链 `/data/elan/toolchains/leanprover--lean4---v4.36.0/bin`。
单文件编译：`lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.<模块>`。
**并发**：Lean 单文件 ~2–3 GiB 可开 8–16 个；knot FFT（2^21）单个 ~20 GiB 只能 2–3 个。
**绝不同时编同一个文件**（`lake env lean` 绕过锁）；清理用 `pkill -9 -x lean`（不要 `pkill -f MeshExt`，会杀掉自己的 ssh）。

lease/心跳：工作树 `/home/ycn/文档/goldbach/goldbach-work`，心跳循环每 180s 一次 `tools/goldbach.py beat`。
若被 desk 释放：`rm -f .git/goldbach-lease.json; git stash -u; python3 tools/goldbach.py claim L-goldbach-cut-a9051c7eb801df007d777fa8 --problem goldbach`。
**提交时严禁 git push**，用 `submit`。

---

## 2. 已经完成并编译通过（9 个模块，在 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/`）

| 文件 | 作用 | 编译 |
|---|---|---|
| `MeshExt.lean` | 新 rate **2^20/2^21** 的 `seed`+`Covers` 证书、6 个 `baseBin/capBin/startBin` 的 `pins` 证书、node/step | 2.7s |
| `Parameters.lean` | 12 个素数（3…41）的参数表 + `refMod/refGood/seed_ok/pin_constants/span` | 3s |
| `RegistersExt.lean` | 泛型寄存器机制 + `table21 : TableR 2^21 10531`、`table20 : 9531` | 121s |
| `Composites.lean` | **11 个非素数的 low 段 3361**（复用两个已核验任务的 cells） | 2.5s |
| `Slabs.lean` | 25 个模数的 3361 slab 表（`checkSlabD` 核验 + 覆盖引理） | 3.4s |
| `AnalyticHigh.lean` | **25 个模数的 high 段 3361**（`high3361`） | 16s |
| `MeshRate.lean` | rate 参数化的网格核心（`startBinAt/e/lowMicro/hist/rowSpec`） | 2.2s |
| `AllNonPrime.lean` | **11 个非素数模数完整 3361 结论**（high+low 拼接） | 2.8s |
| `GroupAll.lean` | 4965 备份的群/直方图/打包层（已适配 31/37/41 表项） | 差 1 类错误，见 §5 |

**数值资产**（本地 `scratch/` + 云端 `/data/knots`）：`knots_a905.json`（14 素数，2003 chunks，1.79 MB）、
17 个直方图、`params_a905_raw.json`、`params_composites.json`、`gen_registers_ext2.py`、`assemble_knots.py`。

---

## 3. 六个决定性发现（省得重新踩）

1. **完成的任务给的是 `3360·log − log`，比我们需要的 `3361` 松**，不能直接 `exact`。
   但 `FiniteBand.interpolate 3361` 的结论**本来就是** `n/(3361 log n)`——去掉
   `PrimePowerAP.log_reserve` 那一步即可 ⇒ `Composites.lean` 就是这么来的。
2. **`FourPole.psiAP_abs_le_of_all_hadamard` 是公开且泛型的**（d ≤ 100、Odd、≤2 素因子），
   本身不含 3360/3361 ⇒ 用 `checkSlabD` slab 压到 3361，一条引理覆盖全部 25 模数。
3. **旧的 knot 脚本有 int64 累加溢出**（`row3 ≈ 1.56e19 > 2^63`），曾把"R 非单调"误判成数学墙；
   已换成精确分块前缀和（单测到 2^78 逐位一致）。**末页 bug**（`cellCount` 非 64 倍数）也已修。
4. **每个素数需要的 rate**：`R·φ(q) ≳ 4~5×10^6`
   → q=3: 2^21；q=5,7: 2^20；q=11,13,17: 2^19；q=19,23,29: 2^18；q≥31: 2^17。
   全部实测 SUCCESS（14 个素数的 knots 已入库）。
5. **直方图 Blocks 按 refMod 共享**（9/25/49），不按 q ⇒ 只有 q=3/5/7 需要新数据；
   而且 `lowMicro`/`e` 两个缓存**可以现算**（`packed 384 256 (atIndex S ·)` / `ideal R j - 1`），
   所以新 rate **不需要存新数据**（只是编译变慢）。
6. **`2^24` 不是硬墙（重要修正）**：它只出现在 5 条短引理里（`MeshBridge.lean:901/981/984/1032/1064`、
   `CellCheck.lean:2840`），作用是 `rowCap < 2^96`、`limit + 1408·rowCap < 2^95`。
   把这些常量放宽到 `2^26`（`rowCap' = 2^79`，仍有 5 bit 余量）后 q=3 的
   `span0 = 6.29e7 < 2^26` ✓、q=5/7 的 `span0 ≈ 3.13e7 < 2^25` ✓ ⇒
   **q=3/5/7 可行**，只需复制 ~110 行引理并改常量 + 把 `width 3/5/7` 设为 24。
   （注意：真正的成本是内核在 ~189 MB 的 packed Nat 上做大整数运算，需要先跑探针确认；
   `sampleWord` 本身是分块 bit 运算，不是 `packed w n` 的 O(n²) 平铺构造——我最初用平铺
   `packed 24 1e6 …` 的基准是**测错了对象**。）

---

## 4. 各模数状态

| 组 | 模数 | 状态 |
|---|---|---|
| 11 个非素数 | 9,15,21,25,27,33,35,39,45,49,51 | ✅ **3361 完整证完**（`AllNonPrime`） |
| 高段（全部 25 个） | — | ✅ `AnalyticHigh.high3361` |
| 素数 11,13,17,19,23,29,31,37,41 | 9 个 | ⏳ 只差：Blocks/Base/Fac 适配 + Checks（knots 已就绪），2^19/2^18/2^17 都在 2^24 内 ✓ |
| 素数 43,47 | 2 个 | ❌ 需"轮子/既约"改造：43,47 > 41 ⇒ `q ∤ wheel` ⇒ `product_unit : (product t).Coprime q` 是假命题 |
| 素数 3,5,7 | 3 个 | ⏳ 可行（放宽 5 条引理到 `2^26` + `width=24`），需先跑内核耗时探针 |

---

## 5. 两条剩下的硬路（按性价比）

### (A) 先把 9 个素数（11…41）做完 → 20/25 闭环
1. `GroupAll.lean` 只剩 `dimensions30` 一处的 `decide` 失败（q=3/5/7 的 span 超限）；
   把 `SmallModAP.Good` 临时限制在 **9 个素数 {11,…,41}**（或 12 个去掉 3/5/7）即可编译通过。
2. `AlgebraAll.lean`（4965 备份，改 import + 同样的 Good 限制）。
3. Blocks/Base/Fac：`Q19/Q23/Q29Blocks` 直接复用；`Q11/Q13/Q17Base` 复用 `Q9Hist`；
   `Q31..41` 从 1e6f865 的 refMod-49 文件按 `gen_blocks_base_fac.py` 的 `adapt_blocks` 适配。
4. `Checks`：`gen_bridge_and_check.py` 模板 + `knots_a905.json` 的 116-bit 页数据。
5. 入口 `interval_cases`：11 非素数 → `AllNonPrime`；9 素数 → 新的 `allPrime`。

### (B) 43/47（研究级）
`product_unit` 对 q>41 不成立。两条：
- 把 43/47 的原子集合改成"与 `W·q` 互素"（要重造直方图/Blocks，并替换 `LogShort.wheel`）；
- 或按原手册：短和多项式加 `Coprime (product t) q` 条件，并重做 `Bins.count` 的对应定理
  （共享机制，改不动 ⇒ 需自建副本）。

### (C) 3/5/7（硬墙）
精度要 2^21，打包层上限 2^24 span。三条：
1. 换打包：`sampleWord` 改为分块列表（`List ℕ` + 索引引理），数据 ~3.7 MB 仍可接受；
2. 对这三个模数走 `Task69c32d27` 的 checkpoint 步进架构（不经 BinTransfer 打包层），
   把 ψ_AP 从该架构接出来；
3. 已有 `MeshRate.lean` 可作为 (1) 的基础（rate 参数化核心已就位）。

---

## 6. 一句话现状
**11/25 模数已完整证完（3361），高段 25/25 已证完；9 个素数（11…41）可走通（只差数据适配）；
43/47 需轮子改造；3/5/7 撞上打包层 2^24 硬墙。**
所有已完成模块均已 `lake build` 通过并与云端同步；数据资产齐全；没有待提交内容（入口仍是 stub）。

---

## 7. 最新修正（依据《第49节核验与破局方案》）

1. **`2^24` 是我误判的"硬墙"**：它只是 5 条短引理里的保守常量
   （`MeshBridge.lean:901/981/984/1032/1064`、`CellCheck.lean:2840`），
   放宽到 `2^26` 后 `rowCap' = 2^79`，距 `2^96` 还有 5 bit 余量 ⇒ **q=3/5/7 可行**。
   落地动作：①`Parameters.width 3/5/7 := 24`；②在本包复制上述 5 条引理、把 `2^24/2^25` 改成 `2^26`；
   ③先跑一个"内核大整数运算耗时/RSS"探针（`sampleWord` 分块路径，不是平铺 `packed`）。
   注意：我先前用 `packed 24 1e6 …` 做的基准**测错了对象**（平铺构造是 O(n²)）；
   实测 n=1e4 秒级、n=1e6 >60s，但真实路径 `rows.data` 是分层 band 组装 + 分块 bit 运算。
2. **q=43/47 有零数据方案**：因 q 是素数且 `a ≢ 0 (mod q)`，
   `{gcd(m, W·q)=1 ∧ m≡a}` = `{gcd(m, W)=1 ∧ m≡a}` ⇒ **refMod-49 的现有直方图/Blocks 逐格不变**；
   只需把 `finitebridge.sharp_bounds` 的 `wheel` 参数化为 `W·q`、丢弃 `a=0` 类即可。
   注意：`sharp_bounds` 本身也要求 `q ∣ wheel`（`FiniteBridge.lean:70`），所以是"参数化"而非"绕过"。
3. **保留 band 缓存**（`Cyclic` 那样，2^20/2^21 合计 ~0.8 MB）：不要全靠 `decide +kernel` 现算，
   13.9 万个 band 现算有 CI 30 分钟超时风险。
4. `Task69c32d27` 证的是**无算术级数**的 θ 界，接不出 ψ_AP ⇒ 不要走那条备选。

---

## 8. 实测：Lean 内核的 Nat 大小上限 = **2^29 bit（64 MB）**

用二分测出（云端 `lake env lean`，`decide +kernel`）：

| Nat 位数 | 结果 |
|---|---|
| 2.68e8 | OK |
| **5.37e8 (= 2^29)** | **OK** |
| 1.07e9 (= 2^30) | ✗ `the kernel refused a Nat numeral because its size exceeds the maximum` |
| 1.51e9 | ✗ 同上 |

CI 里**没有**设 `LEAN_NAT_MAX_SIZE`（grep 过 `deploy/jenkins/*`、`lakefile.toml`），所以这就是默认硬上限。

对照"一个打包行 = width × span bits"（width=24）：

| q | rate | span | 行位数 | 是否 < 2^29 |
|---|---|---|---|---|
| 11…17 | 2^19 | 1.57e7 | **3.76e8** | ✓ |
| 19…29 | 2^18 | 7.8e6 | 1.88e8 | ✓ |
| 31…41 | 2^17 | 3.9e6 | 9.4e7 | ✓ |
| **5,7** | 2^20 | 3.13e7 | **7.5e8** | ✗（超 1.4×） |
| **3** | 2^21 | 6.29e7 | **1.51e9** | ✗（超 2.8×） |

⇒ **2^19 是单 Nat 打包可行到的最大 rate**。要让 q=3/5/7 也走通，必须让"一行"不要作为单个 Nat 出现：

1. **确认打包路径**：`sampleWord` 的 `Mixer`/`horner`/`stripe`/`prefixW` 路径是**按块**处理
   （`m` 个子词），而 `rows.data c` 才是整行长 Nat。若上层引理只需要**分块**结论
   （不需要把 189 MB 的整行具体算出来），那么 q=3/5/7 仍可行；这需要逐个引理核对
   （重点是 `MomentWords`/`lowMoment_eq`/`samples_eq` 是否引用了 `data` 的整行值）。
2. 若确实需要整行：给 q=3/5/7 的 `sampleWord` 做 **4 段切分**（每段 span < 2^27），
   或按核验报告的建议先做 **χ₀-peeling** 把 q=3 的 `cellCount` 缩 3.4 倍
   （2^21 的 span 降到 1.9e7 → 行 4.5e8 ✓ 刚好在 2^29 内；q=5/7 在 2^20 只需 1.4× 余量，
   peeling 后 3.13e7→~1e7 → 2.4e8 ✓）。
3. `LEAN_NAT_MAX_SIZE` 是内核环境变量、CI 未设置 ⇒ 不能靠它。

---

## 9. 分块方案的内核探针实测（关键风控，已通过）

按建议测了"两个 `2.01e8`-bit Nat 在 Lean 内核相乘"：

```lean
example : ((Nat.shiftLeft 1 201000000) * (Nat.shiftLeft 3 201000000)) % 4 = 0 := by decide +kernel
```
**结果：3.98 s，峰值 RSS 6.9 GB**（远低于 16 GiB）。

对照分块方案（块长 `L = 2^23`、`width = 24` ⇒ 单块 `2.01e8` bit、两块乘积 `4.03e8 < 2^29`）：

| 项 | 估计 |
|---|---|
| 单次块乘 | 4 s |
| q=3（M=7 块）单层类对（2 类） | 7×7 = 49 次 ≈ **3.3 min/层** |
| q=5,7（M=4 块）单层类对（4/6 类） | 16 次 ≈ 1 min/层 |
| 七层 + 全部类对（q=3） | **约 20–45 min** ⚠️ 逼近 CI 的 30 min 源编译预算 |

**结论**：分块方案**时间和内存都可行**，但 `L = 2^23` 对 q=3 偏紧。建议：
- **q=3 用 `L = 2^22`**（单块 1.0e8 bit、乘积 2.0e8，单次 ~1 s，块数 14，总时间≈同量级但单步更省内存）；
- q=5/7 用 `L = 2^23`（M=4）；
- 若仍偏紧，把 q=3 的 Checks 拆到**多个** `Q3ChecksA/B/C…` 文件（各文件独立编译，可并行 + 分摊单文件时间）。

## 10. 收口方案（三线并行，最终 25/25）
| 线 | 模数 | 做法 |
|---|---|---|
| A | 11…41（9 个素数） | 原版单 Nat 路径（2^17/2^18/2^19 全部 < 2^29 ✓），只差 Blocks/Base/Fac/Checks 适配 |
| B | 43,47 | `sharp_bounds` 的 wheel 参数化为 `W·q`，**复用 refMod-49 非零类直方图**（零新数据） |
| C | 3,5,7 | `Rows`+`PackedPower`+`sampleWord` 按 `L≈2^22/2^23` 分块（约 250–350 行），保留 band 缓存 |

已完成且**零改动**的部分：`knots_a905.json`、`MeshExt`、`RegistersExt`、`Slabs`、
`AnalyticHigh`、`AllNonPrime`、`Composites`、`MeshRate`、`Parameters`。

---

## 11. 最新进展（本轮）：GroupAll 的 2^24 问题已绕过，剩 6 处细节

- 把 `SmallModAP.Good` 暂时限定为 **9 个素数 {11,13,17,19,23,29,31,37,41}**
  （即单 Nat 打包能支持的那批；q=3/5/7 等分块方案做完后再加回，可用 `GoodExt`）。
  `Parameters` 的所有 case split 与 `seed_ok` 分支同步从 12 → 9。
- **`GroupAll.dimensions30` 报错消失** ✓（第 49 节说的 2^24 问题就此绕过）。
- 现在 `GroupAll` 只剩 **6 处**、集中在两个 namespace：
  | 行 | 问题 |
  |---|---|
  | 396, 399 | `HistBank30`：`unfold e30 HistTile.e SmallModAP.rate at *; exact min_eq_left (by omega)` 里 `omega` 失败（我们的 `rate` dispatch 多分支，omega 无法归约；需要在 `unfold` 后先 `rcases hm` 或用 `split`） |
  | 498 | `PackedPower30`：Type mismatch（应为我们 `span/baseBin` 的定义形状与 4965 不同） |
  | 624, 634, 636 | `ScalarLayers30`：`rw [href]` 找不到模式（同理，`refMod` dispatch 多了分支；把 `href` 的具体形式对上即可） |

### 建议的修法（都是机械的）
- 396/399：把 `unfold … at *; exact min_eq_left (by omega)` 改成
  `rw [show e30 q j = min HistTile.bound (ideal (R) j - 1) from rfl]` 之类，或者
  `rcases hm with rfl | … <;> (unfold …; exact min_eq_left (by omega))`（逐 q 归约）。
- 624/634/636：`href` 的形式是 `SmallModAP.refMod q = SmallModAP.refMod q0`；
  `rw [href]` 找不到是因为目标里的 `refMod` 已被 `unfold`（或 `s1/s2/s3` 展开）替换，
  把 `href` 的 lhs 写成展开后的形式，或在 `rw` 前加 `simp only [SmallModAP.refMod]`。
- 498：对照 `SmallModAP.span/baseBin` 的实际定义（`span q k = nodeBin q (cellCount q) + 1 - k*baseBin q`）
  调整类型即可。

**关键**：这些都是"4965 包袱 → 我们 dispatch"的机械差异，不再有任何架构性问题。

---

## 12. 试错的教训（避免重复）

**不要**把 `SmallModAP.rate/baseBin/capBin/startBin/seed` 改成 4965 的
`Mesh.rate (refMod q)` 形式来"对齐定义"。试过一次：`GroupAll` 的构建从
163s/10 GB 膨胀到 **8 分钟仍未完成、RSS 升到 28.5 GB**（核心是那些
`decide +kernel` 的 `Fin (size q)` 命题在 `refMod` dispatch 下变重）。
已回退成**直接 dispatch**（`rate : ℕ → ℕ+` 逐 q 字面量）。

正确做法：为那 4 条 `ScalarLayers30`/`PackedPower30` 的失败加**局部等式引理**，例如
```lean
theorem baseBin_eq (q) : SmallModAP.baseBin q = PrimePowerAP.Mesh.baseBin (refMod q) := by
  rcases … <;> rfl   -- 或 decide
```
然后 `rw [baseBin_eq]` / `simp only [baseBin_eq]`（同理 `capBin_eq/startBin_eq/seed_eq/rate_eq`），
只在这几处使用，避免全局改定义。

## 13. GroupAll 剩余 6 处的精确修法
- **396/399**（`HistBank30`：`e1`/`e2'` 两个 `min_eq_left` 的 `omega` 失败）：
  `unfold` 列表里**去掉 `SmallModAP.rate`**（保留 `e30`/`HistTile.e`），
  让 `ideal (rate q) j` 保持为原子项；`omega` 就能用 `n : bound < ideal R j` 关闭。
  （`e2'` 里那句 `show … ideal (Mesh.rate (SmallModAP.refMod q)) …` 也删掉，直接 omega。）
- **498**（`shifted30`）：加 `baseBin_eq` 后 `rw [baseBin_eq]` 再 `exact PackedPower.shifted …`。
- **624/634/636**（`ScalarLayers30` 的 `rw [href]`）：`href` 是 `refMod q = refMod q0`；
  在 `rw` 前加 `simp only [SmallModAP.refMod]`（或先展开 `span/nodeBin/baseBin` 再 rw）。

## 14. 注意：`pkill -9 -x lean` 可能打断依赖的 .olean 写入
本轮中断过几次 build，之后跑 `lake build …Parameters` 时发现 `lake` 在**重新编译依赖**
（日志里出现 2000+ 行 `MeshBridge`/`HistogramTools` 的 linter warning，而不是 "Replayed"），
耗时 6 分钟仍在继续。这是**一次性的依赖重建**（十几分钟），不是卡死；
期间不要以为是自己代码的问题。下次尽量让 build 自然结束再打断。

## 15. 重要教训：**不要用 `pkill -9 -x lean` 打断 build**

打断之后 `lake` 会**重新编译依赖链**（`MeshBridge`/`HistogramTools`/`Mesh`…，这些正是 0ad539d
当年要跑很久的部分），一次 20–40 分钟、RSS 10–30 GB。看起来像"我改的代码卡死"，其实不是。
本轮因此浪费了两次长编译。**正确做法**：`timeout <秒数> lake build …` 让 build 自己退出，
或者等它跑完；真要杀就杀 `lake` 进程（`pkill -f "lake build"`）而**不要** `pkill -x lean`
（杀到 kernel 进程会留下不完整的 olean）。

## 16. 本轮已落地的修改（下次直接 `lake build` 验证）
`Parameters.lean`：
- `Good` = 9 素数（11,13,17,19,23,29,31,37,41）；相应 case-split/`seed_ok` 分支改 9；
- `rate/baseBin/capBin/startBin/seed` 保持**直接字面量 dispatch**（不要改成 `Mesh.rate (refMod q)`，
  会把 `decide +kernel` 拖到 28 GB）；
- 新增 5 条对齐引理：
  `rate_eq`、`baseBin_eq`（`= Mesh.<x> (refMod q)`，9 路 `rfl`），
  `startBin_refMod`、`baseBin_refMod`、`width_refMod`（`refMod q = refMod q0 → …`，81 路 `simp_all`）。

`GroupAll.lean`：
- 396/399：`unfold e30 HistTile.e at *`（**去掉** `SmallModAP.rate`，保持 `ideal (rate q) j` 为原子项），
  `e2'` 里那句 `show … Mesh.rate …` 删除，直接 `exact min_eq_left (by omega)`；
- 498 `shifted30`：先 `rw [rate_eq hm, baseBin_eq hm]` 再 `exact PackedPower.shifted …`；
- 618 `trimScalar30`：新增 `(hq : Good q) (hq0 : Good q0)` 参数；两处 `hsp` 改成
  `unfold span nodeBin; rw [startBin_refMod hq hq0 href, baseBin_refMod hq hq0 href]; omega`；
  `hw` 改用 `width_refMod hq hq0 href`。

## 17. 当前卡点：`Parameters.lean` 里有一个 `decide +kernel` 要 10+ 分钟 / 20 GB

现象：`lake build Parameters` 在依赖全部 replay 之后，单文件精化 580s 仍未结束、RSS 21 GB。
之前 12 素数版本只需 3 s，说明是**某条 `decide +kernel`**（最可能是 `pin_constants` 的
`pins (seed q) 1000000000000 (startBin q)`，用 `maxRecDepth 100000` 放行后真的开始算）：
```
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pin_constants … := by
  have tests : pins (seed q) 43 (baseBin q) = true ∧ pins … 1e9 … ∧ pins … 1e12 … := by
    rcases hm with … <;> decide +kernel
```
（之前低 recDepth 时它直接报 "deep recursion"，等于从没算过；现在算起来极慢。）

**下一步（按顺序）**：
1. 用 `set_option profiler true` 重编一次，确认到底哪条声明慢（profiler 每条命令打点）；
2. 若是 `pin_constants`：把 `1e12` 那一项的 `pins` 换掉——不必 `decide +kernel`，
   可以直接用 0ad539d 已核验的 `logBin (rate q) 1e12 = Mesh.startBin (refMod q)`（`Mesh.pin_constants`）
   再 `rw [startBin_eq]`（只对 9 个原生 rate 的 q，`Mesh.pin_constants` 已有 3361 的 4 个 refMod 版本，
   我们需要的 refMod 9/25/49 都在其中，只需把 q 映射到 refMod 的对应项）；
3. 或干脆把 `pin_constants` 拆成三条独立引理，逐个测时间。

## 18. 最终修正（2026-12-11 14:20）：`Parameters` 与 `GroupAll` 都已编译通过

> 本节覆盖 §12/§17 的旧结论。

- `pin_constants` 的卡死根因是前端用 `decide +kernel` 展开 `atIndex` 的 `WellFounded.fix`
  （`maxRecDepth` 是前端选项；调到 100000 后变成 632 s / 21 GB 仍不结束）。
  **修法**：改成纯重写，转发已核验的 `PrimePowerAP.Mesh.pin_constants (refGood hm)`：
  ```lean
  theorem pin_constants {q : ℕ} (hm : Good q) :
      logBin (rate q) 43 = baseBin q ∧ logBin (rate q) 1000000000 = capBin q ∧
      logBin (rate q) 1000000000000 = startBin q := by
    have h := PrimePowerAP.Mesh.pin_constants (refGood hm)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  ```
  之后 `Parameters.lean` **2.8 s** 通过。
- 因为卡死已消失，§12 的“不要改成 `Mesh.rate (refMod q)`”警告**作废**：
  现在 `rate/baseBin/capBin/startBin/seed` 已统一为 `PrimePowerAP.Mesh.* (refMod q)`，
  并保留 `rate_eq/baseBin_eq/capBin_eq/startBin_eq` 与三个 `*_refMod` 改写引理。
- `GroupAll` 的 6 处机械错误全部修完：
  396/398 用显式 `hb1/hb2` + `min_eq_left`；`shifted30` 先 `rw [rate_eq, baseBin_eq]`；
  `trimScalar30` 加 `Good q`/`Good q0` 并用 `*_refMod`；`fits_bytes30_direct` 的 `rcases` 补到 9 支。
  云端结果：**`Build completed successfully (18307 jobs)`，34 s**。
- 当前：**10 个模块编译通过**（上述 9 个 + `GroupAll`），入口仍是 `sorry`。
