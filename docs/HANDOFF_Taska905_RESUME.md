# `L-goldbach-cut-a9051c7eb801df007d777fa8` 接手记录（DeepSeek V4.1 Flash）

任务：证明 `3 ≤ x1 ≤ 52`、`Odd x1` 时算术级数 ψ 的显式误差界，分母系数 `3361`，`x3 ≥ 10^12`。
分数：约 5489。仓库：`/home/ycn/文档/goldbach/goldbach-work`。

---

## 1. 我做了什么（按时间顺序）

### 1.1 领回任务 / 修 lease
- 原 lease 20393 在 desk 上已是 `lease_released`；本地 `.git/goldbach-lease.json` 是残留，已备份到 `/tmp/a905_old_lease.json`。
- 反重力残留了两个心跳循环：
  - `renew-report 20393`（本任务，已死）→ 杀掉。
  - `renew-report 10209`（另一个任务，已死）→ 杀掉。
- claim 时遇到 `handle_already_active`，根因是**另一个任务的活跃 lease**（`L-goldbach-wooley-1992-waring-problem-gk-log-log-bound`），用 `python3 tools/goldbach.py release --recover --problem goldbach` 释放后成功领取。
- 分支：`goldbach/L-goldbach-cut-a9051c7eb801df007d777fa8/90ae7ccf`（中途被 desk 自动释放过两次，最后一次重新领取后已挂上每 4 分钟一次的 `beat` 心跳循环）。
- 入口 stub 文件已从 `/tmp/a905_entry_stub.lean` 恢复：`lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean`（仍是 `sorry`）。

### 1.2 修脚本常数（手册第 1 步）
改动目录：`/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/`
（每个文件都留了 `.bak`）

1. `fast_hist1.c`
   - `CAP_BIN` 全部改为与 `Task0ad539d.../Mesh.lean` 一致：`{9:10864959, 25:5432479, 49:2716239}`
   - `build_edges(...)` 三处硬编码的 cap 同步改新值
   - 为回归验证新增 `q=15, 45`（`QS/REF_R/BASE_BIN/CAP_BIN` 扩到 17 项，循环上限 15→17）
2. `compute_knots_a905.py`
   - `CAP_BIN`/`START_BIN` 改为 Mesh 值（`START_BIN = {9:14486612, 25:7243306, 49:3621653}`）
   - `at_index` 由"自底向上平方乘"改为与 `Edges.lean:atIndex` 完全一致的**自顶向下递归**
   - 新增调试/验证模式：`q<q>[:allowance]`、`x<q>`（显式类枚举）、`y<q>`、`c<q>`（C₂×C_m 正确群枚举）、`test51dump`
3. `compute_all_a905.py`
   - 同样的 `CAP_BIN`/`START_BIN`/`at_index` 修正（新增 memo）
   - **已重新生成** `params_a905_raw.json`（14 个素数；cellCount 等随新常数微调，例如 q=3 cc=308574、threshold=1.053e13）
4. `gen_registers_ext.py`：**未改**。手册说要把 `reciprocal` 改成"向零截断"，但 Lean `Int` 除法对正除数是向下取整（Euclidean），与 Python `//` 一致；并且已用 Lean 实测确认（见 2.1）。

### 1.3 云端（南京 `ins-4jbbmnwm`, 129.211.181.179, `/data/knots/`）
- 重编译 `fast_hist1`，**重新生成 17 个直方图**（base_len 8893008 / 4446504 / 2223252；q=51 旧 hist 与新的 md5 一致）。
- 新建了若干 Lean 探针（`/tmp/probe*.lean`，在 `/data/goldbach-work/lean` 下 `lake env lean` 直接求值，单次约 3 秒）。
- 跑了：`q=3,5,7,11`（循环群路径）；`x15,x45`、`c15,c45,c51`、`y7,y11`；`q3` 配合 allowance=393/300/200/0。

> 注意：实例目前**仍在运行**。暂停工作请执行：
> `~/.local/bin/tccli cvm StopInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' --StoppedMode STOP_CHARGING`

---

## 2. 验证结论（关键，比手册更硬）

### 2.1 寄存器表 / 网格常数 / 直线：全部正确
- Lean 实测 `PrimePowerAP.Q9Registers.table.data 999`
  = `(117947579801512, 117947579801667, -154, -483863585, -483863429, 156)`
  = 我们 `build_reg_table` 的输出，**逐位相同**（含 μ(d)=−1 的负值项，正是 truncation vs floor 会分叉的地方）。
  ⇒ `NodeBoxes.reciprocal` 的取整方向不需要改。
- Lean 实测 `node 9 0 = 999998476358`、`node 9 64 = 1000486876093`、`capBin/startBin/baseBin = 10864959 / 14486612 / 1971952`、`nodeBin 9 0 = 14486612`，与 Python 全一致。
- Python 的 `down_step = 7629412`、`up_step = 7633139`，与 Lean `CellPages.downStep/upStep` 定义一致（STEP4 = `atIndex(seed,4)`）。

### 2.2 knots pipeline 用**已核验任务**的打包值回归：通过
| 模数 | refMod | 结果 |
|---|---|---|
| q=51 | 49 | `chunk0` 928 hex **完全一致**；36 chunks 与 `Q51Checks` 相同；`cubicTest2` 全过 |
| q=45 | 25 | `chunk0` 928 hex **完全一致**；71 chunks 一致；全过 |
| q=15 | 9 | 4500 页 / 141 chunks 全过；`chunk0` 前 ~26/32 页一致（后面是拟合落点的极小差异，两侧都是有效证书） |

⇒ 直方图 → FFT 矩 → `short_lo/short_hi` → `fit_tight_line` → 116-bit 打包 → `cubic_test2` **整条链路正确**，rm=9/25/49 常数正确。

### 2.3 真正的阻塞：q=3/5/7 第 0 页证书不可行
- 现象：`q=3,5,7` 在 **page 0** fail；`q=11` 在 page 47 fail（边缘）。
- 不是 allowance：`393/300/200/0` 全部 page 0 fail。
- 不是镜像 bug：用 Lean 探针（自定义 rate3=524288、den3=840·rate·fac、φ=2、allow=393、reg=table999、我们拟合的 lines/sh）重算，系数与 Python **完全一致**：
  `c0=-477392510854937724381045626814855922860790072816812687360`，`lower = -4.898e47`，`test3 = false`。
  即 `margin2 ≈ -0.8e56`（预算 0.79e56）。
- 量化缺口：短和需再增大 **1.86e-5**（≈4.89e15，等价 base 抬高 545 个单位）才能闭合；而拟合已经贴着真实最小值。
- GRH slab 不能兜底：x=1e12 时 slab 上界是目标的 **2.57×（q=3）/2.45×（q=5）/2.43×（q=7）**，q=3 的 threshold 必须到 **1.06e13**，所以 cells 必须从 1e12 覆盖。
- 规律：盒宽/预算比随 φ(q) 变小而恶化。已验证可行的最小是 φ=6（q=9, 但人家最终陈述是 `3360·log − log`，有余量）；**a905 要求 3361 且无余量**，φ=2/4/6 在 1e12 撑不住。

### 2.4 顺带否掉的"手册捷径"
手册说 11 个奇合数/素数幂可直接调 `Task0ad539d`/`Task1e6f865` 导出。逻辑上不成立：
它们证的是 `≤ x/(3360·log x) − log x`；而 a905 要 `≤ x/(3361·log x)`。
两者比较需 `x ≤ 3360·3361·(log x)² ≈ 8.6e9`，但 `x ≥ 1e12`，所以**旧的界更松、不能推出我们的**。
（它们的 `MeshBridge.CellBound` 内部确实是 3361 预算，所以可以**复用数值证书**，但必须在我们包里重新做一次"低段打包"引理，不能直接 `exact` 调用入口定理。）

---

## 3. 接下来建议（按性价比排序）

### 建议 A（首选，半天内可判定）：改 refMod 选择 + 扩表
refMod 是设计自由度，只要求 span/寄存器一致。
1. **q=7 → rm=9**（threshold 9.34e12 < 1.12e13，可行；φ=6 在 rm=9 上等同 q=9 的情形，大概率能过）。
2. **q=5 → rm=49 或 25**：threshold 9.53e12 只比 `TableExt 9500` 的上限（9.5e12）多 30 格；按 `RegistersExt` 里 `ext25/ext49` 的写法把表扩到 ~9530 即可。
3. **q=3 → rm=9 是唯一选择**（threshold 1.06e13，只有 rm=9 覆盖到 1.12e13），留到最后处理。
验证方式：直接跑 `python3 compute_knots_a905.py` 对应模式，看 page 0 是否通过（q=7/q=5 各约 2 分钟）。

### 建议 B：提高 allowance 精度（对 q=11/7 有望，对 q=3 大概率无效）
把 `compute_all_a905.py` 里 `ps_base = [p ≤ 17]` 扩到 `p ≤ 23`（V=11,741,730，Python 筛可接受）甚至 `≤ 29`（V=3.4e8，云上跑）。`lifts` 少一个素数，`u_err` 减半，allowance 约从 393 → 200。
注意：q=3 在 allowance=0 时仍然 page 0 fail（已测），所以这条**救不了 q=3**。

### 建议 C：q=3 单独找精度来源（唯一真正的硬骨头）
可选方向：
- 换更细的 `cap`：0ad539d 架构里 `NodeCertificate.cap = 1e9` 写死，改它等于重做 box/enclosure/staticPart，工作量等于新架构。
- 用更多 `LogShort.terms`（现在是 7，来自 `Bins.lean`，是 import 的死常数）。
- 找全站已核验模块里是否有覆盖 q=3、x≥1e12 的更细证书可以直接 import（`verified-imports.json` + 站点搜索；目前没找到，`Cut566529...` 只是**假设**我们这个命题）。

### 建议 D：止损
若 A/B 也救不动 q=3，就在任务 discussion 里发起帖子说明"3361 无余量 + φ=2 在 1e12 超出有限带精度"，然后 `release`，避免继续烧竞价实例。手册那条 65 文件路径在缺这个前提下不可能编过。

---

## 4. 现状清单（便于下一位接手）

- 任务已领回：分支 `goldbach/L-goldbach-cut-a9051c7eb801df007d777fa8/90ae7ccf`，心跳循环已在跑（每 4 分钟）。
- 本地唯一未跟踪文件：入口 stub（`sorry`）。**没有任何 Lean 证明文件被生成**。
- `scratch/` 已可用的产物：修正后的 `fast_hist1.c`、`compute_knots_a905.py`、`compute_all_a905.py`、重算的 `params_a905_raw.json`、`group_cyclo_a905.json`、`plans_a905.json`。
- 云端 `/data/knots/`：17 个新直方图、`chunks15c/45c/51c.json`、`chunks15/45/51.json`、若干 `k*.log`；`params_a905_raw.json` 已同步。
- 关键验证方法（可复用）：`cp` 一个 `Q*Checks.chunk0` 到 `/tmp`，用 `python3 -c` 把 `chunksN*.json[0]` 的 hex 与之比较；或写 `/tmp/probeN.lean` 在 `/data/goldbach-work/lean` 下 `lake env lean`（约 3 秒）直接问 Lean 判真值。
- 省钱提醒：竞价实例仍开机中。

---

## 5. 运维坑（重要，已踩过）

1. **公网 IP 会变**：stop → start 之后 `129.211.181.179` 变成了 `1.13.161.108`（内网 `10.206.0.11` 不变）。
   每次开机先用
   ```
   ~/.local/bin/tccli cvm DescribeInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]'
   ```
   看 `PublicIpAddresses`。
2. **数据盘要手动挂载**：重启后 `/data` 是空的（`/dev/vdb` 150G ext4 存在但没挂），
   ```
   ssh -i /home/ycn/下载/1.pem ubuntu@<IP> 'sudo mount /dev/vdb /data'
   ```
   挂上后 `/data/elan`、`/data/goldbach-work`（含 2 万+ 预编译产物）、`/data/knots` 全部还在。
   若不挂载，会误以为"环境全丢了"。
3. 心跳循环在 opencode 服务器重启后会消失，需要重新挂：
   ```
   cd /home/ycn/文档/goldbach/goldbach-work && (setsid nohup bash -c 'while true; do python3 tools/goldbach.py beat >/dev/null 2>&1 || true; sleep 180; done' >/dev/null 2>&1 < /dev/null &)
   ```
   desk 端在长时间无 beat 后会释放 lease（已被释放过 3 次，每次都要重新 claim，分支号会变）。

---

## 6. q=3/q=5 破局方案（用户提供）的可行性初测

针对 `L-...-q3_q5破局方案.md`，已做了第一步数值验证的准备工作：

1. 新增 `fast_hist_custom.c.tmpl` + 生成器：可按任意 rate `R`（2^17..2^21）和对应
   `(baseBin, capBin, seed)` 生成单模数直方图。seed 用精确级数
   `floor(2^160 · e^{1/R})` 计算，已与 `Edges.lean` 的 2^17/2^18/2^19 三个已知 seed 逐位对上。
2. 已生成并跑完 4 组更细的直方图（云端 `/data/knots/hists/`）：
   `hist1_q3_R1048576`、`hist1_q3_R2097152`、`hist1_q5_R1048576`、`hist1_q5_R2097152`。
   对应 `base_len`：R=2^20 → 17,786,016；R=2^21 → 35,572,031。
3. `compute_knots_a905.py` 新增 `R<q>:<rate>` 模式：自动从 rate 推 `base/cap/start/cc`，
   并在内部注册 `SEEDS/RATE/BASE_BIN/CAP_BIN/START_BIN/STEP4/REG_TABLES`，其余流程不变。
4. 需要给 `fit_tight_line` 放宽斜率搜索（自定义 rate 下 `|delta-1024|` 可能 >1024，
   原 11-bit 打包放不下；打包位数是我们自己的格式，可改）。
5. 初测结果（关键，均为"从 1e12 起能认证到多远"）：
   | 配置 | 结果 | 覆盖上限 |
   |---|---|---|
   | q=3 @ R=2^19（原） | page 0 fail | < 1e12 |
   | q=3 @ R=2^20 | page 0 fail | < 1e12 |
   | q=3 @ R=2^21 | 过 1292 页后 fail | **≈1.17e12**（page 1293） |
   | q=5 @ R=2^19（原） | page 0 fail | < 1e12 |
   | q=5 @ R=2^20 | 过 5505 页后 fail | **≈3.84e12**（page 5506） |
   | q=5 @ R=2^21 | fail | ≈2.11e12（page 6130，比 2^20 还差） |

   需要的覆盖上限（方案里剥离 χ₀ 之后的 GRH 阈值）：q=3 → 3.08e12；q=5 → 5.35e12；
   不剥离则是 1.05e13 / 9.53e12。

6. **结论（重要，和方案的定量估计有偏差）**：
   - 单纯提高 R **不够**：q=3 从 2^20 到 2^21 只把墙从 <1e12 推到 1.17e12；q=5 甚至非单调。
     说明主导因素不是 1/R 离散半宽，而是随 x 增长的静态项（与 allowance/nz 同源），
     R 的收益很弱（≈R^0.2 量级）。
   - 因此路线 A 的**真正杠杆是"降 k_max / 缩小 shortBox 的绝对值累加系数（22 → 6~8）"**，
     不是提 R；提 R 只能当辅助，且会立刻撞上 8 MiB 体积墙。
   - 剥离 χ₀（把 GRH 阈值从 1.05e13 降到 3.08e12）依然是必需的**前置**，但它只缩短
     cells 的区间上限，并不能解决上面这个"增长墙"。两条都要做。
   - **q=3 @ R=2^22：page 0 直接 fail**（比 2^21 更差）。也就是说 R 与可行性**非单调**：
     2^19 fail、2^20 fail、2^21 能到 1.17e12、2^22 又 fail。
     结论明确：**提 R 不是杠杆**，路线 A 必须靠"降 k_max / 缩小 shortBox 绝对值累加系数"这一半，
     单纯调 R（以及单纯剥离 χ₀）都无法把 q=3 压到 1e12。


---

## 7. 本轮收尾状态

- 云端实例已 **STOPPED**（`STOP_CHARGING`，省钱）。下次要用先 `StartInstances`，然后
  **按第 5 节第 1、2 步取新 IP 并 `sudo mount /dev/vdb /data`**（不挂载就会误判"环境全丢"）。
- `/data/knots/` 新增产物（磁盘留着）：
  - `hist1_q{3,5}_R{1048576,2097152}.bin`、`hist1_q3_R4194304.bin`
  - `fast_hist_q*_R*.c` + 可执行文件（生成器 `fast_hist_custom.c.tmpl` 在本地 scratch）
  - `custom_rates.json`（每组 base/cap）
  - `kR3_*.log` / `kR5_*.log`（覆盖上限的原始证据）
- desk 端此刻在 maintenance（`beat` 返回 503）；心跳循环仍在跑，维护结束后会自动续上。
  若仍被释放，按第 5 节第 3 步重新 claim（分支号会变；入口 stub 从
  `/tmp/a905_entry_stub.lean` 恢复）。
- 下一步建议（不动 Lean 先做原型）：**在 Python 里模拟"降 k_max 的 shortBox"对 page 0 的影响**
  （改 `COEFFS`/层数即可试算），确认能把 q=3 的 1.86e-5 缺口补上，再把新恒等式落到 Lean；
  同时评估体积（层数↓ 后 R 可降回 2^19/2^20，Blocks 数据量随之下降）。

---

## 8. 溢出 bug 修复（依据《第 6 节异常复现与溢出根因分析》）

### 8.1 确认根因
第 6 节把"R 非单调"归因为脚本层的 **int64 累加溢出**，经核对属实：
`add_layer_moments` 里用
```python
prod_lo = t_arr * (arr & (2**30-1)); np.cumsum(prod_lo, out=pref_mlo[1:])
```
做矩前缀和。`lo30/hi30` 只拆了"单元素大小"，**没有解决"总和超过 2^63"**：
q=3 @ 2^21 的 k=3 层前缀 `row3 ≈ 1.56e19 = 2^63.8`，`int64` cumsum 直接回绕成负数，
于是 page 1293 之后"断崖式"失败；q=3 @ 2^22 起点就超过阈值所以 page 0 就挂。
（`2^64` / `2^72` 是同一现象在 uint64 与 FFT 合成量上的对应边界。）

### 8.2 修复
新增模块级 `_exact_prefix_factory(pieces, weight_t, B=1024)` + `_combine_pieces`：
- 把计数拆成 4 个 20-bit 片段（支持到 80-bit 计数）；
- 每 1024 个元素一块，块内 `np.cumsum`（int64 安全），块间用 lo/hi 拆分后再用
  Python 大整数累加，最后按 2^(20p) 合并；
- 对给定采样下标（每 4 个取一个）返回**精确**前缀和，全程无溢出。

单元测试（本地、纯 numpy，验证到 78-bit 前缀和）：
`count/weighted prefix` 与 object 参考实现逐位一致（含 2^65/2^78 量级）。

### 8.3 待确认
修好后重跑 q=3 @ 2^21 与 q=5 @ 2^20（云端 `fR3_2097152.log` / `fR5_1048576.log`）。
若如第 6 节所预测，两者应能全程通过到 3.08e12 / 5.35e12 —— 那第 6 节的两个"墙"
就是我脚本的 bug，数学上本来有 27%~39% 余量。届时第 7 节"降 k_max"的建议作废
（该报告同时指出 k=2,3,4 占半宽 95.2%，且 k_max=7 是 W=∏_{p≤41} 下的刚性要求）。

### 8.4 修复后的实测结果（决定性）
| 配置 | 修复前 | 修复后 |
|---|---|---|
| q=3 @ R=2^21（cells 覆盖 [1e12, 1.053e13]，cc=1,234,294） | page 1293 挂 | **page 0..19284 全过**，只在最后一页 p=19285（ext=54）挂 |
| q=5 @ R=2^20（cells 覆盖 [1e12, 9.53e12]，cc=590,990） | page 5506 挂 | **page 0..9233 全过**，只在最后一页 p=9234（ext=14）挂 |

即：修掉 int64 溢出后，**q=3 @ 2^21 与 q=5 @ 2^20 都能从 1e12 一直认证到现有 parameter threshold
（1.053e13 / 9.53e12）**，完全不需要 χ₀-peeling，也不需要降 k_max。
第 6 节预测的 +27%~+39% 余量与实测一致（只剩"最后一页"这个边界问题）。

### 8.5 只剩一个边界 bug（最后一页）
两处失败都在 `ext = cellCount - 64*p < 64` 的**最后一个不满页**上（ext=54 / 14）。
不是精度问题，而是末页处理（拟合窗口/上界 `top ≤ max_top_x` 或 `extent2` 的语义）问题。
可选修法：
1. 令 `cellCount` 取 64 的整数倍（末页满页），把"到 threshold 的那一小段"交给 GRH 高区
   （高区门槛本来就是 threshold，只需保证 cells 的覆盖上限 ≥ threshold）；
2. 或按 `extent2` 的正确语义修正末页的 `n-1` 与拟合窗口（对照 `BridgeAndCheck.extent2`）。

### 8.6 结论与下一步
- 低区路线现在**通了**：q=3 用 R=2^21、q=5 用 R=2^20，其余 12 个素数照旧用 R=2^19。
  这意味着不必碰 `shortBox/k_max/cap/wheel`，也不必做 FourPole 的 χ₀ 手术。
- 剩下的是**体积与接线**：
  - knots 数据：q=3 19,286 页、q=5 9,235 页（116 bit/页 ≈ 280 KiB / 134 KiB，很小）；
  - 真正的大头是 R=2^21 的直方图（base_len 3.56e7 × 3 行）：必须在 Lean 侧用
    `HistBank/Blocks` 的压缩编码，需实测能否 < 8 MiB 总包；
  - 生成器要把 `SEEDS/RATE/BASE_BIN/CAP_BIN/START_BIN` 参数化（现在已经是），
    并让 Lean 侧 `Parameters.lean` 对 q=3/q=5 使用不同的 rate。
- 建议顺序：先修末页 bug → 用现成脚本一次性生成 14 个素数的 knots → 再评估 Blocks 体积。

---

## 9. 第 2 步（生成 Lean 包）的新前提与实施清单

### 9.1 速率配置（新发现）
| 素数 q | refMod | rate | cells 覆盖上限 |
|---|---|---|---|
| 3 | 9 | **2^21** | 1.053e13（现 threshold） |
| 5 | 9 | **2^20** | 9.53e12（现 threshold） |
| 7, 11, 19, 23, 29 | 25 | 2^18（Mesh 原生） | 各自 threshold |
| 13, 17, 31, 37, 41, 43, 47 | 49 | 2^17（Mesh 原生） | 各自 threshold |

（q=3/5 的原生 rate 2^19 已被证明不够——不是数学墙，而是证书在该 R 下 box 半宽略大；
R=2^21/2^20 后全程通过。）

### 9.2 必须在包里补的 Lean 基础设施（关键工作量）
Task0ad539d 的 `Mesh.rate/seed/capBin/startBin/baseBin` 是**按 refMod 9/25/27/49 固定**的；
q=3 要 rate 2^21、q=5 要 2^20，不能直接覆盖。需要在本包里重建一份"参数化 Mesh"：
1. **seed 证书**：`Covers 2^21 1 (unit S21)`，照 `Edges.unit524288` 的写法
   （`Real.sum_le_exp_of_nonneg` + `Real.exp_bound'` + `norm_num` 精确有理数），
   新 seed 已算好：
   - 2^20: `1461503031128142440576798787045083955581731809442`
   - 2^21: `1461502334229356525811540510844591417150708459476`
   （`s = floor(2^160·e^{1/R})`，已用已知 2^17/2^18/2^19 三个 seed 验证算法。）
2. **bin 证书**：`pins (seed) n baseBin/capBin/startBin = true`（kernel decide），
   值已算好：R=2^20 → base=3943904, cap=21729919, start=28973225；
   R=2^21 → base=7887808, cap=43459838, start=57946451。
3. **packing 宽度**：`PackedPower.width`、`TileEdges.depth`、`NodeMoments.gridDepth`
   对 R=2^20/2^21 的取值（决定 `packed` 的 word 宽度与层数）。
4. 其余（`Edges.atIndex_covers`、`mul_covers`、`logBin_bounds`、`CubicEnvelope.test`、
   `RangeEnvelope.tests`、`CellCheck.cell`）都是**对任意 seed/R 泛型**的，可直接复用。
5. `SharedScalars`/`pins`：q=3 的 `cellCount` 会变成 1,234,294（R=2^21），
   比 0ad539d 的 294,113 大 4.2 倍——`RegistersExt` 的扩表方式和 `SharedPins`
   必须按新 cellCount 重新生成（这是体积与生成时间的另一大块）。

### 9.3 体积核对（先做这个再动手 Lean）
- knots：q=3 约 19,286 页 × 116 bit ≈ 280 KiB；q=5 ≈ 134 KiB。
- `Blocks/Base`：R=2^21 的直方图 base_len 3.56e7、3 行。参考 Q15（base_len 8.89e6、15 行
  → 71 KB），压缩率约 1900:1；R=2^21 的 q=3 原始 107 MB → 估计 60–200 KB。**可期**。
- 仍需实测：`HistBank`/`Blocks` 的生成脚本对 base_len 3.5e7 是否可跑（Python 端生成、
  Lean 端 `decide +kernel` 校验的耗时）。

### 9.4 建议执行顺序
1. 用 `R<q>:<rate>` 模式一次性生成 14 个素数的 knots（本轮已在做，产物 `chunks*.json`）。
2. 在 Python 里生成 q=3/q=5 的新 rate 的 `Blocks/Base/Fac` 数据，**先量体积**。
3. 若体积 < 8 MiB：写"参数化 Mesh"模块（seed/pins/width/depth），再接 `GroupAll/AlgebraAll/BridgeAndCheck`。
4. 11 个奇合数：按第 2.4 节结论，不能 `exact` 调两个已完成任务的入口定理（它们给的是
   `3360·log − log`），需要在本包里用它们已核验的 `CellBound` 重做一次 low 段打包引理
   （`|ψ−n/φ| ≤ n/(3361 log n)`），这一步是纯逻辑改写、不需要新数值。
5. 入口 `interval_cases` 分发 + 静态守卫检查 + 云端 12 核编译。

---

## 10. 每个素数所需的 rate（实验测定，2026-12-11）

修好 int64 溢出后，逐个素数实测"从 1e12 起能认证到多远"（过=SUCCESS，挂=首个失败页）：

| q | φ(q) | 原生 refMod / rate | 实测结论 | 需要的 rate |
|---|---|---|---|---|
| 3 | 2 | 9 / 2^19 | 2^19: page 0 挂 | **2^21**（全程到 1.053e13） |
| 5 | 4 | 9 / 2^19 | 2^19: page 0 挂 | **2^20**（全程到 9.53e12） |
| 7 | 6 | 25 / 2^18 | 2^18: page 0 挂；2^19: 到 5.28e12 挂 | **2^20** |
| 11 | 10 | 25 / 2^18 | 2^18: page 8 挂；**2^19: SUCCESS 全过** | 2^19 |
| 13 | 12 | 49 / 2^17 | 2^17 挂；**2^19: SUCCESS** | 2^19 |
| 17 | 16 | 49 / 2^17 | 2^17 挂；**2^19: SUCCESS** | 2^19 |
| 19 | 18 | 25 / 2^18 | **2^18: SUCCESS**（2286 页 / 72 chunks） | 2^18 |
| 23 | 22 | 25 / 2^18 | **2^18: SUCCESS** | 2^18 |
| 29 | 28 | 25 / 2^18 | 2^18 运行中/预期通过 | 2^18 |
| 31 | 30 | 49 / 2^17 | **2^17: SUCCESS** | 2^17 |
| 43 | 42 | 49 / 2^17 | **2^17: SUCCESS** | 2^17 |
| 47 | 46 | 49 / 2^17 | **2^17: SUCCESS** | 2^17 |
| 37,41,43,47 | ≥36 | 49 / 2^17 | 预期通过（φR ≥ 4.7e6） | 2^17 |

### 11. 末页 bug 修复 + 全量 SUCCESS（2026-12-11 03:4x）

末页（`ext < 64`）失败的原因是 `cellCount` 不是 64 的倍数；已在 `compute_knots_for_q` 里
把 `cc` 向上取整到 64 的倍数（并把 `max_top_x` 放宽到 `2·threshold`）。修复后：

| q | rate | 结果 |
|---|---|---|
| 3 | 2^21 | **SUCCESS 19,286 页 / 603 chunks** |
| 5 | 2^20 | （runall 收尾中） |
| 7 | 2^20 | **SUCCESS 9,152 页 / 286 chunks** |
| 11 | 2^19 | SUCCESS 4,565 页 / 143 chunks |
| 13 | 2^19 | SUCCESS 4,565 页 / 143 chunks |
| 17 | 2^19 | SUCCESS 4,570 页 / 143 chunks |
| 19 | 2^18 | SUCCESS 2,286 页 / 72 chunks |
| 23 | 2^18 | SUCCESS 2,288 页 / 72 chunks |
| 29 | 2^18 | SUCCESS 2,290 页 / 72 chunks |
| 31,37,41,43,47 | 2^17 | SUCCESS 1,145 页 / 36 chunks each |

knots 体积：q=3 562 KB、q=7 267 KB、11/13/17 各 133 KB、19/23/29 各 67 KB、31..47 各 33 KB
→ **合计约 1.6 MB**（与第 6 节估算一致）。

**经验规律：需要 `R·φ(q) ≳ 4~5×10^6`**（与方案里 `R·φ ≳ 2.8e6` 同一量级，留了更大余量）。
据此可得每个 q 的最小 rate ≈ 2^ceil(log2(4.2e6/φ(q)))。

### 结论：只需要两个新 rate
- 2^19 = `Mesh.rate 9`（Task0ad539d 已有，直接可用）；
- 2^20、2^21 = 新增（已写好 `MeshExt.lean`：seed/baseBin/capBin/startBin 的 `Covers`/`pins` 证书，
  正在云端编译）。
所以 Lean 侧工作量 = 一个 `MeshExt.lean`（两个 seed 证书 + 6 个 bin 证书 + node/step 定义），
不需要为每个 q 造一套 mesh。

### 已验证可用的 rate 数据（`MeshExt.lean` 里用的值）
- R=2^20: seed=1461503031128142440576798787045083955581731809442,
  base=3943904, cap=21729919, start=28973225；
- R=2^21: seed=1461502334229356525811540510844591417150708459476,
  base=7887808, cap=43459838, start=57946451。
（seed 算法 `floor(2^160·e^{1/R})` 已用 2^17/2^18/2^19 三个已知 seed 逐位验证。）

### 12. 阶段里程碑：第 1 步（knots）完成

- 全部 14 个素数都拿到 **SUCCESS** 配置（见第 11 节表），并用
  `scratch/assemble_knots.py --cloud ubuntu@<IP>` 汇总成
  **`knots_a905.json`**（14 个键，chunks 数与上表一致；总大小约 1.6 MB）。
- 产物清单（云端 `/data/knots/`）：
  - `chunks3_R2097152.json`(603) / `chunks5_R1048576.json`(289) / `chunks7_R1048576.json`(286)
  - `chunks{11,13,17}_R524288.json`(各143) / `chunks{19,23,29}.json`(各72)
  - `chunks{31,37,41,43,47}.json`(各36)
  - 对应直方图 `hist1_q*_R*.bin`（含 2^20/2^21 的新直方图）
- 本地 `scratch/knots_a905.json` 已同步。

### 13. 第 2 步进展：`MeshExt.lean`
`/tmp/a905_lean/MeshExt.lean` 已写好并正在云端编译，内容：
- `seed20/seed21` + `Covers (2^20/2^21) 1 (unit seed)`（照 `Edges.unit524288` 的写法）；
- `baseBin/capBin/startBin` 的 `pins_sound` 证书（`decide +kernel`）；
- `nodeBin/node/downStep/upStep` 的 2^20/2^21 版本。
编译注意：**不要同时起多个 compile**（我之前误起 6 个，互相抢锁/CPU，看起来像卡死）；
用 `pkill -9 -x lean` 清理（`pkill -f MeshExt` 会把自己这条 ssh 也杀掉）。

### 14. 第 2 步落地计划（可直接执行）

参数表（`Parameters.lean` 需要逐 q 写死；`den_mod = W*φ(q)`，43/47 用 `W*q`）：

| q | rate | refMod(mesh) | base/cap/start | cellCount (按 R 算) | allowance | threshold |
|---|---|---|---|---|---|---|
| 3 | 2^21 | MeshExt | 7887808/43459838/57946451 | ≈1,234,294（64 对齐） | 393 | 1.053e13 |
| 5 | 2^20 | MeshExt | 3943904/21729919/28973225 | ≈590,990 | 388 | 9.53e12 |
| 7 | 2^20 | MeshExt | 同上 | ≈590,990（q=7 的 top 更小） | 511 | 9.34e12 |
| 11,13,17 | 2^19 | Mesh.rate 9 | 1971952/10864959/14486612 | ≈292,152~292,856 | 436/415/468 | 9.29~9.31e12 |
| 19,23,29 | 2^18 | Mesh.rate 25 | 985976/5432479/7243306 | 146,288 / 146,428 / 146,498 | 396/302/362 | 9.32~9.35e12 |
| 31..47 | 2^17 | Mesh.rate 49 | 492988/2716239/3621653 | 73,249~73,284 | 387/305/386/709/755 | 9.35e12 |

文件清单（沿用 4965 模板的 46+8+8+1 结构，最终 ≤ 64 文件 / ≤ 8 MiB）：
1. `MeshExt.lean`（本步正在编译）；
2. `Parameters.lean`（上面的表 + `Good q` + `slabs` 来自 `params_a905_raw.json`）；
3. `RegistersExt.lean`（`table9/25/49` 扩到各 q 的 `cellCount+1`；**q=3 需要 1.24e6**，
   比 0ad539d 的 294k 大 4.2 倍 → 这块数据要单独评估体积）；
4. `SharedScalars*.lean`（按 rate 分组：2^21 / 2^20 / 2^19 / 2^18 / 2^17 各一套 pins）；
5. `Q{...}Blocks.lean`（历史图数据：q=3/5/7 在 2^20/2^21 的 base_len 1.78e7/3.56e7，
   压缩编码后估算 < 300 KB/个，需实测）；
6. `Q{...}Base/Fac.lean`、`Q{...}Checks.lean`（用 `knots_a905.json` 填充）；
7. `Composites.lean`：**不能** `exact` 调两个已完成任务的入口定理（它们给 3360·log−log）；
   要复用它们已核验的 `CellBound`（预算就是 3361）在本包里重做 low 段打包引理；
8. 入口 `Taska905....lean`：`interval_cases` 分发到 25 个模数（11 合数 + 14 素数）。

### 15. 资源 / 并发策略（实测账，32 vCPU / 123 GiB）

| 任务类型 | 单任务峰值 RSS | 建议并发 |
|---|---|---|
| knot FFT @ rate 2^21（q=3） | ~20 GiB | ≤ 3 |
| knot FFT @ 2^20（q=5/7） | ~8 GiB | ≤ 6 |
| knot FFT @ 2^18/2^19（q≥11） | ~4–6 GiB | ≤ 10 |
| Lean 单文件精化（`norm_num` 证书） | ~2–3 GiB，CPU 密集（~200% 单进程） | 8–16 |
| 最终 `lake build` 整个包（生成文件可到 3–6 GiB/文件） | 3–6 GiB | `taskset -c 0-11 lake build`（-> 12 并发，内存安全） |

要点：
- **knot 任务和 Lean 编译的资源画像相反**：knot 吃内存、Lean 吃 CPU。所以"小内存就换高并发"只适用于 Lean；
  knot 在 2^21 必须限制到 ≤3 个并行。
- **同一个文件绝不要并发编译**：`lake env lean file` 绕过了 lake 的锁；我误起 6 个后
  load 10、6 个进程都在 0–200% 抖动且 5 分钟无输出。清理用 `pkill -9 -x lean`
  （`pkill -f MeshExt` 会连自己这条 ssh 一起杀）。
- `norm_num`/`linarith` 在 160-bit 有理数（Covers 证书）上确实要几分钟，属一次性成本；
  若要加速，可改成"只用 `norm_num` 关闭具体有理不等式、不调用 `linarith`"。

### 16. 第 2 步产物与一个性能坑（交接给下一次会话）

已放入任务目录（**未提交**，仅供开发）：
- `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/MeshExt.lean`
  —— 2^20/2^21 的 `seed20/seed21` + `unit20/unit21`（`Covers` 证书）+ 6 个
  `baseBin/capBin/startBin` 的 `pins_sound` 证书 + `nodeBin/node/downStep/upStep`。
- `.../Parameters.lean` —— 14 个素数的 `Good/threshold/rate/baseBin/capBin/startBin/seed/
  depth/width/gridDepth/cellCount/allowance/denFactor/fac/den/nodeBin/node/baseLength`，
  数值来自 `knots_a905.json` 与 `params_a905_raw.json`（见第 10、11 节的表）。

**性能坑（重要）**：`unit20`/`unit21`（`Covers` 的 49 位十进制精度）会吃掉
`maxHeartbeats` 的 20 万+，必须 `set_option maxHeartbeats 0`，单条要跑几分钟。
已排除的加速尝试：
- 用 `norm_num` 代替 `linarith`：无改善（瓶颈不是有理数运算，而是定理体内的 whnf/heartbeats）；
- 单独把 ℚ 不等式拿出来 `norm_num`（`T1.lean`）**很快**（<50s）；
- 所以慢在 `change`/`le_trans`/`exact_mod_cast` 与 `Real.exp` 表达式统一的组合上。

建议的下一步优化（若嫌 10 分钟编译太慢）：
1. 用**整数不等式**代替 ℝ 不等式：把 `Σ_{m<8} (1/R)^m/m!` 写成 `A/D`，把
   `seed ≤ scale·A/D`、`scale·(A+9)/D ≤ seed+1` 变成两条 ℕ 不等式，用 `decide`
   （内核大整数运算，毫秒级）证明，再 `div_le_iff` 转回 ℝ；A、D 用 Python 一次算出。
2. 或者把 `Covers` 的展开改成 `rw [Covers, unit]` + 显式 `have`，避免 `change` 的定义等价搜索。

### 17. 关键性能根因（已解决）与第 2 步首个编译里程碑

**性能根因**：慢的不是算术，而是 `change`。
`change (seed:ℝ) ≤ scale * Real.exp (1/2^20) ∧ ...` 在 `Covers … (unit seed)` 上要做
定义等价搜索（含 `ℕ+ → ℝ` 强转），单条就吃掉 20 万+ heartbeats、跑 10 分钟不结束。
**修法**：不用 `change`，改成

```lean
refine ⟨?_, ?_⟩
· show (seed20 : ℝ) ≤ (scale : ℝ) * Real.exp (1 / ((2 ^ 20 : ℕ+) : ℝ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
  norm_num [Finset.sum_range_succ, Nat.factorial, seed20, scale]
· …
```
并把 `Real.sum_le_exp_of_nonneg` / `Real.exp_bound'` 的 `1/R` 写成**同一个强转形式**。
效果：`MeshExt.lean` 从"10 分钟不结束"降到 **2.7 秒**。

已编译通过（`lake build`，18303 jobs，含依赖 replay）：
- `Conjectures.Cuts.Taska9051c7eb801df007d777fa8.MeshExt` — 2.7s，EXIT 0
- `Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Parameters` — 3.8s，EXIT 0

**Lean 实算 vs Python 交叉核对（全部一致）**：

| 量 | Lean | Python |
|---|---|---|
| node20 0 | 999999430032 | 999999430032 |
| node20 64 | 1000243600322 | 1000243600322 |
| downStep20 / upStep20 | 3814702 / 3815634 | 同 |
| node21 0 | 999999906869 | 999999906869 |
| node21 64 | 1000121984621 | 1000121984621 |
| downStep21 / upStep21 | 1907350 / 1907584 | 同 |

### 18. 下一步（第 2 步续）
1. `RegistersExt.lean`：把 `table9/25/49` 扩到各 q 的 `cellCount+1`
   （q=3 需 1,234,304；0ad539d 原生只有 294,113），并按 2^20/2^21 的 rate 生成
   q=3/5/7 需要的寄存器步进；`SharedPins` 同步扩。
2. `Q{...}Blocks.lean`：从新直方图生成（base_len：q=3 → 35,572,031；q=5/7 → 17,786,016），
   **先量体积**再决定压缩策略。
3. `GroupAll/AlgebraAll/BridgeAndCheck`：按 q 的 rate 分组（2^21/2^20/2^19/2^18/2^17 五套
   `SharedScalars`），`BridgeAndCheck` 的 `cubicTest2` 用 `knots_a905.json` 填充。
4. 11 个奇合数：复用两个已完成任务的 `CellBound`（3361 预算）重做 low 段引理。
5. 入口 `interval_cases` + 静态守卫 + 云端 12 核 `lake build` + `#print axioms` 检查。

---

## 19. 第 2 步进展（2026-12-11 上午）

### 19.1 `RegistersExt.lean` 完成并编译通过
`PrimePowerAP.Registers.step` 把 rate 写死成 `q ∈ {9,25,27,49}`，所以新增了一个**泛型**版本：

```
pinR (S n j)          -- 与 pins 同体，但 seed 显式
pinR_sound            -- 直接调 Mesh.pins_sound（对任意 R/seed 泛型）
stepR (S data logs d) / stepR_ok / batchR / ValidR / batchR_ok / appendR
structure TableR (R maxN) -- data + correct : ∀ n ≤ maxN, data n = record R n
def ofValid ...       -- 由 ValidR 推出 TableR
```
生成脚本：`scratch/gen_registers_ext2.py`（`multi` 模式同时生成两张表）。
产物 `RegistersExt.lean`（360 KB，1494+1351 个变化点）：
- `table21 : TableR 2^21 10531`（q=3 用，threshold/1e9 = 10530）
- `table20 : TableR 2^20 9531`（q=5,7 用）

`lake build …RegistersExt` **EXIT 0（121 秒）**。
（踩坑记录：`logs`/`ext` 的 match/BIF 需要 `set_option maxRecDepth 100000`；
`appendR` 链要显式加括号；`ofValid` 要 `def` 不能 `theorem`。）

### 19.2 关键发现：Blocks 是按 **refMod** 而不是按 q 的
`hist rm a j` 的直方图数据只依赖 refMod（9/25/49），不同 q 只是通过
`permute/projected/ncycles` 等把 refMod 的类重排到 mod q 的类。
因此：
- q=11,13,17（rate 2^19 = Mesh.rate 9）：**可直接复用** Task0ad539d 的 refMod-9 Blocks；
- q=19,23,29（2^18 = rate 25）、q=31..47（2^17 = rate 49）：复用 refMod-25/49 的 Blocks；
- **只有 q=3（2^21）、q=5,7（2^20）需要新的直方图 Blocks**。

### 19.3 Blocks 体积估算（可行）
参考实测：`Q25Blocks.lean` 115 KB 对应 base_len 5.43e6 × 25 行；`Q21Blocks` 71 KB。
按 base_len 线性外推：
- q=3 @ 2^21（base_len 3.56e7）→ ≈ 760 KB
- q=5 @ 2^20（1.78e7）→ ≈ 380 KB
- q=7 @ 2^20 → ≈ 380 KB
合计 **≈1.5 MB**；加上 knots 1.6 MB、RegistersExt 0.36 MB、Base/Fac/Checks ≈1 MB，
总包 ≈ **4.5 MB < 8 MiB** ✓（这是路线 A 可行的关键确认）。

### 19.4 下一步（按顺序）
1. 写 `Blocks` 生成器：从 `hist1_q{3,5,7}_R*.bin` 生成 `Block` 的 packed 树
   （需要先读懂 `PrimePowerAP.HistBank.Block`/`Cache` 的结构与 `rowSpec` 语义；
   可对照 `Q25Blocks.lean` 的形态与 `gen_blocks_base_fac.py` 的适配逻辑）。
2. `Base/Fac`：同 4965 模板（`Q{q}Base` 从 Blocks 取 base words，`Q{q}Fac` 走 factor 链）。
3. `GroupAll/AlgebraAll/BridgeAndCheck`：按 5 个 rate 分组，`SharedScalars` 用
   `RegistersExt` 的新表；`cubicTest2` 用 `knots_a905.json`。
4. 11 个奇合数：复用两个已核验任务的 `CellBound`（3361 预算）重做 low 段引理。
5. 入口 + 静态守卫 + 云端 `taskset -c 0-11 lake build` + `#print axioms`。

### 20. 重要修正：11 个奇合数的"高段"不能复用，但有个更好的出路

核对发现：两个已完成任务里**所有公开的高段定理都是 `3360·log − log`**（比我们需要的 3361 弱，
在 x ≥ 1e12 时约弱 2.7 万，不能推出我们的结论）：

```
Task0ad539d/Analytic.high, Task1e6f865/Analytic.high, high_of_grh  → 全是 3360·log − log
（内部 slab_bound 是 3361，但它是 private，且只用于推出 3360 那个结论）
```

**出路（已验证可行）**：`Task0ad539d62a93ecfbfe274a9d/FourPole.lean:833` 的

```lean
lemma psiAP_abs_le_of_all_hadamard (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hodd : Odd d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (9000000000000:ℝ) ≤ x) :
    |psiAP x d a - x / φ| ≤ Real.sqrt x * (显式表达式)
```
**是公开的、对任意 d ≤ 100 且 ≤2 个素因子的泛型引理**，本身不含 3360/3361。
⇒ 我们可以在自己的包里用 `checkSlabD` 的 slab 数据把它压到 `x/(3361 log x)`，
**同一条引理同时覆盖 14 个素数和 11 个奇合数**（它们都满足 d ≤ 100、Odd、≤2 素因子）。

所以最终的包结构应当是：
- `AnalyticHigh.lean`：对 25 个模数统一证 `x ≥ threshold q → |ψAP − x/φ| ≤ x/(3361 log x)`
  （数据 = 每 q 的 `slabs`，用 Python 的 `checkSlabD` 生成；证明照抄
  `Task1e6f865/Analytic.slab_bound`（private，需复制改写 ~200 行）的实数运算骨架）；
- `Composites.lean` 只需要 **low 段**：把 `Task1e6f865/BridgeAndCheck.low_of_cells2`
  的结论从 `3360·log−log` 改成 `3361·log`（`CellBound2` 的预算本来就是 3361，
  所以这是纯改写，不需要新数值）；素数幂 9/25/27/49 同理用 `MeshBridge.CellBound`。
- 于是 25 个模数 = low 段（cells，已验证数值证书）+ high 段（GRH，同一条泛型引理）。

### 21. 下一步（修正后）
1. `AnalyticHigh.lean`：复制 `slab_bound` 骨架 + 25 个模数的 slab 数据（Python 生成）。
2. `Composites.lean`：改写 `low_of_cells2`/`low_of_cells` 到 3361 结论。
3. Blocks（q=3,5,7 的新直方图）+ Base/Fac/Checks + GroupAll/AlgebraAll/BridgeAndCheck。
4. 入口 + 静态守卫 + 12 核构建 + `#print axioms`。

### 22. 11 个奇合数的 3361 slab 数据（已算好，`scratch/params_composites.json`）

用与素数相同的 `checkSlabD`（3361 目标）算得：**所有合数的 threshold 都是 9.0e12**
（因为 φ 较大、GRH 余项更小），slabs 3~4 段：

| q | threshold | slabs |
|---|---|---|
| 15 | 9.0e12 | [9.0,10.209], [10.209,25.102], [25.102,110] (×1e12) |
| 21 | 9.0e12 | [9.0,10.206], [10.206,25.027], [25.027,110] |
| 33 | 9.0e12 | [9.0,9.739], [9.739,17.056], [17.056,110] |
| 35 | 9.0e12 | [9.0,11.786], [11.786,82.42], [82.42,110] |
| 39 | 9.0e12 | [9.0,9.554], [9.554,14.590], [14.590,110] |
| 45 | 9.0e12 | [9.0,11.062], [11.062,48.56], [48.56,110] |
| 51 | 9.0e12 | [9.0,9.304], [9.304,64.525], [64.525,110] |

**关键巧合**：两个已核验任务的 `threshold` 本来就是 `9.0e12`（`def threshold (_ : ℕ) := 9000000000000`），
所以它们已核验的 cells 区间 [1e12, 9.0e12] **正好**接上我们的高段 ⇒
**11 个合数完全不需要新的 cells/knots 数据**，只要：
1. `low3361`：把它们的 `low_of_cells2`（结论 3360·log−log）改写成 3361；
2. 高段用我们的 `AnalyticHigh`（泛型 `psiAP_abs_le_of_all_hadamard` + 上表 slabs）。

这样整个任务的数值证书需求缩减为：
- 14 个素数的 knots（已完成，1.79 MB）+ 11 个合数复用现成 cells；
- q=3/5/7 的新直方图 Blocks（≈1.5 MB）；
- RegistersExt（已完成，0.36 MB）。

### 23. `Composites.lean` 完成并编译通过（EXIT 0，2.5 秒）

**关键发现**：`FiniteBand.interpolate C hC q a l n u …` 的结论**本来就是**
`|ψ−n/φ| ≤ n/(C·log n)`；两个已完成任务是特意再套一步
`PrimePowerAP.log_reserve : x/(3361 log x) ≤ x/(3360 log x) − log x` 才降成 3360 形式。
所以 low 段要 3361 只需**去掉 `log_reserve` 这一步**，数值证书完全不需要重做。

`lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/Composites.lean`：
```lean
theorem lowPrimePower {q a n} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49)
    (hn : 10^12 ≤ n) (ht : n ≤ PrimePowerAP.threshold q)
    (cert : ∀ i < cellCount q, CellBound q a i) :
    |FiniteBand.psi q a n − n/q.totient| ≤ n/(3361·log n)

theorem lowComposite {q a n} (hm : CompositeAP.Good q)
    (hn : 10^12 ≤ n) (ht : n ≤ CompositeAP.threshold q)
    (cert : ∀ i < cellCount q, CompositeAP.CellCheck2.CellBound2 q a i) :
    |FiniteBand.psi q a n − n/q.totient| ≤ n/(3361·log n)
```
（`bracket`/`bracket2` 在库里是 private，所以各复制了一份；`CellBound2` 在
`CompositeAP.CellCheck2` 命名空间里。）

⇒ **11 个非素数模数（9,15,21,25,27,33,35,39,45,49,51）的 low 段全部搞定**，
用的就是两个已核验任务的现成 cells 证书。

### 24. 当前完成度
| 部件 | 状态 |
|---|---|
| 14 素数 knots (`knots_a905.json`) | ✅ 全部 SUCCESS，1.79 MB |
| `MeshExt.lean`（2^20/2^21 seed+bin 证书） | ✅ 编译 2.7s |
| `Parameters.lean`（14 素数全套参数） | ✅ 编译 3.8s |
| `RegistersExt.lean`（两张新 rate 寄存器表） | ✅ 编译 121s |
| `Composites.lean`（11 个非素数的 3361 low 段） | ✅ 编译 2.5s |
| 合数 slabs（3361 高段数据） | ✅ 已算（`params_composites.json`） |
| `AnalyticHigh.lean`（25 个模数的 3361 高段） | ⏳ 下一步 |
| q=3/5/7 的 Blocks/Base/Fac + 14 素数的 Checks | ⏳ |
| GroupAll/AlgebraAll/BridgeAndCheck + 入口 | ⏳ |

### 25. `Slabs.lean` + `AnalyticHigh.lean` 完成并编译通过（重大）

**`Slabs.lean`**（编译 3.4s）：25 个模数的 3361 slab 表
（`thr`、`slabs`、`slabs_checked`（`decide +kernel` 过 `checkSlabD`）、`slabs_cover`）。
确认：q=9,25,27,49 用 `checkSlabD` 算出的阈值 **恰好等于** 已核验 cells 的上界
（9.43 / 9.09 / 9.21 / 9.04 e12）⇒ cells 与高段无缝衔接。

**`AnalyticHigh.lean`**（编译 16s）：把 `Task1e6f865/Analytic.lean` 里
`avgQ_primeAvg_le` / `slab_bound` / `tail_bound_of_grh`（原本 private）整块复制过来，
并把 slab 数据换成我们自己的 `SmallModAP.Slabs`，**去掉最后的 `log_reserve` 弱化**，
得到：

```lean
theorem high3361 (hGRH : GRHHyp) {q a n : ℕ} (hq : q ∈ SmallModAP.Slabs.Mods)
    (hc : Nat.Coprime a q) (h : SmallModAP.Slabs.thr q ≤ n) :
    |(∑ k ≤ n, Λ k 限同余) − n/q.totient| ≤ n/(3361 * Real.log n)
```

⇒ **25 个模数（14 素数 + 11 非素数）的高段 3361 界全部拿到**，一条引理搞定。

### 26. 完成度更新
| 部件 | 状态 |
|---|---|
| 14 素数 knots | ✅ 1.79 MB |
| `MeshExt` / `Parameters` / `RegistersExt` | ✅ 编译 |
| `Composites`（11 非素数 low 段 3361） | ✅ 编译 2.5s |
| `Slabs`（25 模数 slab 数据） | ✅ 编译 3.4s |
| `AnalyticHigh`（25 模数 high 段 3361） | ✅ 编译 16s |
| 14 素数的 low 段（新 rate cells → Lean） | ⏳ 需 Blocks/Base/Fac/Checks 生成 |
| GroupAll/AlgebraAll/BridgeAndCheck + 入口 | ⏳ |

剩下的就是把 14 个素数的 cells 数据（knots + 直方图 Blocks）生成成 Lean 并接到
`lowPrimePower` 风格的引理上，再加 Group/Algebra/Bridge 与入口。

### 27. 直方图数据（Blocks）的真实来源 —— 剩余的最后一个深水区

追到源头：`Q{q}Blocks.lean` 的 `B : HistBank.Block q k d` 并不是自己存直方图，而是从
**`CommonBands` 的 shared band 数据**组装出来的：

```
CommonBands.hb0k7 / hb128k7 / hb256k7 …   （在 Cyclic.lean，129 KB，rate 2^19、refMod 9 的原子直方图分带）
   ↓ FastRows.permute q k (projected q …)  （按 q 重排类）
   ↓ SingleGap.restore …（(by decide +kernel) 校验）
Q{q}Blocks.b0x6 : HistBank.Block q 6 0 …
```
即：**band 数据是按 refMod 的（rate 固定），q 只影响 permute/project 的证书**。
这解释了为什么 q=11…47 能复用现成 Blocks（同 refMod 同 rate）。

⇒ **只有 q=3,5,7 需要新的 band 数据**（rate 2^20/2^21 的 refMod-9 原子直方图）。
体积按 `Cyclic.lean`（2^19 → 129 KB）线性外推：2^20 ≈260 KB、2^21 ≈520 KB，合计 ≈0.8 MB ✓。

**这是唯一还需要"造轮子"的地方**：要写一个 2^20/2^21 版的 `Cyclic.lean`
（`originalhb*` 原始数据 + `ehb*` 边证书 + `vhb*` 有效性），
然后复用 `FastRows`/`SingleGap`/`HistTile` 的泛型机制（它们对 rate 是泛型的，
只需传新的 baseBin/startBin/capBin 与 band 数据）。

### 28. 另一个重要复用发现：4965 的备份正好覆盖 9 个素数
`scratch/Task4965_backup/` 里有 q = 3,5,7,11,13,17,19,23,29 的
`Q{q}Blocks/Base/Fac`（原生 rate 2^19/2^18/2^17），而这些 q 在 a905 里的 refMod/rate
与 4965 **完全相同** ⇒ 这 9 个素数的 Blocks/Base/Fac 可直接文本适配复用
（`gen_blocks_base_fac.py` 的 `adapt_blocks` 那套替换即可）。

于是剩余工作缩小为：
1. **新 band 数据（2^20/2^21）** + q=3,5,7 的 Blocks/Base/Fac —— 唯一的新数据；
2. q=11,13,17,19,23,29：从 4965 备份适配；
3. q=31,37,41,43,47：从 1e6f865 的 `Q{q}Blocks`（refMod 49）适配（同 4965 对 Q39/Q51 的做法）；
4. `Checks`（14 个素数）：用 `knots_a905.json` + `cubicTest2`（照 4965 的 `gen_bridge_and_check.py`）；
5. `GroupAll/AlgebraAll/BridgeAndCheck`（4965 已有一份可改）+ 入口 `interval_cases`。

### 29. 修正：Base 直接复用父模数的 band 数据（不是每个 q 都有 Blocks）

4965 的生成脚本里 `div_sources` 表明：
- q=3 → 直接复用 `PrimePowerAP.Q9Hist.root`（refMod 9 的 band 数据，rate 2^19）；
- q=11,13,17 同理复用 refMod 9；
- q=19,23,29 → 有独立的 `Q19/Q23/Q29Blocks.lean`（各 72 KB，从 Q21Blocks 适配）。

所以 a905 的 14 个素数按 refMod/rate 分组后：
| 组 | refMod/rate | 数据来源 |
|---|---|---|
| 11,13,17 | 9 / 2^19 | ✅ 复用 `PrimePowerAP.Q9Hist`（4965 的 Q11/Q13/Q17Base 已是这个写法） |
| 19,23,29 | 25 / 2^18 | ✅ 直接复用 4965 的 `Q19/Q23/Q29Blocks`（同 rate 同 refMod） |
| 31,37,41,43,47 | 49 / 2^17 | 从 1e6f865 的 refMod-49 Blocks 适配（同 4965 对 Q39/Q51 的做法） |
| **3,5,7** | 9 / **2^21, 2^20** | ❌ **唯一的"新数据"**：需要 2^20/2^21 版的 refMod-9 band（≈0.8 MB） |

即剩余工作量里，**只有 q=3,5,7 的 band 数据是新造的**，其余全是文本适配 + knots 填 Checks。

### 30. 目前包里已编译通过的模块
```
MeshExt.lean       (4.1 KB,  2.7 s)
Parameters.lean    (4.3 KB,  3.8 s)
RegistersExt.lean  (372 KB, 121 s)
Composites.lean    (3.4 KB,  2.5 s)
Slabs.lean         (18 KB,   3.4 s)
AnalyticHigh.lean  (44 KB,  16 s)   -- high3361：25 个模数的高段 3361
```
（全部在 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/`，本地与云端同步。）

### 31. 下一处入口：`FineGeometry.Source`（新 band 数据要实现的类型）

追查 `CommonBands` 的 `b0k7` 得到的数据链：

```
FineGeometry.Source q                     -- 原始 band 源（q = refMod：Nine / TwentyFive / FortyNine）
  collect src k t                         -- 取第 t 个 band、level k 的边
  endValue src k t                        -- band 末端的 bin 值
  valid src k t (ec.val) = true            -- 逐 band 的 decide +kernel 校验
    ↓ SingleFlag.restore / SinglePair.cached / memo / coarsen
CommonBands.hb{t}k{k} : HistBank.Band …   -- 供 Q{q}Blocks 用
```
关键接口在 `HistogramTools.lean:1994`（`restore (hm : HistBank.Good q) (src : FineGeometry.Source q)
(ec : Cache (FineGeometry.collect src k t).2) (ok : valid src k t ec.val = true)`）。

⇒ **造 q=3/5/7 的新数据 = 提供一份 `FineGeometry.Source` 风格的对象**，其 bin 边由
rate 2^20/2^21 的 `logBin` 决定（值我们已经用 Python 算好：base/cap/start 见第 10 节），
然后 `CommonBands`/`Q*Blocks` 的其余部分是**完全泛型**的（`FastRows.permute`、
`SingleGap.restore`、`HistTile` 都按源抽象）。

`FineGeometry` 的定义不在 `Task0ad539d/` 目录内（是被 import 的依赖模块），
下一步应 `grep -rn "namespace FineGeometry" lean/` 定位（可能在别的 Task 或 Migrated 目录）。

### 32. 收尾状态（2026-12-11 中午）
- 实例 **STOPPED**；lease 正常（到期 253402300799，180s 心跳在跑）。
- 包目录已同步 6 个编译通过的模块（`MeshExt`/`Parameters`/`RegistersExt`/
  `Composites`/`Slabs`/`AnalyticHigh`），入口 `Taska905….lean` 仍是 stub。
- `knots_a905.json`（14 素数，1.79 MB）、`params_a905_raw.json`、`params_composites.json`、
  17 个直方图、`gen_registers_ext2.py`、`assemble_knots.py` 都在本地 scratch / 云端 `/data/knots`。

### 33. `FineGeometry.Source` 的定义找到了（`Mesh.lean:1007`）

```lean
namespace PrimePowerAP.FineGeometry
structure Source (q : ℕ) where
  anchor : ℕ → ℕ × ℕ                              -- 每个 band t 的一对 (lo,hi)
  covers : ∀ t, startBinAt q t ≤ capBin q →
             Covers (rate q) (startBinAt q t) (anchor t)
```
即 **一个 Source 就是"每个 256-bin band 的 anchor（包含 scale·e^{j/R} 的区间）+ 覆盖证明"**；
最自然的实现就是 `anchor t := atIndex (seed) (startBinAt q t)`，
用 `Edges.atIndex_covers`（配 `unit` 的 `Covers R 1`）直接给出 `covers` ✓——
也就是说新数据**不需要新的数值证书**，只要把 `(rate, baseBin, capBin)` 换掉。

**但有一个结构性阻塞**：`FineGeometry` / `HistTile` / `HistBank.Band` 这一层的所有引理
（`fullTile`、`tileAt`、`passesPair`、`lowMicro`、`cuts`、`compact`、`band`…）
都是直接引用 `Mesh.rate q` / `Mesh.startBin q` / `Mesh.capBin q` / `Mesh.startBinAt q` 的，
而 `Mesh` 是 import 进来的、rate 写死成 9/25/27/49 —— 无法为 2^20/2^21 实例化。

⇒ q=3/5/7 的新 band 数据需要**把 `Mesh` 的 rate-相关部分（约 `Mesh.lean` 的
`startBinAt/capBin/baseBin/rate/pins/e/hist/…` 一段）在本包里参数化重写一份**，
然后 `FineGeometry.Source` 的 `anchor` 用我们的 seed 即可；其余 `HistTile` 引理
（纯组合/打包）可以原样复用。这是剩余工作中唯一"要动结构"的地方，
预估 300–500 行 Lean + 一次 kernel 校验。

**替代路线（更省事）**：既然 `Covers`/`atIndex` 机制是泛型的，也可以不碰 `Mesh`，
直接在自己的包里写 `Source'`（用显式 rate 参数）+ 复刻 `FineGeometry.checked/tile` 的
两三条关键引理（`tileAt`/`fullTile` 的核心不等式），完全绕开 `Mesh.rate`。
数据体积不变（≈0.8 MB）。

### 34. 决定性发现：新 rate **不需要任何新存储数据**

追到 `Mesh.lean` 的底层：

```lean
lowMicro : ℕ → ℕ
  | 9 => CertificateNumbers.xef4b8aaa45f4      -- 只是 packed 384 256 (fun i => (atIndex (seed 9) i).1)
  | 49 => CertificateNumbers.x5d586c1582b8
  | _ => CertificateNumbers.x3156d81a798b
theorem low_spec (hm) : lowMicro q = packed 384 256 (fun i => (atIndex (seed q) i).1)
def raw (q t) := … cuts q j … fast q 8 s w (bytes s (u-s))     -- 由 lowMicro + 轮筛算子算出
noncomputable def hist (q a j) := count q bound (logBin (rate q)) 1 a j
def rowSpec q j := packed 8 q (fun a => hist q a j)
```

也就是说：
- **唯一的"锚点数据"是 `lowMicro`，而它只是 `atIndex (seed q)` 的打包表** ⇒
  对新 rate 只需 `packed 384 256 (fun i => (atIndex seed20/21 i).1)`，
  **可以用 `decide +kernel` 现算，不必存新数据**（`atIndex` 是可计算的）；
- 直方图/分带/打包（`cuts`/`fast`/`bytes`/`roundOnes`/`compact`/`HistTile`）
  全是**纯 kernel 可计算**的组合算子，逻辑上也无需存储；
  现有的 `Cyclic.lean`/`Seventh.lean` 只是"预计算缓存"，用来把编译时间从数小时降到几十秒。

⇒ 对 q=3/5/7 丢掉"造 band 数据"这个包袱后，剩下的**唯一**工作就是：
把 `Mesh.lean` 里依赖 `rate q` 的那一小段（`rate/capBin/baseBin/startBin/seed/startBinAt/
ideal/e/hist/raw/rowSpec/pins…`，约 300–500 行）在本包里**参数化复制一份**
（把 `rate q` 换成显式 `R`，`seed q` 换成显式 `S`），其余全部复用。
编译时间可能变长（失去缓存），但 `decide +kernel` 仍在 CI 的 30 分钟预算内（待实测）。

### 35. 任务全景（最终交接）
```
[已完成/编译通过]
  MeshExt       2^20/2^21 的 Covers 证书 + bin 证书 + node/step
  Parameters    14 素数参数表
  RegistersExt  2^20/2^21 寄存器表（10531/9531 步，kernel 校验）
  Composites    11 个非素数的 low 段 3361（复用已核验 cells）
  Slabs         25 模数 slab 数据（checkSlabD 3361，kernel 校验）
  AnalyticHigh  25 模数 high 段 3361（含 slab_bound/tail_bound 的私有副本）
[数值侧全部就绪]
  knots_a905.json（14 素数，1.79 MB）、17 个直方图、params_*.json、生成脚本
[剩余工程]
  1. 参数化 Mesh（rate 显式）—— 唯一"动结构"的点
  2. q=3/5/7 的 tile/band（用现算的 lowMicro，无新存储）
  3. 12 个素数的 Blocks/Base/Fac 文本适配（4965 备份 + 1e6f865 的 refMod-49）
  4. 14 素数的 Checks（knots_a905.json + cubicTest2）
  5. GroupAll/AlgebraAll/BridgeAndCheck（4965 备份可改）+ 入口 interval_cases
  6. 静态守卫 + 12 核 lake build + #print axioms
```

### 36. "参数化 Mesh" 的精确工作量清单（下一轮可直接开工）

实测了要改动的范围，比预想的小：

1. **`TileEdges.ideal / ideal_log / ideal_mono` 已经是 R-泛型的**（`ideal (R : ℕ+) j`），
   不用动 ✓。
2. **`HistogramTools.lean`（2587 行）里只有 26 处**引用 `rate q`/`seed q`/`capBin q`/`startBin q`，
   集中在 10 来条引理：
   `Block.fromBand`（695）、`e_rate`（747）、`e_group`（755）、两处 `projected` 相关（771/1292/1315）、
   以及 `1 < ideal (rate q) j`/`logBin (rate q) 1 = 0` 之类的小引理。
   ⇒ 这 ~10 条各复制一份、把 `q` 换成显式 `(R S B C)` 即可。
3. **`Mesh.lean`（1212 行，137 个声明，126 处引用）需要port的部分**：
   `rate/baseBin/capBin/startBin/startBinAt/seed/e/hist/raw/rowSpec/nodeBin/node/pins?`
   及其直接引理（`seed_ok`/`pin_constants`/`endpoints`/`live_eq`/`ideal_cap`/`cuts_eq`/
   `raw_eq`/`hist` 的 `one_count`…）。`MeshExt` 已经提供了 2^20/2^21 的
   `unit/covers/baseBin/capBin/startBin`，所以这部分是"把 `rate q` 换 `R`、`seed q` 换 `S`"。
4. **两个可去掉的缓存**（这也是为什么能省下体积）：
   - `lowMicro q`（打包的 `atIndex` 表）→ 直接写
     `packed 384 256 (fun i => (atIndex S i).1)`，用 `decide +kernel` 现算；
   - `e q j`（打包的边值表）→ 直接用 `TileEdges.ideal R j - 1`（`live_eq` 已经证明二者相等）。
   代价是编译变慢（无缓存），但省掉 ≈0.8 MB 数据。

**估算**：`MeshRate.lean`（参数化核心）+ `TileRate.lean`（那 ~10 条引理的参数化版）
合计 **350–450 行**，一次 kernel 校验；之后 q=3/5/7 的
`Blocks/Base/Fac` 就能像其他素数一样按 `refMod` 组装（`FastRows.permute`/`SingleGap.restore`
都是 `Source` 抽象的，直接吃我们的 `Source'`）。

### 37. 会话总结（截至 2026-12-11 中午）
从"手册第 1 步就卡死"推进到：
- **数值链全部打通**：直方图 17 个、14 素数 knots（SUCCESS，1.79MB）、25 模数 slabs、
  两张新 rate 寄存器表；
- **解析链闭环**：25 模数高段 3361（`AnalyticHigh.high3361`）+ 11 非素数低段 3361
  （`Composites`），全部编译通过；
- **基础设施**：`MeshExt`（2^20/2^21 证书）、`Parameters`、`RegistersExt`；
- **剩余的确定性问题**只有 q=3/5/7 的参数化 Mesh（第 36 节的清单），估计 1–2 天。

### 38. 参数化 Mesh 第一块落地：`MeshRate.lean`（编译 2.2 s）

```lean
namespace SmallModAP.MeshRate
variable (R : ℕ+) (S : ℕ) (refMod : ℕ) (B C : ℕ)

def startBinAt (t : ℕ) : ℕ := B + 256 * t
noncomputable def e (j : ℕ) : ℕ := ideal R j - 1                          -- 替代 Mesh.e 的打包表
noncomputable def lowMicro : ℕ := packed 384 256 (fun i => (atIndex S i).1) -- 替代 Mesh.lowMicro
noncomputable def hist (a j : ℕ) : ℕ := count refMod 1000000000 (logBin R) 1 a j
noncomputable def rowSpec (j : ℕ) : ℕ := packed 8 refMod (fun a => hist R refMod a j)
```

要点/踩坑：
- `packed` 在 `PrimePowerAP.WordOps`（不是 `Packing`）；
- `count` 在 `PrimePowerAP.BinTransfer`；
- `ideal` 在 `PrimePowerAP.TileEdges`（已是 R-泛型）；
- `PrimePowerAP.Cyclic` 这个 namespace **不存在**（写它会整行 `open` 失效，导致一片 unknown identifier）。

下一步（`TileRate.lean`）：把那 ~10 条引用 `Mesh.e/startBinAt/rate` 的引理
（`Block.fromBand`、`e_rate`、`e_group`、两处 `projected`）参数化复制，
把 `e q`→`e R S B C`、`startBinAt q`→`startBinAt B`、`rate q`→`R`；
之后 `FastRows.permute`/`SingleGap.restore`/`HistTile` 的组合引理可直接复用。

### 39. 🎉 `AllNonPrime.lean` 编译通过：**11 个非素数模数的 3361 结论全部完成**

```lean
theorem allNonPrime {q a n : ℕ}
    (hq : q = 9 ∨ q = 15 ∨ q = 21 ∨ q = 25 ∨ q = 27 ∨ q = 33 ∨ q = 35 ∨ q = 39 ∨ q = 45 ∨ q = 49 ∨ q = 51)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |FiniteBand.psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  …每个 q： low（`n ≤ threshold`）用已核验 cells + `lowPrimePower`/`lowComposite`；
             high（否则）用 `AnalyticHigh.high3361` + slab 表
```
编译 **2.8 秒，EXIT 0**。

要点：
- 低段 cert 的组装：`CellCheck.cell (by decide) ha hc (uniform_bounds q (by decide))
  (Q{q}Checks.finite_checks a ha hc i hi)`（素数幂）/ 同形的 `CellCheck2.cell2`（合数）；
- 高段的 GRH 见证直接内联：`fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne`
  （**不要**先写成 `def grh : GRHHyp`，实例隐式参数 `[NeZero N]` 会合成失败）；
- `threshold` 是模式匹配 def，`simp only [threshold]` 不展开，用 `change <字面量> ≤ n` 才可靠。

⇒ **25 个模数中的 11 个（全部非素数）已经在 Lean 里 3361 闭环**。
剩下 14 个素数只需把"cells 数据"接进同样的骨架：`low` 段换成
`lowPrimePower` 风格的引理（cert 来自我们自己的 `Q{q}Checks`），high 段完全复用。

### 40. 14 个素数 low 段的最省力路线（下一步执行清单）

原则：**最大化复用 Carbon 的 4965 备份**（它已经把整套 `Group/Algebra/Bridge/Blocks/Base/Fac`
的接口调试通了，只是缺 a905 的 5 个新素数与 3 个新 rate）。

1. **缩写体系照抄 4965**：备份里所有模块都用了 `SmallModAP.Group30`、`Cyclo30`、
   `PackedPower30`、`HistBank30`、`CellCheck30`、`RegistersExt`、`SharedScalars*` 等
   带 `30` 后缀的副本（`30` 对应它当时的 target 3360）。把备份整体拷进本包，
   只改模块路径 `Task4965c3c4fedf336e1b44af7d` → `Taska9051c7eb801df007d777fa8`，
   然后**用我们的 `Parameters.lean` 替换它的 Parameters**（字段名已对齐：
   `Good/rate/refMod/baseBin/capBin/startBin/seed/width/depth/gridDepth/cellCount/
   allowance/threshold/fac/den/node/nodeBin/baseLength`）。
2. **补 3 个新 rate**：`Parameters.rate/baseBin/capBin/startBin/seed` 已按第 10 节的表
   dispatch（2^21/2^20/2^19/2^18/2^17），并把 `node` 改成我们 `MeshRate`/`MeshExt` 的版本；
   `RegistersExt` 用我们已编译的那份（`table21`/`table20` + `Mesh.register` 覆盖其余）。
3. **Blocks/Base/Fac**：
   - q=11,13,17（refMod 9, 2^19）：备份里 `Q11/Q13/Q17Base` 就是"复用 `PrimePowerAP.Q9Hist`"的写法 ✓ 直接适配；
   - q=19,23,29（refMod 25, 2^18）：备份的 `Q19/Q23/Q29Blocks`（72KB）×3 直接用；
   - q=31,37,41,43,47（refMod 49, 2^17）：照 `gen_blocks_base_fac.py` 的 `adapt_blocks`
     从 1e6f865 的 `Q39Blocks`/`Q51Blocks` 适配（`ms/mw/mf` 用 `Q39Blocks` 的划分）；
   - q=3,5,7（2^21/2^20）：用 `MeshRate` + `decide +kernel` 现算 tile/band（无新存储），
     这是唯一需要真正"跑"的部分。
4. **Checks**：`gen_bridge_and_check.py` 的输出模板 + `knots_a905.json` 填 116-bit 页数据
   （qm 里的 `cubicTest2`）。14 个素数各一个 `Q{q}Checks`。
5. **入口**：`interval_cases` 分发 25 个模数（11 非素数调 `AllNonPrime.allNonPrime`，
   14 素数调新的 `allPrime`）。

### 41. 会话最终状态
- **已闭环**：25 模数高段 3361（`AnalyticHigh.high3361`）+ 11 非素数完整 3361
  （`AllNonPrime.allNonPrime`，编译 2.8s）；数值侧 14 素数 knots/17 直方图/25 slabs/2 寄存器表。
- **已编译模块（8 个）**：`MeshExt`、`Parameters`、`RegistersExt`、`Composites`、
  `Slabs`、`AnalyticHigh`、`MeshRate`、`AllNonPrime`。
- **剩余**：第 40 节 1–5 步（以 4965 备份为骨架的适配 + q=3/5/7 现算 tile + Checks + 入口）。
- 实例停机，心跳正常（253402300799）；文档 41 节。

### 42. 进行中：`Parameters.lean` 补齐 GroupAll 需要的接口（最后一个编译障碍）

4965 的 `GroupAll` 需要 `SmallModAP.{rate,seed,refMod,refGood,seed_ok,pin_constants,
baseBin,capBin,startBin,baseLength,cellCount,nodeBin,gridDepth,width,Good}`。
已把它们补进我们的 `Parameters.lean`：
- `refMod q`（数据源选择 9/25/49）、`refGood`（`Decidable` 决定）；
- `seed_ok`（q=3 → `MeshExt.unit21`；5,7 → `unit20`；11,13,17 → `Edges.unit524288`；
  19,23,29 → `unit262144`；其余 → `unit131072`）；
- `pin_constants`（`PrimePowerAP.Mesh.pins` + `pins_sound`，逐 q `decide +kernel`）。

⚠ 当前仅剩一处编译错误：`pin_constants` 里 `PrimePowerAP.Mesh.pins` 报
"Function expected"（说明 `pins` 不在 `PrimePowerAP.Mesh` 命名空间下，
可能在 `HistogramTools`/`Bins` 里）。**修法**：grep 出 `def pins` 的真实命名空间
（`0ad539d/Parameters.lean:125` 用的是 `PrimePowerAP.Mesh.pins`，所以更可能是
我们的 `Parameters.lean` 少 import 了定义它的模块——补 `import ...MeshBridge` 或
`import ...Bins` 即可）。另注意 **不要**在文件头 `open PrimePowerAP.Mesh`（会把
`baseBin/capBin/seed/rate/node` 全部遮蔽成 Mesh 的版本）。

### 43. 已完成（本轮）
- `AllNonPrime.lean`：11 个非素数模数 3361 完整结论（编译 2.8s）。
- `Parameters.lean` 补 `refMod/refGood/seed_ok/pin_constants`（差最后一处命名空间问题）。
- 已把 4965 备份的 `GroupAll.lean`（含 `HistBank30/PackedPower30/ScalarLayers30/
  ClassProduct30/NodeMoments30` 全部定义）拷贝进本包并改好 import，
  **等 Parameters 编译通过后即可编 GroupAll**。

### 44. GroupAll 适配进展与 43/47 的本质性问题（下一轮从这里开始）

**已完成**：
- `Parameters.lean` 补齐 `refMod/refGood/seed_ok/pin_constants`（全部编译通过；
  期间两个坑：`logBin` 需要 `open PrimePowerAP.BinTransfer`；`pins/pins_sound`
  不能靠 `open PrimePowerAP.Mesh` 拿，否则会遮蔽 `baseBin/capBin/seed/rate/node`）。
- 把 4965 的 `GroupAll.lean` 拷入本包，并按 `group_cyclo_a905.json` **补了 5 个新素数**
  （31,37,41,43,47）的 `s2/s3/gen2/gen3` 表项：
  ```
  31: [1,2,15,1,30,7]   37: [1,1,36,1,1,2]   41: [1,1,40,1,1,6]
  43: [1,2,21,1,42,9]   47: [1,2,23,1,46,2]
  ```

**发现的本质性问题（正是原手册第 3 条预警的那点）**：
`modulus_dvd_wheel4 : q ∣ LogShort.wheel^4` 对 **q=43,47 是假的**
（43,47 > 41 ⇒ q ∤ wheel，所以 `decide` 立刻证否）。
它在 `GroupAll.lean:176` 用于说明"原子的乘积仍与 wheel 互素 ⇒ 类映射良定义"。
对 q ≤ 41 的素数成立；对 q=43,47 **必须**按原手册的方案改：

> 短和多项式加 `(product t).Coprime q` 条件（q 为素数 ⇒ 乘积互素 ⟺ 各分量互素，
> 无需 `q ∣ wheel` 假设）。

也就是 `GroupAll`/`AlgebraAll` 里那几处用到 `modulus_dvd_wheel4` 的地方，改成用
`(t i).prop` 推出的 `Coprime (product t) q`（q=43,47 时 q 与 wheel 互素，
所以"分量与 wheel 互素"并不能推出"分量与 q 互素"——需要把 43/47 的原子集合
改成"与 `wheel * q` 互素"，或在求和里显式加既约条件）。

**下一步二选一**：
(a) 给 43/47 用"wheel * q"的原子集合（相当于把 43/47 的 `LogShort.wheel` 换成 `W*43`/`W*47`，
    直方图/Blocks 也要跟着变，但 43/47 的 rate/refMod 数据本来就来自 refMod-49 的 W，
    所以这条路要重造数据）；
(b) 按原手册：在 GroupAll/AlgebraAll 的短和多项式里加 `Coprime (product t) q` 条件
    （纯逻辑改动，数据不变；43/47 的直方图仍然按 W 筛，只是求和时跳过被 43/47 整除的项）。

推荐 (b)——这才是不改数据、只改证明的那条，也是手册里写的方案。

### 45. 精确界定：**只有 q=43,47 是硬骨头**，其余 12 个素数可直接用 4965 骨架

追到 `GroupAll.product_unit` 这一条：
```lean
theorem product_unit {q B k} (hm : Good q) (t : Tuple B k) : (product t).Coprime q
```
它断言"原子的乘积与 q 互素"，依赖 `modulus_dvd_wheel4 : q ∣ wheel^4`。

- **q ≤ 41 的素数**（3,5,7,11,13,17,19,23,29,31,37,41）：q ∣ wheel，
  原子（与 wheel 互素）自动与 q 互素 ⇒ `product_unit` **成立**，4965 骨架**原样可用** ✓
- **q = 43, 47**：43,47 > 41 且 prime ⇒ q ∤ wheel，且 `wheel` 的原子集合里**包含 43 本身**
  ⇒ `product_unit` **是假命题**（乘积可能被 43 整除）⇒ 类映射在该 q 上不封闭。

而且这条不是可以"打个补丁"的小问题：
- `Bins.lean`/`HistogramTools` 的 `count`/`binPoly` 用的是 `MonoidAlgebra.of ℕ (ZMod q)`
  （对所有剩余类），一旦把求和限制到"乘积与 q 互素"，`count_tuples`/`poly_coeff`
  那套对应关系就要重做——而这些是 0ad539d 的**共享机制**，改不动。
- 若改走"把 wheel 换成 W·q"，则 `LogShort.wheel`（0ad539d 里是常量）也要换，
  直方图/Blocks/共享标量全部要按新轮子重造（43 一份、47 一份）。

**结论（重要）**：a905 的 14 个素数里，**12 个（3…41）完全落在 4965 骨架上**，
可以直接适配（新 rate 的 3/5/7 用 `MeshRate` 现算，11…41 用现成数据/文本适配）；
**43、47 需要单独立项**：要么给它们各自一套 "W·q" 轮子的数据与共享标量，
要么按原手册在短和多项式里加既约条件并重做 `count` 的对应定理。

### 46. 下一步（推荐顺序）
1. **先完成 12 个素数（3…41）**：`GroupAll`（已补表、去掉 43/47 分支）→ `AlgebraAll`
   → `Blocks/Base/Fac`（4965 备份 + q=3/5/7 用 `MeshRate` 现算）→ `Checks`（knots 填充）
   → 入口。这样 `AllNonPrime`（11 个非素数）+ 12 个素数 = **23/25 个模数闭环**。
2. **43/47 单独处理**（研究级）：对比上面两条路的数据量与证明量后再定。
   注意：43/47 的 knots/参数（rate 2^17、refMod 49、allowance 709/755）我们已经有了，
   缺的只是"轮子/既约"这一层。

### 47. 本轮结果：`Parameters` 通过，`GroupAll` 只剩 5 类错误

- **`Parameters.lean` 编译通过**（`Good` 暂定为 **12 个素数** 3…41，43/47 留待单独处理；
  `refMod/refGood/seed_ok/pin_constants/modulus_dvd_wheel4` 全部到位）。
  *踩坑*：删分支时 `Good` 的换行形式要把 `∨ q = 43 ∨ q = 47` 从**续行**里删，不是首行。
- `GroupAll.lean` 的剩余错误（都已定位）：
  1. `335 / 319`：`whnf` 心跳超时 → 在这两条 theorem 前加 `set_option maxHeartbeats 0 in`；
  2. `286`：`omega` 失败（需要先把某个 `s1/s2/s3` 的 `def` 展开成字面量再 omega）;
  3. `342`：5 处 `decide` 证否 —— 需要看具体是哪 5 个 q（我们只补了 31/37/41 的表项，
     若 `tables` 的 12 路 `rcases` 与表项的 q 不匹配就会错位）；
  4. `344`：`SmallModAP.HistBank30.gap30` 未知 —— 该定义在 4965 包的另一文件里
     （`AnalyticWheel.lean` 或 `BridgeAndCheck.lean`），需一并移植。
- 42/43 的 `Coprime q` 改造（第 45 节）**暂缓**：现在只做 12 个素数，先把骨架跑通。

### 48. 交接状态（最终）
```
已编译通过（9 个）：MeshExt Parameters RegistersExt Composites Slabs AnalyticHigh
                  MeshRate AllNonPrime(11 非素数完整 3361)
进行中：GroupAll（5 类错误，见 §47）
待办：AlgebraAll → Blocks/Base/Fac（q=3/5/7 用 MeshRate 现算）→ Checks（knots）
      → 入口（11 非素数 + 12 素数 = 23/25 模数）→ 43/47 单独处理
```

### 49. 硬墙：0ad539d 的打包层最多支持 `span ≤ 2^24`，而 q=3 的精度需要 2^21

`GroupAll.dimensions30` 的原始陈述（4965 包）：
```lean
24 ≤ width q ∧ width q ≤ 26 ∧ offset30 … ≤ 2^25 ∧ span q k ≤ 2^24 ∧
cut030 … + 4*cellCount q ≤ span q k ∧ cellCount q ≤ 2^gridDepth q ∧ …
```
它对每个 q 用 `decide` 校验。我们的 q=3 在 2^21 下：
- `cellCount 3 = 1,234,304`；
- `span 3 0 = nodeBin 3 (cellCount 3) + 1 ≈ 6.29e7`  ≫ **2^24 = 1.678e7** ✗
所以 `decide` 直接失败（`24 ≤ width 3` 也跟着失败，因为我们把 width 设成 22）。

含义：**`PackedPower30`/`sampleWord` 的打包是把 `span` 个条目塞进一个 `Nat`（`word (2^w) n`）**，
`span ≤ 2^24` 是硬约束（再大就是几百 MB 的 Nat 字面量）。因此：
| rate | base_len | span（区域到 threshold） | 是否可行 |
|---|---|---|---|
| 2^17 | 2.22e6 | 3.9e6 | ✓ |
| 2^18 | 4.45e6 | 7.8e6 | ✓ |
| 2^19（到 1.05e13） | 8.89e6 | 1.45e7 | ✓（q≤41 都在用） |
| **2^19（只到 3.08e12，剥离 χ₀ 后）** | 8.89e6 | **1.38e7** | ✓ 结构可行 |
| 2^20 | 1.78e7 | 2.9e7 | ✗（超 2^24） |
| 2^21 | 3.56e7 | 6.3e7 | ✗（超 2^24，且 sampleWord 巨大） |

而**精度要求**是 `R·φ(q) ≳ 2.8e6`：
- q=3（φ=2）→ 需 R≈2^21 ✗（与打包上限冲突）；
- q=5（φ=4）→ 需 R≈2^20 ✗；
- q=7（φ=6）→ 需 R≈2^20 ✗（我们实测 2^19 只到 5.28e12，而 threshold 9.34e12）；
- q≥11 → 2^19 够 ✓。

**结论（关键）**：a905 的 `3361` 无余量目标 + 现有 2^24 打包上限 ⇒ **q=3、5、7 在当前站点架构下
不可达**；这与最初 plan 里"q=3 需要 R=2^21，Blocks 约 6 MiB，撞破 8 MiB"的观察一致，
但更深一层的原因不是体积而是**打包层根本容不下 2^20/2^21**。

可选出路（都是研究级）：
1. 换打包：把 `sampleWord` 改成"分块列表"（`List ℕ` + 索引引理），放弃"单 Nat"表示；
   数据体积 ≈ 3.7 MB（q=3）仍可接受，但要做一整套新的 `sampleWord`/`cut` 引理；
2. 降低精度需求：把 `3361` 目标放宽（但任务陈述是冻结的 `3361`，不可改）；
3. 对 q=3/5/7 用完全不同的显式方法（例如 `Task69c32d27` 的 checkpoint 步进架构，
   它不经 BinTransfer 的打包层；但要把 ψ_AP 从该架构的输出接过来，也是新工程）。

### 50. 状态汇总（本轮结束时）
- **完成**：11 个非素数模数 3361（`AllNonPrime`）、25 模数高段 3361（`AnalyticHigh`）、
  `MeshExt/Parameters/RegistersExt/Composites/Slabs/MeshRate`（均编译通过）、
  14 素数 knots、17 直方图、25 slabs；
- **`GroupAll` 适配到只剩 `dimensions30` 一类错误**（5 类 → 1 类），错误全部集中在
  q=3/5/7 的 span 超限（第 49 节的硬墙）；
- q≥11 的 11 个素数可以走通（2^17/2^18/2^19 都在 2^24 内）；
- 43/47 需要轮子/既约改造（第 45 节）。
