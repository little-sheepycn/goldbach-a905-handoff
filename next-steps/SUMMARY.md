# 本轮核验与修改总结（Gemini task）

> **角色**：`Gemini task`  
> **时间**：2026-12-11（北京时间）  
> **详细文档**：
> - [`next-steps/Gemini task/PLAN.md`](Gemini%20task/PLAN.md) — 三线收口（A: `11…41` / B: `43,47` / C: `3,5,7`）执行指令与 `≤ 64` 文件预算
> - [`next-steps/Gemini task/AUDIT_AND_FIXES.md`](Gemini%20task/AUDIT_AND_FIXES.md) — 全仓核验结果、已修错误与剩余注意事项

## 1. 核验通过的核心资产

- **非素数与高区证明完整**：`AllNonPrime.lean`、`Composites.lean` 已闭合 11 个非素数模数的 3361 界；`Slabs.lean`、`AnalyticHigh.lean` 已闭合全部 25 个奇数模数的高区（GRH）界，`Slabs.thr` 与 `Parameters.threshold` 对 14 个素数逐一匹配；全仓无 `sorry`、`axiom`、`native_decide`（入口桩文件除外）。
- **底层与参数模块自洽**：`MeshExt.lean`、`RegistersExt.lean`、`Parameters.lean`、`GroupAll.lean` 逻辑正确，`Parameters.pin_constants` 通过纯重写转发 `PrimePowerAP.Mesh.pin_constants`。
- **数据文件校验一致**：`knots_a905.json` 分块数与升档后的 `cellCount` 完全匹配；`group_cyclo_a905.json` 与 `plans_a905.json` 完整覆盖 14 个素数的所有阶与缺失乘法计划（`[11,15,18,20,21,23,28,36,40]`）。

## 2. 本轮发现并修正的 5 处问题

1. **修正 `data/params_a905_raw.json` 过期参数**：原文件仍为升档前的旧 `rate`（`3,5` 为 `2^19`、`7,11` 为 `2^18`、`13,17` 为 `2^17`）与旧 `cellCount`，与 `Parameters.lean` 和 `knots_a905.json` 冲突。已全面更新为升档后的精确值，并用精确整数 `atIndex` 验证 14 个素数全部满足 `topNode >= threshold`。
2. **修正 `README.md` §5.A.2 对 `q=11,13,17` 的 Blocks 错误路线**：原文档建议复用 `PrimePowerAP.Q9Hist`（`refMod 9`），因 `11,13,17 ∤ 9` 在数学上不可行，且 `Task1e6f865` 的 `Q33/39/51Blocks` 采样率不匹配。已更正为基于 `CommonBands` 按 `rate = 2^19, r = 1` 构建（参照 `Task1e6f865/Q15Blocks.lean` 或 `references/Task4965_backup/Q12Blocks.lean`）。
3. **规避 CI 64 文件上限陷阱**：若按 14 素数各拆 4 个文件会达 ~71 文件，超平台 64 文件限制。已在 `Gemini task/PLAN.md` §0 固化 **44–49 文件合并布局**（按采样率合并 `Checks19/18/17/357`、合并 `Base+Fac`、精简 `SharedScalars`）。
4. **修正 `Parameters.lean` 误导注释并明确 C 线隔离**：修正 `denFactor` 的误导性文档注释（仅改注释，未改证明代码）；并明确 `Parameters.lean` 中 `refMod 3/5/7 => 9` 与 `gridDepth = 21/20` 不一致，因此 `q=3,5,7` 须走独立的 `ChunkedCore` 命名空间对接 `MeshExt`，不得并入 `SmallModAP.Good`。
5. **标注 `scripts/` 硬编码风险**：`gen_*.py`、`regen_parameters.py` 等脚本硬编码了 `params_4965.json` 与 `Task4965` 路径，已在 `AGENTS.md`、`README.md` 和 `AUDIT_AND_FIXES.md` 中标注严禁直接运行覆盖 `lean/`。

## 3. 本轮文件改动清单

| 路径 | 动作 | 说明 |
|---|---|---|
| `data/params_a905_raw.json` | 修改 | 更新为升档后的精确 `rate`/`gridDepth`/`cellCount`/`topNode` |
| `lean/.../Parameters.lean` | 修改 | 修正 `denFactor` 文档注释（零代码改动） |
| `next-steps/SUMMARY.md` | 新增 | 本轮核验与修改总结（本文件） |
| `next-steps/Gemini task/PLAN.md` | 新增 | `Gemini task` 制定的三线收口执行计划与文件数预算 |
| `next-steps/Gemini task/AUDIT_AND_FIXES.md` | 新增 | `Gemini task` 全仓核验报告与修复明细 |
| `AGENTS.md` | 新增 | Agent 接手必读入口、角色目录约定与硬性红线 |
| `README.md` | 修改 | 顶部增加入口提示、修正 §5.A.2、补充 64 文件预算与脚本警告 |

## 4. 角色索引

| 角色 | 目录 | 状态 | 说明 |
|---|---|---|---|
| `Gemini task` | `next-steps/Gemini task/` | 已归档 | 全仓核验、修数据、制定三线收口 PLAN |
| `deepseek-opencode` | `next-steps/deepseek-opencode/` | **当前执行** | 按 PLAN 落地 AlgebraAll / Blocks / Checks / 入口 |

## 4. 2026-12-11 17:00 追加核验与修复（`Gemini task`，基于 `0889de2`）

- **已修复 `AlgebraFactor.lean` 全部 8 处编译错误 + 2 处隐蔽坑**：
  1. `packFinAux_eq` 改用 `packed, word`（原 `PrimePowerAP.WordOps.packed` 不存在）；
  2. `initialWord30` 改用 `IntegerMixer.sumWords` + `TraceMachine.difference`（消除 `Finset.sum` 在 `Q*Fac.lean` 中 `whnf` 卡死风险），`initialWord30_eq` 改用 `TraceIdentities.difference_eq`；
  3. 补回被误删的 `init_valid30`；
  4. 修正 `eval30_add` 方向与乘序 `ring`；
  5. `fromPackedFrom1` / `fromPacked1With` 改用 `have hcoll := collect_read ...; dsimp only at hcoll` 解决 `rw` 匹配失败；
  6. 新增 `instance instDecidableValidParity` 修复 `combinedData30` 实例合成失败。
- **已提前排雷 `AlgebraTrace.lean` 2 处必挂点**：补全 `open PrimePowerAP.TraceMachine`，并修复 `expand30` 中 `Nat.add` 与 `Nat.cast_add` 的匹配问题。
- **下一步细致指引**：见 [`next-steps/Gemini task/ALGEBRA_FIX_AND_NEXT.md`](Gemini%20task/ALGEBRA_FIX_AND_NEXT.md)（先验证 `AlgebraFactor`/`AlgebraTrace`/`AlgebraAll`，随后以 `q=11` 打通 `SharedScalars` → `Q11Blocks` → `Q11BaseFac` → `BridgeAndCheck` → `Checks19` 全链路）。

## 5. 2026-12-11 17:42 解除 SharedScalars 与 CompositeBand 两处阻塞（`Gemini task`，基于 `bc39c8f`）

- **`SharedScalars.lean`**：删掉 `scalarInput30` / `box*_1`（消除 105 GB `whnf` 爆内存），新增统一引理 `fromPrimePower1`（由 `PackedPower.base_vanish` + `packed_lt` 证明 `SP.eval (2^64) < (2^64)^n`，对小于或大于原 span 均成立），直接零 `whnf` 复用 `Q9Family.s1` / `Q25Family.s1` / `Q49Family.s1` 构建 `s17_1` / `s29_1` / `s37_1`。
- **`CompositeBand.lean`**：补齐全部 9 个 A 线素数 `{11,13,17,19,23,29,31,37,41}` 的 SmallWindow 6 阶段掩码表 `km32/mm32 .. km1/mm1`（经脚本逐位验证 `route2Bool` 全 `true`，且 `km/mm < 2^(8*q)` 无重叠）。

### 第 5 轮（Gemini task，A 线 q=11 全链路闭环：`AnalyticWheel` + `BridgeAndCheck` + `Checks19`）
- 新增 `AnalyticWheel.lean`（覆盖全部 9 个 A 线素数 `{11,13,17,19,23,29,31,37,41}` 的 `errNum`/`endpointError`/`uniform`/`Rank30`/`Period30`，不修改 `Parameters.lean`）。
- 新增 `BridgeAndCheck.lean`（`SharpPow4`/`NodeCert2`/`CellCheck2`/`CellPages2`/`JointClassGate2` + 内置 `SharedPins` 三速率覆盖；直接复用 `Task0ad539d` 的 `Table 9/25/49`，零 `RegistersExt` 依赖，直接对接 `AnalyticHigh.high3361` 输出 `3361` 界）。
- 新增 `Checks19.lean`（`q = 11` 完整闭环：143 个 knot chunk、4565 页检查、10 个剩余类 `gate0..gate9` 与首个完整素数主定理 `Q11Checks.q11_3361`）。
- 详见 `next-steps/Gemini task/Q11_CLOSE_GUIDE.md`。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`92b24ac`）

1. **修复 `SharedScalars.lean` 4 处报错**：
   - 删除触发递归深度的 `base_total30`，在 `next30` 的 `wide` 中先 `unfold SP30` + `generalize SmallModAP.refMod q = r0` 再直接复用 `PackedPower.base_total r0` 与 `norm_num [PrimePowerAP.HistTile.bound]`（与已通过的 `sp_eval_lt` 同构）。
   - `fromPrimePower1` 中用显式 `Nat.mod ... = ...` 引理搭配 `hc.trans hmod` / `hmod2.symm`，解决 `Exact` 的 `.mod` 与 `Nat.mod_eq_of_lt` 的 `%` 不匹配问题。
2. **修复 `AlgebraTrace.lean` 3 处报错**：
   - 抽出 `tagOf_div4 / tagOf_p1 / tagOf_p2` 三条私有引理，先 `change` 将 `Nat.mod` 转为 `%` 再由 `omega` 秒证（无需 `interval_cases d`）。
   - `asValid30` 的 `hval` 改用局部全称辅助引理 + `rintro _ _ _ rfl rfl rfl` 同步替换依赖 `dite` 中的 `d / p1 / p2`，彻底解决 `motive is not type correct`。
   - `combined30_eq` 与 `output30_eq` 均将 `split_ifs` 替换为显式 `by_cases h1 : ... = 2 <;> by_cases h2 : ... = 2` + `if_pos/if_neg`，消除分支命名错位。
3. **输出后续全链路路线图**：新建 `next-steps/Gemini task/ROADMAP_TO_SUBMIT.md`，给出 52–53 文件 CI 预算表与 Phase 1–5 并行分工（Phase 1 `q=11` 首闭环 → Phase 2 A 线 9 素数 → Phase 3 B 线 43/47 → Phase 4 C 线 3/5/7 → Phase 5 总装压测）。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`88e906f`）

- 云端已通过：`SharedScalars`（44s）、`AnalyticWheel`（32s）、`CompositeBand`、`Q11Blocks`、`AlgebraFactor`。
- **修复 `AlgebraTrace.lean` 4 处报错**：
  - `tag_decomp`：先 `change` 将 `Nat.mod` 转为 `%`，再 `split_ifs with h1 h2 <;> simp only [decide_eq_true_eq] at h1 h2 <;> omega`。
  - `indicator30`：补齐第 504 行内层 `(((if ...) * x ... : ℕ) : ℤ)` 括号（根治 `Bool → ℕ` 类型错与 532/534 连锁报错），并显式化 `by_cases hs1/hs2` 与 `simp [ne]` / `simp [hne]`。
- **修复 `BridgeAndCheck.lean` 2 类报错 + 提前排雷 `Checks19.lean`**：
  - 将 `BridgeAndCheck.lean`（2 处）与 `Checks19.lean`（1 处）的 `SmallModAP.AnalyticHigh.GRHHyp` 统一修正为 `Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp`。
  - `SharedPins.pinsOf` 改用 `pins_mono` + `by decide`（外加 `set_option maxRecDepth 32768 in`），消除 `dsimp only [refMod, cellCount]` 递归超限。
- **下一步**：应用补丁后云端依次编译 `AlgebraTrace → AlgebraAll → BridgeAndCheck → Q11BaseFac → Checks19`，冲击首个闭环里程碑 `Q11Checks.q11_3361`。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`6fb1c17`）

1. **结构性修复 `BridgeAndCheck.lean` 的 `(kernel) deep recursion`（零 `maxRecDepth`）**：
   - `node_eq_ref` 原先 `rfl` 左右两侧分别为 `Mesh.node 9 i` 与 `Mesh.node (refMod 11) i`，因参数未先归约导致 kernel 走 `lazy_delta_reduction` 展开 `Mesh.node` 触发深递归；改为先 `rw [hr : refMod q = r]` 再 `rfl` 命中 `Mesh.node r i = Mesh.node r i` 语法快路径。
   - 顺手清理 `BridgeAndCheck.lean` 仅剩的 2 条 linter 警告（`letI` → `let`，`field_simp <;> ring` → `field_simp`）。
2. **修复 `AlgebraTrace.lean` 第 520–526 行 `indicator30`**：
   - 原 `simp only [hterm]` 先把 `index t = index t` 化成 `True`，导致带 `index t = index t` 的 `hterm` 根本未匹配；现改为 `unfold paritySum; dsimp only; simp only [eq_self, and_true, hterm]` 并将 `hterm` 条件简化为 `tagOf p1 p2 (divisor t / 4) = divisor t`。
   - 同时替换弃用的 `if_pos`/`if_neg` 警告为 `ite_true`/`ite_false`。
3. **全库 21 个 Lean 文件整体体检通过**：
   - 文件数 `21 / 64`，总大小 `1.08 MiB / 8.00 MiB`。
   - 零 `sorry / admit / axiom / native_decide / unsafe`，零 `Task4965` 残留或错误 `GRHHyp` 引用。
   - 记注未被引用的本地模块：`RegistersExt.lean`（363.6 KiB，暂留待 C 线 `q = 3` 确认是否需要超过 `9.5e12` 的寄存器表）与 `MeshRate.lean`（1.7 KiB，后续总装前可确认清理）。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`7435252`）

1. **`AlgebraTrace.lean` 整体性修复（解决 576/584/663/670 同源问题）**：
   - 新增两条通用引理 `paritySum_two`（`s = 2 → paritySum s f = f false + f true`）与 `paritySum_other`（`s ≠ 2 → paritySum s f = f false`）。
   - `combined30_eq` 与 `output30_eq` 全部改用 `simp only [paritySum_two/other ...]`，只展开 `paritySum` 而不把 `h1/h2` 泄漏进 `positive30`/`negative30`/`entry30` 的参数，彻底消除 `entry30 (s2 q)` vs `entry30 2` 失配与弃用警告。
2. **`BridgeAndCheck.lean` 整体性修复（解决 `node_eq_ref` kernel 递归 + 清掉 326/327 警告）**：
   - 拆为 9 条独立顶层引理 `node_eq_ref11..41`（用 `by simp [node]` 走方程引理 `node.eq_*`，彻底避免裸 `rfl` 在 kernel 展开 `node`/`Mesh.node`），`node_eq_ref` 内先 `rw [show refMod q = r by decide]` 再分发，全程零 `maxRecDepth`。
   - 清理 `compare_bounds2` 第 326/327 行多余的 `<;> ring` 警告。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`04e7eba`）

- 云端已通过：`AlgebraTrace`、`AlgebraAll`（2.6 s）及此前 16 个模块；当前剩余两个资源/内核阻塞：`Q11BaseFac`（53.9 GB RSS + line 256 `LEAN_NAT_MAX_SIZE` 拒收级联触发 line 262/268/274 `deep recursion`）与 `BridgeAndCheck`（2400 s 超时 + 30 GB RSS）。
1. **根治 `Q11BaseFac` 的 `LEAN_NAT_MAX_SIZE` 与 54 GB OOM（`AlgebraFactor.lean` + `Q11BaseFac.lean`）**：
   - 定位到 `Q11FacA0B1D5.box2`（`rate=2^19, d=5, φ(5)=4`）用 `packFin` 将 4 个 281M 位大数拼成 1.124G 位单个 `Nat`，突破 Lean 4.36 默认 `2^30` 位 `LEAN_NAT_MAX_SIZE` 上限，导致 `box2` 失败并级联引发 `box3/4/5` 的 kernel 递归爆炸；同时 `unpackFin` 反复位移掩码 140 MB 大数导致内存飙升至 54 GB。
   - 在 `AlgebraFactor.lean` 中用 `listFin`（内部以 `IntegerMachine.force` 逐项强制归约，返回 `List ℕ`，单元素 ≤ 35 MB）+ `IntegerMachine.read` O(1) 读取彻底替换 `packFin`/`unpackFin`，并同步更新 `Q11BaseFac.lean` 全部 24 个 `box` 类型为 `List ℕ`（零 `maxRecDepth` 增加，同时永久消除 `q=17/23/43/47` 的大 `φ(d)` 隐患）。
2. **解耦 `BridgeAndCheck` 超时并铺好 `SharedPins` 157× 复用路径（`BridgeAndCheck.lean` + `SharedPins.lean` + `Checks19.lean`）**：
   - 定位到 `BridgeAndCheck.lean` 超时源于末尾内嵌的 84 批共 8,009 个 `testTiles`（205 万次 `exactEdge` kernel 归约）。
   - 将 84 批 tile 迁出至独立文件 `SharedPins.lean`（同步更新 `Checks19.lean` import），使 `BridgeAndCheck.lean` 立即恢复 ~10 s / < 2 GB 编译；并在 `BridgeAndCheck.lean` 新增 `pins_extend` 引理 + 公开 `pins_mono`。
   - **云端 1 秒加速检查**：若 `grep -rn ": Pins " Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/` 找到 `Task0ad539d` 公开导出的 `Pins 9/25/49`，即可将 `SharedPins.lean` 从 8,009 个 tile 缩减为 **51 个尾部 tile**（`r=9`: 0 个，`r=25`: 31 个，`r=49`: 20 个，~15 s / < 2 GB）。
3. **沉淀避坑清单（坑 7–9）**：已同步写入 `next-steps/Gemini task/ROADMAP_TO_SUBMIT.md`。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`a8f792a`）

- 结合 `head -n 45` 快验定位：`BridgeAndCheck.lean` 的 352 s+ / 29.9 GB 卡死根因在 `endpoints` 第 39 行——`simp only [node_eq_ref hm, PrimePowerAP.Mesh.node, ← PrimePowerAP.TileEdges.quick_eq]` 中 `← quick_eq` 静默未命中，导致 `decide +kernel` 退化为线性求值 `atIndex`（1,565 万步）。
- **修复 `BridgeAndCheck.lean`**：新增 `node_eq_fast`（用严格 `rw [h, ← posNode_eq, ← FastEnd.value_eq]` 强制切到 O(1) 查表的 `FastEnd.value`），并将 `endpoints` 拆成 9 条独立顶层引理 `endpoints11..41` 再由 `rcases hm` 分发（零 `maxRecDepth`）。
- **同步避坑清单**：在 `ROADMAP_TO_SUBMIT.md` 补充坑 10（加速重写一律用 `rw` 而非静默 `simp only`）。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`c950b8f`）

1. **彻底剥离 `SharedPins` 逻辑出 `BridgeAndCheck.lean` 并切换 `endpoints` 至 `TileEdges.quick`**：
   - 将 `separated2`（含 4 路 `decide +kernel` 并拆为 `sep_base9/25/27/49`）、`exact_facts2`、`pins_of_tiles`、`pins_extend`、`pins_mono` 整体迁至 `SharedPins.lean`；`BridgeAndCheck.lean` 仅保留纯桥接逻辑，零 `SharedPins` 依赖。
   - `SharedPins19A/19B/18/17.lean` 改为直接 import `Task0ad539d...FiniteBridge`，彻底与 `BridgeAndCheck.lean` 并行编译。
   - `BridgeAndCheck.endpoints11..41` 中的 `node_eq_fast` 从 `FastEnd.value` 改回已验证为 `O(log j)` 秒级的 `PrimePowerAP.TileEdges.quick`（`rw [h, ← posNode_eq, endAt]`），规避 `FastEnd.value` 展开 `GridTree` 的内存风险。
2. **拆分 `Q11BaseFac.lean` → `Q11Base.lean` + `Q11Fac.lean`（同步更新 `Checks19.lean`）**：
   - 避免单文件累积 34 个 `conv => rhs; whnf` 导致 64.7 GB RSS，先拆为 `Q11Base.lean`（10 个 `c1Word`）与 `Q11Fac.lean`（24 个 `box`），便于云端分别串行测出无污染峰值，再决定是否按 `D1/D5` 进一步切分或优化 `whnf`。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`c1c0979`）

1. **拆分 `Q11Fac.lean` 为 5 个均衡的 12 box-lane 模块（目标单文件 ≤ 13 GiB < 16 GiB CI 上限）**：
   - `Q11Fac` 在 `listFin` 后已逻辑编译通过（`EXIT 0`，148–155 s），但单文件集中 4 个命名空间共 60 个 box-lane 导致峰值达 53.8–63.7 GiB。
   - 按 12 box-lane/文件（原单文件的 20%）均分拆成 5 个模块并删除旧 `Q11Fac.lean`，同步更新 `Checks19.lean` import：
     - `Q11FacD1.lean`：`Q11FacA0B0D1`（`box2..7`）+ `Q11FacA0B1D1`（`box2..7`），12 box-lanes；
     - `Q11FacB0D5a.lean` / `Q11FacB0D5b.lean`：`Q11FacA0B0D5` 拆为 `box2..4` 与 `box5..7`，各 12 box-lanes；
     - `Q11FacB1D5a.lean` / `Q11FacB1D5b.lean`：`Q11FacA0B1D5` 拆为 `box2..4` 与 `box5..7`，各 12 box-lanes。
   - 当前文件总数 **31 / 64**（总大小 ~1.1 MiB / 8 MiB），留足后续 13 个素数与最终装配空间。
2. **精简 `BridgeAndCheck.endpoints` 并将云端定位升级为 `profiler` 秒级精准诊断**：
   - 将 `endpoints11..41` 中的 36 次 `TileEdges.quick` 归约去重为 3 条 `node0_le_{9,25,49}` + 7 条带 `let x := ...` 复用的 `top_ok_{11,17,19,23,29,31,37}`（`q=11/13` 与 `q=31/41` 共享同一端点证明），将 kernel 求值次数降到 10 次。
   - 核查发现 21:10 日志 `bridge_decouple_2110.log` 实际记录的是 `Q11Fac` 而非 `BridgeAndCheck`，且 21:10 报告的 `86 s: 30.2 GB / 212 s: 23.1 GB` 与 21:00 完全一致。建议云端用 `ROADMAP_TO_SUBMIT.md` 新增的 `set_option profiler true` 命令对 `BridgeAndCheck.lean` 先测前 155 行再测全文，若仍有慢声明可秒级定位到精确行号。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`72cdbf8`）

1. **根治 `BridgeAndCheck.endpoints` 与 `SharedPins.sep_base*` 的 25.8 GB / 180 s 卡死（`TileEdges.quick` → `Edges.atIndex`）**：
   - `72cdbf8` 实测 `BridgeAndCheck.lean` 前 155 行在 180 s 超时，证明 `node0_le_9`（仅调用 `TileEdges.quick (Mesh.seed 9) (Mesh.nodeBin 9 0)`）即为 25.8 GB 卡死元凶；而此前 `MeshExt.lean` 已在云端 Lean 4.36 秒级通过 `Edges.atIndex`（`j = 57,946,451`，为 `nodeBin 9` 的 4 倍）。
   - 将 `BridgeAndCheck.lean` 的 `node_eq_fast`/`node0_le_*`/`top_ok_*` 全部切换为 `PrimePowerAP.Edges.atIndex`（`node_eq_atIndex`），并同步移除 `SharedPins.lean` `sep_base9/25/27/49` 中的 `rw [← quick_eq]`，彻底消除 `TileEdges.quick` kernel 退化。
2. **结构性压降 `Q11FacD5` 峰值内存（46.5 GB / 21.2 GB → 目标全模块 < 16 GiB）**：
   - **`AlgebraFactor.lean` 新增 `packedLayer1`/`fromPackedLayer1`**：将 `initialWord30`（4 × 10 个 41 MB `Q11Base.c1` 加法）独立缓存为 `Layer30 chart 1`，使 `box2`/`box3` 不再重复计算 `initialWord30`、也不再加载 `Q11Base`。
   - **`AlgebraFactor.lean` `packedOutputs2`/`fromPacked2` 输入预截断**：在进入 `FactorMachine.run` 乘法前，用 `IntegerMachine.collect` 对输入逐项强制 `Nat.mod _ (period30 q (a + b))` 截断（`box2..box7` 输入位宽立减 17%–80%，大幅降低 GMP FFT 峰值内存与时间）。
   - **精细拆分 `Q11FacD5`**：保留已达标的 `Q11FacD1`（14.0 GB ✅），新增 `Q11FacD5Init`（仅做 `layer1` 加法，零乘法）以及 `Q11FacB{0,1}D5_{2,3,4,5,67}`（单文件单重 box，同步更新 `Checks19.lean`），当前总文件数 **38 / 64**（约 1.2 MiB / 8 MiB）。
3. **修正 `ROADMAP_TO_SUBMIT.md` 中 `profiler` 命令**：用 `awk 'NR==11{print "set_option profiler true"}1'` 将 `set_option` 插在 `import` 之后，避免 Lean 4 报语法位置错误。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`1fa4ee1`）

1. **彻底根除 `BridgeAndCheck.lean` 与 `SharedPins.lean` 的 30 GB `decide +kernel`（零 `decide +kernel`）**：
   - `BridgeAndCheck.lean`：删除全部 10 条 `atIndex` 的 `decide +kernel`（`node0_le_*` / `top_ok_*`）与 `endpoints`；改用纯解析证明：
     - `node_zero_le` 直接复用 `PrimePowerAP.Mesh.endpoints (refGood hm)`（零计算）；
     - `threshold_le_node_top` 通过 `pins` 将 `node q (cellCount q)` 转为 `PrimePowerAP.TileEdges.ideal`，再用 `Real.sum_le_exp_of_nonneg`（8 项 Taylor）+ `pow_le_pow_left₀`（64 次幂）+ `Real.exp_nat_mul` 纯 `norm_num` 证得 `threshold q ≤ ideal`（全部 9 模数均毫秒级、零 `atIndex` 展开）；
     - `low_of_cells2` / `of_checks_single` / `of_checks2` 接入 `pins` 参数，同步更新 `Checks19.lean` 传入 `SmallModAP.SharedPins.pinsOf (by decide)`。
   - `SharedPins.lean`：删除 `sep_base9/25/27/49` 的 4 处 `decide +kernel`，改用 `R ≤ 2^20 ∧ 20 * R ≤ startBin r`（`by decide`）+ `Real.add_one_le_exp 1` + `Real.exp_nat_mul` 毫秒级证得 `lb`。
2. **修复 `AlgebraFactor.lean` 的 `packedOutputs2` / `fromPacked2`**：
   - 将 `packedOutputs2` 中的 `if sq` 从内层 lambda 提升到顶层 `match sq with | true => ... | false => ...`；
   - `fromPacked2` 改用 `checked.trans (hcoll1.trans (hcoll2.trans hrun))` / `checked.trans (hcoll.trans hrun)` 走 kernel 定义等价拼接，避免 `rw`/`simp` 对 binder 名称和内层 `ite` 匹配失败。
3. **验证顺序**：`AlgebraFactor → AlgebraAll → SharedPins → BridgeAndCheck → Q11FacD5Init → Q11FacB0D5_2 → Checks19`（均为单文件 < 16 GiB 目标）。

---

## 本轮总结（2026-12-11，角色：`Gemini task`，基准：`1e47901`）

1. **根治 `Q11FacB0D5_2` 的 `exponent 281072376 exceeds threshold 256` 与 `maxRecDepth`**：
   - 根因：`packedOutputs2` 用了 `Nat.mod x (period30 q (a + b))`，而 `period30 11 2 = 10 * 2 ^ 281072376`，Lean 4.36 kernel 拒绝展开指数 > 256 的 `Nat.pow`，导致 `Nat.mod` 停在符号态，`FactorMachine.run` 对未归约符号项递归爆炸。
   - 修复：改用与 `initialWord30` 相同的位运算模约简原语 `TraceMachine.difference (Group30.size q) (bits30 q (a + b)) x 0`（内部走 `shiftRight`/`shiftLeft`，已在 `Q11FacD5Init` 实测 `4.05 s / 1.0 GB`），并用 `TraceIdentities.difference_eq` + `FactorMixer.normalized_congr` 3 行证得 `red_valid30`。
2. **根治 `BridgeAndCheck` 的 300 s `norm_num` 超时**：
   - 根因：`ideal_ge_11..37` 对 6 位有理数做 `^ 64` 的 `norm_num`（340 位分子/分母）及 8 项 `Finset.sum_range_succ` 分数展开，7 条引理合计超 300 s。
   - 修复：改为 `exp_taylor4`（4 次 Taylor）+ `exp_lb_chain`（8 步整数截断平方链，每步缩放 `10^7`），全部 7 条引理仅用毫秒级 `ℕ` 不等式 `by decide`（≤ 35 位整数），彻底零大幂 `norm_num`。

## 5. 2026-12-11 23:25 增量更新（`BridgeAndCheck` 4 模块解耦拆分 + `allowance_ok` 精简）

- **问题现象**：`b504db3`（`7700b7a`）已清零 `BridgeAndCheck` 内所有 `decide +kernel`、`SharedPins`、`atIndex`/`quick` 及大幂 `norm_num`，但单进程编译 1132 行全量文件仍达 `577 s / 20.7 GB RSS` 超时。
- **本轮改动**：
  1. 将 `BridgeAndCheck.lean` 按原有 4 段边界无损拆分为 4 个独立模块（零 `private` 跨模块泄漏，下游 `import ...BridgeAndCheck` 零改动）：
     - `BridgeEndpoints.lean`（224 行）：`node_eq_ref`（`11..29` 改 `simp only [node]`）、`node_zero_le`、`exp_lb_chain`、`threshold_le_node_top`、`good_mem_slabs`、`thr_eq_threshold`（仅依赖 `Task0ad.{CellCheck,HistogramTools,FiniteBridge}` + `Parameters` + `Slabs`）。
     - `BridgeNode.lean`（379 行）：`SharpPow4`、`NodeCert2`（将 9 路 `hD` 抽为 `allowance_ok`，每分支仅传入该模数的单条 `Nat.totient` 引理，9×9=81 处 `decide` 缩至 9 处）、`CellCheck2`（零 `GroupAll` 依赖）。
     - `BridgePages.lean`（416 行）：`CellPages2`（依赖 `GroupAll` + `BridgeNode`）。
     - `BridgeAndCheck.lean`（129 行）：`JointClassGate2` + 透传 `import ...BridgePages`。
  2. 云端按顺序单进程逐模块验证（`BridgeEndpoints` → `BridgeNode` → `BridgePages` → `BridgeAndCheck`），既可将峰值内存压入 `< 16 GiB`，若任一子模块仍慢也能瞬间定位到精确子模块并用 `-Dprofiler=true` 锁定单条声明。

---

## 本轮总结（2026-12-12，角色：`Gemini task`，基准：`1122601`）

1. **全仓 41 个 Lean 文件与脚本/数据复核通过**：
   - 文件数 **41 / 64**，总大小 **1.13 MiB / 8.00 MiB**；零 `sorry / admit / axiom / native_decide / unsafe`。
   - DeepSeek `157bc74` 的 Bridge 4 模块修复（`node_zero_eq` / `node_top_eq` + `CellBound2` / `checked2` / `of_checks2`）经逐行审计逻辑完全自洽，已秒级闭合（`2.9–4.9 s / 8.1–8.4 GB`）。
2. **根因定位并修复 `Checks19` `gate0..gate9 = false`（off-by-1）**：
   - 根因：`scripts/compute_knots_a905.py` 第 362–369 行将 Lean 中半开区间 `Finset.range n` 的长度 `idx_lo` / `idx_hi` 直接传入 0-indexed 闭前缀和 `np.cumsum`，遗漏 `- 1`，导致 143 个 knot chunk 全部多计入 1 个尾部 bin。同时同步修复 `scripts/fast_hist1.c` 中 `q = 11, 13, 17` 的 `REF_R`/`BASE_BIN`/`CAP_BIN` 过期值（`524288 / 1971952 / 10864959`）。
   - 已在本地用修复后的 `fast_hist1.c` 与 `compute_knots_a905.py` 逻辑重算 `q = 11` 全部 4,565 页（143 个 chunk），`cubicTest2` **100% 通过**，并同步更新 `data/knots_a905.json["11"]` 与 `Checks19.lean`（`c0..c142`）。（注：后续 `q = 13..47` 需使用修复后的 `fast_hist1.c` 和 `compute_knots_a905.py` 重新生成 `knots_a905.json`。）
3. **根治 `Q11FacB0D5_2` 的 19.1 GiB 内存超标（逐样本 Toom-Cook，零新增文件、零提高 `maxRecDepth`）**：
   - 根因：`Q11FacB0D5_2` 在单次 `conv => rhs; whnf` 中同时执行 Toom-Cook 的全部 7 次 281M-bit 平方乘法（`FactorMachine.run`），导致单次 `whnf` 缓存 + GMP 临时缓冲叠加至 `19.1 GiB`（超过 16 GiB CI 红线，而 `Q11FacD5Init` 基线仅 `1.0 GiB`）。
   - 修复：在 `AlgebraFactor.lean` 新增 `polyEvalNat`、`sampleProd30`、`combineSamples30` 与完整形式化定理 `fromSampleProds30`（复用 `IntegerMixer.Mixer.basis` 与 `TraceMachine.difference (M.den * h) w`，零 `Nat.mod _ (2^w)`）；将 `Q11FacB0D5_2`、`Q11FacB1D5_2`、`Q11FacB0D5_3`、`Q11FacB1D5_3` 改写为 7 个独立顶层 `private noncomputable def p0..p6` + `box` 合并，每次 `whnf` 仅做 1 次乘法后即释放缓存，峰值预计从 `19.1 GiB` 降至 **~4–6 GiB**（文件总数仍为 **41 / 64**）。

- **02:35 增量修复（基于 `c8f1da5`）**：修正 `AlgebraFactor.lean` `fromSampleProds30` 第 439/460 行——`TraceIdentities.difference_eq` 展开后即为 `M.den * h * 2 ^ w`（而非折叠的 `FactorMixer.modulus`），删去冗余 `hmod_eq` 改用 `Nat.mul_assoc M.den h`；同时在 `hsample` 中加显式 `change` 锁定 `fu/fv` 并以 `simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]` 替代 `push_cast`，消除所有局部 `let` 匹配隐患。

---

## 2026-12-12 更新（Gemini task）：上游提交限制固化、静态守卫排雷与无 `Elab.async` 内存优化

- **详细文档**：[`SUBMISSION_LIMITS.md`](../SUBMISSION_LIMITS.md)、[`next-steps/Gemini task/SUBMISSION_AUDIT_AND_MEM_OPT.md`](Gemini%20task/SUBMISSION_AUDIT_AND_MEM_OPT.md)
- **关键核查结论**：
  1. 确认 `set_option Elab.async false` 违反上游静态守卫（同时触发 `Elab` 与非白名单 `set_option`），白名单仅允许带 `in` 的 `maxRecDepth` / `maxHeartbeats` / `synthInstance.maxSize` / `synthInstance.maxHeartbeats`。
  2. 确认本题因经由 `Task0ad539d.Analytic` 导入了 `Main`（GRH 模块），在 Jenkins CI 实际触发 `grh_reached = True`，享有 **`48g` 内存 / 16 核 / 75 分钟内核核验**配额（整包编译总限时仍为 60 分钟）。
- **已修复的 3 类静态守卫雷区**：
  - 将 10 个含下划线的 `Q11FacB{0,1}D5_{2,3,4,5,67}.lean` 重命名为合规路径 `Q11FacB{0,1}D5P{2,3,4,5,67}.lean` 并更新全仓 `import`；
  - 修正 `RegistersExt.lean:15` 注释中的禁用词 `native` → `existing`；
  - 删除 `SharedScalars.lean:8` 不带 `in` 的重复文件级 `set_option maxRecDepth 131072`。
- **无 `Elab.async` 内存优化**：
  - 将 `Q11FacB0D5P2/P3`、`Q11FacB1D5P2/P3` 中 7 个并列 `p0..p6` 收进单个 `private noncomputable def samples{k} := by have p0 := ...` 策略块内强制单线程串行，零新增文件、不触碰禁用选项，消除 6 核并发大整数乘法叠加。
- **待处理事项**：
  - 外部 `Conjectures.*` 传递闭包当前为 138（去掉 `AllNonPrime.lean` 两个根模块导入后仍为 45），超 `outside-guard.mjs` 的 `MAX_OUTSIDE = 32`，待实测 `outside-guard.mjs bundle-closure` 并决定收口方案；
  - 待 `Q11ProbeC/D/E` 出结果后，按需在 `BridgeAndCheck.lean` 落地分段 `consume30` 压缩 `Checks19` 单 `gate` 增量。


---

## 本轮总结（2026-12-12，角色：`Gemini task`，基准：`916e23f`）

- **同步并吸收内存裁决报告**（`REPORT_2026-12-12_MEM_VERDICT.md`）：确认本题享有 Jenkins GRH `48 GiB` / 16 核 / 整包 60 分钟配额，`q = 11` 全链路已 `EXIT 0`（峰值 `23.2 GB`，`Checks19` `91.7 s`，标准 3 公理），不再以 `16 GiB` 为硬阻塞。
- **完成剩余 13 个素数与合规收口的顶层架构设计**：详见 [`next-steps/Gemini task/TOP_LEVEL_DESIGN_REMAINING.md`](Gemini%20task/TOP_LEVEL_DESIGN_REMAINING.md)，涵盖：
  1. **64 文件硬上限预算**：现有 42 文件瘦身至 16 文件（合并 `Q11Fac*`、`SharedPins*`、`Bridge*`、`Algebra*`、`Mesh*`、`Composites`），全量 14 素数 + 11 合数总计 **`51–53 / 64` 文件、~`4.6 MiB / 8 MiB`**（预留 10+ 应急槽）；
  2. **P0 门禁**：实测上游 `outside-guard.mjs` 对 `MAX_OUTSIDE = 32` 的真实判定，并核验 `knots_a905.json` 其余 13 素数无 off-by-1；
  3. **三线推进蓝图**：A 线剩余 8 素数模板化量产（`13, 17` → `19..41`）→ B 线 `43, 47` 扩轮 `WheelExt4347` → C 线 `3, 5, 7` `ChunkedCore`（先攻 `2^20` 的 `5, 7`，再攻 `2^21` 的 `3`）→ 入口总装与全量提交前压测。


---

## 本轮总结（2026-12-12 16:50，角色：`Gemini task`，基准：`b82ec45`）

- **定位 `q = 23` 内存暴涨根因**（`BigL2` 61.8 GB / `BigL3` 105.2 GB）：
  1. `combineSamples30` 在单次 `whnf` 内同时求值全部 $\varphi(11) = 10$ 个坐标（19 样本 × 2 符号 × 10 坐标 = 380 次大整数乘加全部滞留在同一个 `whnf` cache 中，直接撑爆 61.8 GB）；
  2. `Q23FacB0BigL3.lean` 中 `box4..box7` 仍走 `packedOutputs2`（19 样本 + 10 坐标一次 `whnf`），且 `box4` 不依赖 `layer3` 而在 `Elab.async` 下与 `box3` 并发叠加，直接冲上 105.2 GB。
- **落地零数学改动、零额外拆分文件、零旧缓存失效的根治方案**：
  1. 新增 45 行 `FactorCoord.lean`（仅导入 `AlgebraAll`，不失效任何既有 `.olean`），提供单坐标求值 `combineCoord30`、4 行复用的 `fromCoordProds30` 以及 `O(1)` 串行门控 `seqGate`（基于 `Nat.beq prev 0`，合法合规且无需 `Elab.async false`）；
  2. 升级 `scripts/gen_aline_prime.py`：对 $\varphi(d) \ge 8$ 的大因子（覆盖 `q = 23, 29, 37, 41` 等）自动将 `layer2..layer7` 全部改为「逐样本 + 逐坐标 + `seqGate` 严格单路串行」；
  3. 仅重新生成 `Q23FacB{0,1}BigL{2,3}.lean`（`Q23Blocks` / `Small` / `Checks23` 保持原样零重编），预期 `BigL2`/`BigL3` 峰值均从 `61.8 / 105.2 GB` 压回 **`~15–22 GB`**。

---

## 2026-12-12 16:10 停止归档（本题已由他人完成）

工作到此停止。完整归档见 [`STATUS_FINAL_2026-12-12.md`](../STATUS_FINAL_2026-12-12.md)。

已验证闭环：`q = 11, 13, 17, 19`（均仅标准三公理）。
`q = 23` 卡在 `FacB*BigL3` 的坐标串行化验证（`BigL2` 已从 61.8 GB 降到 32.0 GB）。
