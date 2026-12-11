# AlgebraFactor / AlgebraTrace 故障根因修复与 A 线下一步推进指南

> **角色**：`Gemini task`  
> **基准提交**：`0889de2`（`deepseek-opencode` 已编译通过 `CycloAlg.lean` + `AlgebraCyclo.lean`）

## 1. 本轮已直接修复的问题（免重写 `FactorCyclo30`）

经逐行对照 `Task0ad539d/Packing.lean`、`Task0ad539d/FactorAlgebra.lean` 与 `Task1e6f865/AlgebraC2Cm.lean`，`AlgebraFactor.lean` 剩余 8 处错误全部是精确的 API/证明细节失配，**无需推倒重写**；同时提前拦截了 `AlgebraFactor.lean` 的 2 处隐蔽坑与 `AlgebraTrace.lean` 的 2 处必挂点：

### `AlgebraFactor.lean`（全部已修）
1. **`packFinAux_eq`**：`packed` 位于 `PrimePowerAP.Packing`（已在文件头 `open`），不是 `PrimePowerAP.WordOps.packed`；已改为 `packed, word`（与 `AlgebraC2Cm.lean` 652–655 行一致）。
2. **`initialWord30` + `initialWord30_eq`（重大隐蔽坑已排雷）**：
   - 原 `TraceMachine.difference_eq` 实际在 **`PrimePowerAP.TraceIdentities.difference_eq`**；
   - **更关键**：原 `initialWord30` 用了 `Finset.sum`，它在 `Q*Fac.lean` 的 `conv => rhs; whnf` 阶段会卡死在 `Quot.lift` 上无法归约成 `Nat` 常量！已改为 `IntegerMixer.sumWords` + `TraceMachine.difference`（纯结构递归 + 纯 `Nat` 位运算，`whnf` 零阻塞），并用 `TraceIdentities.difference_eq` + `IntegerMixer.sumWords_eq` 10 行证完 `initialWord30_eq`。
3. **补回缺失的 `init_valid30`**：`fix_factor.py` 替换 `packFin` 时把 `init_valid30` 误删，导致 `fromPackedFrom1` / `fromPacked1With` 报错；已补回并改用 `if_pos hj`。
4. **修复 `eval30_add` 方向与乘序**：原 `eval30_add` 左右方向与 `← eval30_add` 相反，且缺少 `ring` 调整乘序；已统一为 `IntegerMixer.coordinate ... = evaluation30 A (a + b) r` 并补 `ring`。
5. **修复 `collect_read` beta-redex 匹配失败**：`fromPackedFrom1` / `fromPacked1With` 改用 `have hcoll := collect_read ...; dsimp only at hcoll; rw [..., hcoll, ...]` 消除 `rw` 无法展开 λ 的问题。
6. **补齐 `Decidable (ValidParity s p)` 实例**：`ValidParity` 是 `def` 而非 `abbrev`，导致 `combinedData30` 结尾 `if h : ValidParity ...` 报 `failed to synthesize instance`；已添加 `instance instDecidableValidParity`。

### `AlgebraTrace.lean`（提前排雷，全部已修）
1. 第 438 行补全 `open PrimePowerAP.TraceMachine`（`dot`/`difference`/`divisor`/`index`/`weight`/`scaled` 全在 `TraceMachine`，此前漏开必然报错）。
2. 第 553 行 `expand30` 增加 `change ((weight t * x (divisor t) (index t) + dot x ts : ℕ) : ℤ) = _`，规避 `TraceMachine.dot` 使用 `Nat.add` 导致 `rw [Nat.cast_add]` 匹配失败。

---

## 2. 立即执行的验证与推进顺序（A 线 → B 线 → C 线）

### Step 1：验证 `AlgebraFactor` + `AlgebraTrace` + `AlgebraAll`（预计 < 2 min）
```bash
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraFactor
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraTrace
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
```
- **若 `AlgebraTrace.tables30` 内存或耗时偏高**（因包含 `s3 = 36, 40`）：不要删表，把 `tables30` 拆成按 `shape` 分组的 2–3 条 `private theorem`（如 `tables30_small` / `tables30_36` / `tables30_40`）再在 `tables30` 里 `rcases hs` 分发，即可把单条 `decide +kernel` 内存压回 < 8 GB。
- **文件数优化提醒**：当前 `Algebra` 拆成 5 个文件，比原估算多 4 个文件；可在下游稳定后让下游直接 `import AlgebraTrace` 并删掉薄壳 `AlgebraAll.lean`（省 1 个文件）。

### Step 2：A 线中段 — `SharedScalars.lean` + 9 素数 `Blocks`（共 10 文件）
按采样率分三组推进，**先跑通一个最小样例 `q = 11` 全链路**，再批量生成其余 8 个：
1. **`SharedScalars.lean`**（单文件合并 3 个速率的公共标量，避免拆成 4–5 个 `SharedScalars*` 浪费文件配额）：
   - `rate = 2^19`（`11, 13, 17`，复用 `refMod 9` 的 `CommonBands` / `PrimePowerAP.Q9*` 标量或按 `Parameters` 定义）；
   - `rate = 2^18`（`19, 23, 29`，适配 `references/Task4965_backup/SharedScalars*`）；
   - `rate = 2^17`（`31, 37, 41`，适配 `Task1e6f865`）。
2. **`Q11Blocks.lean`（先攻这个，最关键！）**：
   - `11, 13, 17` 的 `rate = 2^19, r = 1`；**严禁**走 `Q9Hist`（`11 ∤ 9`）；
   - 以 `Task1e6f865/Q15Blocks.lean` 或 `references/Task4965_backup/Q12Blocks.lean` 为模板，直接消费 `CommonBands` 的 1-block 窗口；
   - `Q11Blocks` 一旦编译通过，立刻批量生成 `Q13Blocks`、`Q17Blocks`。
3. **`Q19/23/29Blocks.lean`**（`r = 2`，直接从 `references/Task4965_backup/Q19/23/29Blocks.lean` 换模块名与 `Parameters` 引用，工作量最小）。
4. **`Q31/37/41Blocks.lean`**（`r = 4`，参照 `Task1e6f865/Q35/39/51Blocks.lean` 适配）。

### Step 3：A 线后段 — 合并 `Base+Fac` + 按速率合并 `Checks`（共 12 文件）
为守住 **≤ 64 文件** 红线（当前已有 14 个 Lean 文件，加本步后累计 ~36 个，仍给 B/C 线留足 ~28 个文件余量）：
1. 每个素数合并为一个 **`Q{q}BaseFac.lean`**（9 个文件，代替 18 个 `Base` + `Fac`）；先跑 `Q11BaseFac.lean` 验证 `box2..box7` 的 `conv => rhs; whnf` 耗时与内存（验证 `initialWord30` 改用 `sumWords` 后 `whnf` 顺畅归约）。
2. **`BridgeAndCheck.lean`**（1 个文件，从 `references/Task4965_backup/BridgeAndCheck.lean` 迁移，删去偶模数与 `FourPoleEven` 分支，只保留奇数素数桥接）。
3. 按速率合并 3 个 Checks 文件：**`Checks19.lean`**（`11,13,17`）、**`Checks18.lean`**（`19,23,29`）、**`Checks17.lean`**（`31,37,41`）；若单个 Checks 编译超 15 min，再拆成 2 个。

### Step 4：B 线（`43, 47`，约 5–6 文件）与 C 线（`3, 5, 7`，约 10–12 文件）
- **B 线**：新增 `WheelAnalytic43_47.lean`（将 `sharp_bounds` 的轮子参数化为 `W * q`，直接复用 `refMod 49` 非零类直方图，零新数据）+ `Algebra43_47`（注意 `d=23` 的 `φ(23)=22` 需 8-bit 槽位，不可混用 A 线的 4-bit `TraceTables30`）+ `Q43/47BaseFac` + `Checks43_47`。
- **C 线**：独立 `ChunkedCore.lean`（按 `L = 2^22` for `q=3`、`L = 2^23` for `q=5,7` 分块，直接对接 `MeshExt` / `RegistersExt`，绝不并入 `SmallModAP.Good`）+ `Q3/5/7` Blocks/BaseFac/Checks。
- **总装**：替换入口 `Taska9051c7eb801df007d777fa8.lean`（总文件数严格控制在 **52–58 ≤ 64**）。
