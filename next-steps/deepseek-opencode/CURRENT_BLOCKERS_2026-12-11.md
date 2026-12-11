# 当前阻塞与云端日志（2026-12-11 19:00）

> 角色：`deepseek-opencode`
> 仓库提交：`5e82dc2`（已应用 `q11-close.patch` + `fix-sc-at-roadmap.patch`）
> 云端：`/data/goldbach-work/lean`，Lean 4.36.0

## 0. 已通过（本轮）

| 模块 | 云端结果 |
|---|---|
| `SharedScalars` | ✅ `Built ... (44s)`，`Build completed successfully` |
| `AnalyticWheel` | ✅ `Built ... (32s)`，`Build completed successfully` |
| `CompositeBand` | ✅ `Build completed successfully (18309 jobs)` |
| `Q11Blocks` | ✅ `Build completed successfully (18311 jobs)` |
| `AlgebraFactor` | ✅ 之前已通过 |
| `SharedScalars` 的 105 GB `whnf` 问题 | ✅ 已被 `fromPrimePower1` 方案解决 |

## 1. `AlgebraTrace.lean`：4 处（patch2 新引理）

### 1.1 `line 495`：`tag_decomp` 的 `split_ifs <;> omega`

```lean
  rw [h5]
  split_ifs <;> omega
```
日志：
```
error: AlgebraTrace.lean:495:16: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  0 ≤ d - 4*e ≤ 2
  c ≥ 0
  0 ≤ c - 2*e ≤ 1
  -1 ≤ 2*c - d ≤ 0
  0 ≤ b ≤ 1
  0 ≤ a ≤ 1
```
（`omega` 把 `Nat.mod` 当原子；建议用 `Nat.mod_two_eq_zero_or_one` 分支后再 `omega`。）

### 1.2 `line 508`：`indicator30` 的 cast 位置

```
error: AlgebraTrace.lean:508:43: Type mismatch
  fun p2 => (if tagOf p1 p2 d = divisor t ∧ j = index t then weight t else 0) * x (tagOf p1 p2 d) j
has type
  Bool → ℕ
but is expected to have type
  ℤ
```
（`: ℤ` 落在了 `paritySum s2` 外层；需要把 cast 放进 `fun p2` 内层。）

### 1.3/1.4 `line 532` / `line 534`：`indicator30` 的 `pos` 分支 unsolved

```
error: AlgebraTrace.lean:532:4: unsolved goals
case pos
s1 s2 s3 t : ℕ
hd : divisor t / 4 ∈ s3.divisors
hj : index t < (divisor t / 4).totient
hp1 : ValidParity s1 (decide ((divisor t / 2).mod 2 = 1))
hp2 : ValidParity s2 (decide ((divisor t).mod 2 = 1))
...
```
（由 1.2 的 cast 形状连锁；修好 1.2 后若仍在，需要贴 `trace_state` 目标。）

## 2. `BridgeAndCheck.lean`：2 类

### 2.1 `line 360` / `line 373`：`SmallModAP.AnalyticHigh.GRHHyp` 不存在

```
error: BridgeAndCheck.lean:360:33: Unknown identifier `SmallModAP.AnalyticHigh.GRHHyp`
error: BridgeAndCheck.lean:373:27: Unknown identifier `SmallModAP.AnalyticHigh.GRHHyp`
```
原因：`GRHHyp` 定义在 `Conjectures.Goldbach.GmUnsmoothPsiApAux`
（`AnalyticHigh.lean` 顶部 `open Conjectures.Goldbach.GmUnsmoothPsiApAux`），
并不在 `SmallModAP.AnalyticHigh` 命名空间里。

**修法**：`BridgeAndCheck.lean` 顶部加
```lean
open Conjectures.Goldbach.GmUnsmoothPsiApAux
```
并把 `SmallModAP.AnalyticHigh.GRHHyp` 改成 `GRHHyp`（或全限定
`Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp`）。

### 2.2 `line 1342–1350`：`pinsOf` 的 `dsimp` 递归超限

```
error: BridgeAndCheck.lean:1342:101: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
error: BridgeAndCheck.lean:1343:101: maximum recursion depth has been reached
...
```
对应：
```lean
theorem pinsOf {q : ℕ} (hm : SmallModAP.Good q) :
    Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1) := by
  rcases hm with rfl | ... | rfl
  · exact fun v lo hi => pins19 v lo (by dsimp only [SmallModAP.refMod, SmallModAP.cellCount] at hi; omega)
  ...
```
原因：`dsimp only [SmallModAP.refMod, SmallModAP.cellCount]` 在 9 分支里展开
`refMod`/`cellCount` 的 14 路 match，触发递归深度。

**修法（任选）**：
1. 在 `pinsOf` 前加 `set_option maxRecDepth 131072 in`；
2. 或把 `dsimp ... at hi; omega` 换成分支内先证
   `have hc : SmallModAP.cellCount q = <字面量> := by rcases hm ... <;> rfl`
   再 `rw [hc] at hi; omega`；
3. 或把 `pinsOf` 拆成 9 条 `pinsOf_q` 引理（每个 q 一条）再 `rcases` 分发。

## 3. 被阻塞的后续模块

- `AlgebraAll`：只 import `AlgebraCyclo/Factor/Trace`，等 `AlgebraTrace` 通过即可。
- `Q11BaseFac`：等 `AlgebraAll`。
- `Checks19`：等 `Q11BaseFac` + `BridgeAndCheck` + `SharedScalars`（后两者已就绪）。

## 4. 复现命令

```bash
export PATH=/data/elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
cd /data/goldbach-work/lean
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraTrace
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck
```

---

# 19:10 更新（`fix-at-bc.patch` 应用后）

> 提交：`e33e82a`，云端重编 `AlgebraTrace` / `BridgeAndCheck`

## 已解决

- `SharedScalars`：✅ `Built ... (44s)`
- `AnalyticWheel`：✅ `Built ... (32s)`
- `BridgeAndCheck` 的 `GRHHyp` 命名空间与 `pinsOf` 递归：✅ 已消失

## 仍然失败

### A. `AlgebraTrace.lean`：2 处

1. **`line 490`：`Unknown identifier h2`**
```lean
  unfold tagOf
  split_ifs with h1 h2 <;> simp only [decide_eq_true_eq] at h1 h2 <;> omega
```
日志：
```
error: AlgebraTrace.lean:490:63: Unknown identifier `h2`
```
（`split_ifs` 某些分支只引入 `h1`，没有 `h2`；建议去掉命名，
用 `split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega`。）

2. **`line 520`：`simp made no progress`**
```lean
      simp_rw [hterm]
```
日志：
```
error: AlgebraTrace.lean:520:15: `simp` made no progress
```
（`hterm` 是 `∀ p1 p2 : Bool, ...`；当前目标里该模式已经（部分）被简化，
建议改成 `rw [Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ => hterm p1 p2))]`，
或先 `unfold paritySum` 再 `simp only [hterm]`。）

### B. `BridgeAndCheck.lean`：1 处（kernel 递归）

`line 13:8` 的 `node_eq_ref`：
```lean
theorem node_eq_ref {q i : ℕ} (hm : Good q) :
    node q i = PrimePowerAP.Mesh.node (refMod q) i := by
  rcases hm with rfl | ... | rfl <;> rfl
```
日志：
```
error: BridgeAndCheck.lean:13:8: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
```
**修法**：在 `BridgeAndCheck.lean` 顶部（`namespace SmallModAP` 之前）加
```lean
set_option maxRecDepth 131072
```
（这是 kernel 检查，`maxHeartbeats` 不够；`maxRecDepth` 同时影响 elaborator 与 kernel。）

## 当前被阻塞

- `AlgebraAll` ← `AlgebraTrace`
- `Q11BaseFac` ← `AlgebraAll`
- `Checks19` ← `Q11BaseFac` + `BridgeAndCheck`

## 复现

```bash
export PATH=/data/elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
cd /data/goldbach-work/lean
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraTrace
lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck
```

---

# 19:25 更新（本地尝试修复后）

## `AlgebraTrace`：490/520 已过，新暴露 523–526

```lean
      simp only [hterm]
      unfold paritySum
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · rw [h1, h2]; by_cases hs1 : s1 = 2 <;> by_cases hs2 : s2 = 2 <;> simp [hs1, hs2]
      · rw [h1, h2]; by_cases hs1 : s1 = 2 <;> cases p2t <;> simp [hs1]
      · rw [h1, h2]; by_cases hs2 : s2 = 2 <;> cases p1t <;> simp [hs2]
      · rw [h1, h2]; cases p1t <;> cases p2t <;> simp
```
日志：
```
error: AlgebraTrace.lean:523:12: Tactic `rewrite` failed: Did not find an occurrence of the pattern
error: AlgebraTrace.lean:524:12: Tactic `rewrite` failed: Did not find an occurrence of the pattern
error: AlgebraTrace.lean:525:16: Tactic `rewrite` failed: Did not find an occurrence of the pattern
error: AlgebraTrace.lean:526:6: unsolved goals
```
原因：`unfold paritySum` 后 `p1/p2` 已被 `false/true` 替换，
`h1/h2`（关于 `p1t/p2t`/`s1=2`）不再是可重写模式。
建议：不要 `unfold paritySum`；直接
```lean
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
        simp [hterm, h1, h2]
```
或先把 `hterm` 用 `rw [Finset.sum_congr ...]` 落到 summand 再 `by_cases hs1/hs2`。

## `BridgeAndCheck`：kernel 递归仍在

全局 `set_option maxRecDepth 131072` 仍不够；`line 14:8` 的 `node_eq_ref`
（`rcases hm with ... <;> rfl`）报：
```
error: BridgeAndCheck.lean:14:8: (kernel) deep recursion detected
```
已本地加 `set_option maxRecDepth 1000000 in` 到 `theorem node_eq_ref` 前，正在重编；
若仍失败，建议把 `node_eq_ref` 改成显式 9 条 `have`（每个 q 一条 `rfl`）或
`decide` 化，避免 kernel 在 14 路 `refMod` match 上深递归。

---

# 19:35 红线修正：**不要用 `maxRecDepth` 规避**

已把本轮本地临时加的
`set_option maxRecDepth 131072`（Bridge 全局）与
`set_option maxRecDepth 1000000 in`（`node_eq_ref` 前）**全部撤回**。
（文件里剩下的 `maxRecDepth 32768` 是 Gemini 补丁里生成数据自带的，不是本轮加的。）

## `BridgeAndCheck.node_eq_ref` 的结构性修法建议

不要靠 `maxRecDepth`；`rcases hm with ... <;> rfl` 让 kernel 在一次声明里
展开 14 路 `refMod` match，触发 `(kernel) deep recursion`。建议二选一：

1. **拆成 9 条独立引理**（每条只让 kernel 展开一个 `refMod` 分支）：
```lean
theorem node_eq_ref11 {i : ℕ} : node 11 i = PrimePowerAP.Mesh.node 9 i := rfl
theorem node_eq_ref13 {i : ℕ} : node 13 i = PrimePowerAP.Mesh.node 9 i := rfl
...
theorem node_eq_ref {q i : ℕ} (hm : Good q) :
    node q i = PrimePowerAP.Mesh.node (refMod q) i := by
  rcases hm with rfl | rfl | ... | rfl
  · exact node_eq_ref11
  ...
```
2. **取消全局 `node_eq_ref`**，在 `endpoints` 等使用处直接
`rcases hm with rfl | ... <;> decide +kernel`
（每个分支单独一条 `decide +kernel`，kernel 不会跨 9 个分支累积递归）。

## 当前日志

- `next-steps/deepseek-opencode/logs/algebra_trace_1925.log`
- `next-steps/deepseek-opencode/logs/bridge_and_check_1925.log`

---

# 19:50 更新（`fix-at-bc2.patch` 应用后）

## 已解决

- `BridgeAndCheck.node_eq_ref` 的 kernel 递归：patch 已改成结构拆分，正在重编验证。
- `AlgebraTrace` 的 490/520/523–526：已过。

## `AlgebraTrace` 新暴露 3 类

### 1. `line 576 / 584`：`rw [← h00, …]` 找不到 `entry30 …`

```
error: AlgebraTrace.lean:576:34: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  entry30 s2 s3 false false d c j
in the target expression
  ↑(coeff30 (positive30 2 2 s3 c) (tagOf false false d) j) * ↑(x (tagOf false false d) j) + ...
```
即 `h00` 是 `entry30 ...` 的等式，但目标已经变成 `coeff30 ...` 的形式
（`unfold paritySum` + `by_cases` 后 `entry30` 被 `coeff30` 替换）。
建议：把 `h00/h01/h10/h11` 的陈述改成 `coeff30` 版本，或在 `simp only [h1,h2,...]`
之前用 `h00` 重写。

### 2. `line 663 / 670`：`entry30 (s2 q)` 与 `entry30 2` 不一致

```
error: AlgebraTrace.lean:663:6: Type mismatch
  Int.ModEq.add ... has type
  ∑ ... entry30 (s2 q) (s3 q) false false d c j ...
but is expected ...
```
670：
```
error: AlgebraTrace.lean:670:60: Application type mismatch: The argument
  htr false true ...
has type
  ∑ ... entry30 (s2 q) (s3 q) false true d c j ...
but is expected to have type
  ∑ ... entry30 2 (s3 q) false true d c x_1 ...
```
原因：`by_cases h2 : s2 q = 2` 后 `simp only [h2]` 把目标里的 `s2 q` 化成了 `2`，
但 `htr` 的陈述仍是 `entry30 (s2 q)`。建议：
- 在 `simp only [h1,h2,...]` 里**不要**把 `h2` 用于 `entry30` 的参数（只用于
  `paritySum` 的 if），或
- 把 `htr` 也参数化为 `entry30 (if s2 q = 2 then 2 else s2 q)`，或
- 在分支内先 `simp only [h2] at htr` 再 `exact`。

## `BridgeAndCheck`

构造中（`node_eq_ref` 结构拆分后已没有 kernel 递归报错，等待最终结果）。

## 日志

- `next-steps/deepseek-opencode/logs/algebra_trace_1950.log`（待生成）

---

# 19:55 更新：`BridgeAndCheck` 的 `node_eq_ref` **仍有 kernel 递归**

`fix-at-bc2.patch` 的 `node_eq_ref` 只是把 `rfl` 包进 `h1`，kernel 仍在**整个定理**
（9 个分支）上展开 `refMod` match：

```lean
theorem node_eq_ref {q i : ℕ} (hm : Good q) :
    node q i = PrimePowerAP.Mesh.node (refMod q) i := by
  have h1 (r : ℕ) (hr : refMod q = r) (hn : node q i = PrimePowerAP.Mesh.node r i) :
      node q i = PrimePowerAP.Mesh.node (refMod q) i := by rw [hr]; exact hn
  rcases hm with rfl | ... | rfl
  · exact h1 9 rfl rfl
  ...
```
日志：
```
error: BridgeAndCheck.lean:13:8: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
```
**按红线不要用 maxRecDepth。** 建议把 9 个分支拆成 9 条**顶层引理**（q 为字面量），
让 kernel 每条只检查一个 `node`/`refMod` 分支：
```lean
theorem node_eq_ref11 (i : ℕ) : node 11 i = PrimePowerAP.Mesh.node 9 i := rfl
theorem node_eq_ref13 (i : ℕ) : node 13 i = PrimePowerAP.Mesh.node 9 i := rfl
...
theorem node_eq_ref {q i : ℕ} (hm : Good q) :
    node q i = PrimePowerAP.Mesh.node (refMod q) i := by
  rcases hm with rfl | ... | rfl
  · exact node_eq_ref11 i
  ...
```
若顶层 `rfl` 仍触发递归，则把 `endpoints` 里对 `node_eq_ref` 的 `simp only`
改为每个分支直接 `rcases hm ... <;> decide +kernel`，完全取消这个全局引理。

## 当前 `AlgebraTrace` 状态（同上一条）

`576/584` 的 `entry30` vs `coeff30`、`663/670` 的 `entry30 (s2 q)` vs `entry30 2`。

---

# 20:15 更新（`fix-at-bc3.patch` 验证中）

## 已通过

- ✅ `AlgebraTrace`：`Build completed successfully (18315 jobs)`
- ✅ `AlgebraAll`：`Build completed successfully (18317 jobs)`，2.6 s
- ✅ `AlgebraFactor` / `SharedScalars` / `AnalyticWheel` / `CompositeBand` / `Q11Blocks`

## 仍在编译（无报错，但内存/时间偏高）

- `Q11BaseFac`：约 **51.7 GB RSS / 742 s** 仍未结束
- `BridgeAndCheck`：约 **29.8 GB RSS / 843 s** 仍未结束

两者都超过 CI 的 **16 GB** 预算，属于提交前必须处理的风险（不是逻辑错误）。
后续建议：
1. `Q11BaseFac` 按 `box2..box7` 拆成 2–3 个文件或按 `conv whnf` 分组；
2. `BridgeAndCheck` 的 `SharedPins` tile 表可按速率/模数拆分，避免单文件 30 GB；
3. 若云端能完成，先记录实际峰值，再决定拆分粒度。

## 待这两个通过后

- `Checks19`（依赖 `Q11BaseFac` + `BridgeAndCheck`）
- `Q11Checks.q11_3361` 首闭环

---

# 20:25 更新：Q11BaseFac kernel 递归，BridgeAndCheck 超时

## 已通过

- ✅ `AlgebraTrace`（18315 jobs）
- ✅ `AlgebraAll`（2.6 s）

## `Q11BaseFac.lean`：kernel deep recursion（3 处）

```
error: Q11BaseFac.lean:262:26: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` ...
error: Q11BaseFac.lean:268:26: ...
error: Q11BaseFac.lean:274:26: ...
```
对应：
```lean
box3 : {v // v = packedOutputs1With hq hd Q11Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
box4 : ... packedOutputs2 hq hd layer2 layer2 true ...
box5 : ... packedOutputs2 hq hd layer2 layer3 false ...
```
`box2` 已过；`box3/4/5` 的 `conv => rhs; whnf` 在 kernel 检查时递归过深。
注意：文件已有 `set_option maxRecDepth 65536`，仍不够；**按红线不能继续加 maxRecDepth。**

**结构性修法建议**：
1. 不要对完整 `packedOutputs*` 做 `conv rhs whnf`；把 packed word 按 **chunk** 切分
   （与 C 线 `L = 2^22/2^23` 同一思路），逐块 `whnf` 后用 `append` 引理拼回；
2. 或改成显式 `decide +kernel` 的小步引理（例如先证 `FactorMachine.run` 的单步等式，
   再 `trans` 拼接），避免一次性展开整条递归；
3. 每个 box 拆成独立文件**不会**降低单条声明的递归深度，除非同时做 1/2 的切分。

## `BridgeAndCheck.lean`：2400 s 超时（无报错）

```
BC EXIT 124
```
- 日志里 `grep -c "^error"` = 0，说明不是类型错误，而是**单个声明耗时/内存失控**；
- 峰值约 30 GB，远超 CI 16 GB 与 30 min 预算；
- 最可能的位置：`SharedPins` 的 `pins_of_tiles`/`decide +kernel`，或 `endpoints` 的 `decide +kernel`。

**建议**：
1. 用 `set_option profiler true` 重编一次，定位到具体声明；
2. 把 `SharedPins` 按速率拆成 3 个文件（`pins19/pins18/pins17`），每文件只含一组 tile；
3. 若 `endpoints` 的 `decide +kernel` 是瓶颈，改成 9 条字面量引理（每 q 一条）。

## 日志

- `next-steps/deepseek-opencode/logs/q11basefac_2025.log`
- `next-steps/deepseek-opencode/logs/bridge_timeout_2025.log`

---

# 20:45 更新：SharedPins 拆分后，`BridgeAndCheck` 的真正瓶颈是 `endpoints`

## 新补丁已应用
- `323b277`：`listFin` 替换 `packFin`（Q11BaseFac 24 个 box 改为 `List ℕ`）
- `13e40b1`：SharedPins 拆成 `SharedPins19A/19B/18/17` + 30 行 `SharedPins.lean`
- Task0ad 的 `pinCertificate` 确认是 **private**，无法直接复用（`grep ": Pins "` 只看到 private 声明）。

## 实测：`BridgeAndCheck` 仍不是 10 s

单独跑 `lake build ...BridgeAndCheck`：**29.9 GB RSS / 352 s+ 未结束**（无报错）。
用 Roadmap 的 head-45 快验，把瓶颈定位到**前 45 行**：

```lean
theorem endpoints {q : ℕ} (hm : Good q) :
    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧
    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by
  simp only [node_eq_ref hm, PrimePowerAP.Mesh.node, ← PrimePowerAP.TileEdges.quick_eq]
  rcases hm with rfl | ... | rfl <;> decide +kernel
```

head-45 的 `lake env lean --stdin` 在 **341 s 时已到 11.7 GB RSS**，仍在 100% CPU；
说明 `rcases hm ... <;> decide +kernel` 的 9 路 `node q (cellCount q)` 内核计算
才是 30 GB / 2400 s 的主因，**不是** SharedPins（pins 拆分本身方向正确）。

**结构性修法建议（不动 maxRecDepth）**：
1. 把 `endpoints` 拆成 9 条顶层字面量引理：
   ```lean
   private theorem endpoints11 : node 11 0 ≤ ... ∧ ... := by decide +kernel
   ...
   theorem endpoints {q} (hm : Good q) := by rcases hm ... <;> exact endpoints11
   ```
   每条只让 kernel 算一个 q；若单条仍 >16 GB，再拆到独立文件。
2. 或用 `data/params_a905_raw.json` 里的 `topNode`/`threshold` 预计算值写成字面量，
   用 `norm_num`/`rfl` 证明，而不是在 kernel 里重算 `node q (cellCount q)`。
3. `Simp only [node_eq_ref]` 可保留，但 `decide +kernel` 的 9 路合并必须拆开。

## `Q11BaseFac`：listFin 后仍需单独测

之前与 `ps.sh` 的 BC 并发时看到 **63 GB RSS / 88 s**；由于并发干扰，需要等 BC 修好后
单独重跑一次。若仍 >16 GB，按 patch 建议拆 `Q11Base` / `Q11Fac` 两文件。

---

# 21:00 更新：endpoints 修复与 listFin 在本环境**未达到文档预期**

## 已应用
- `8673e38`：`endpoints` 改用 `node_eq_fast`（FastEnd.value）+ 9 条顶层引理
- `323b277`：`AlgebraFactor` 的 `listFin`（21 处）、`Q11BaseFac` 的 box 类型改为 `List ℕ`

## `BridgeAndCheck` 实测：仍 23–30 GB / 212 s+

```
/usr/bin/time -v lake build ...BridgeAndCheck
# 86 s: 30.2 GB RSS
# 212 s: 23.1 GB RSS（仍在跑）
```
`node_eq_fast` / `endpoints11..41` 已确认在云端文件中（line 37/41），但峰值没有下降。

**新的定位（重要）**：`BridgeAndCheck.lean` 仍然包含
`namespace SmallModAP.SharedPins` 的**逻辑部分**（line 946–1046，`separated2` /
`exact_facts2` / `pins_of_tiles` / `pins_extend` / `pins_mono`），其中
`separated2` 的
```lean
  rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
```
仍是 30 GB 的候选。建议把这段 **SharedPins 逻辑整体移到 `SharedPins.lean`**
（与 tile 文件一起），`BridgeAndCheck` 只保留桥接逻辑，预计即可回到秒级。

## `Q11BaseFac` 实测：`listFin` 后仍 64.7 GB / 106 s

```
/usr/bin/time -v lake build ...Q11BaseFac
# 106 s: 64.7 GB RSS（仍在跑）
```
云端确认 `AlgebraFactor.lean` 有 21 处 `listFin`，`Q11BaseFac.lean` 的 box 类型已是
`List ℕ`；但 24 个 box 在同一文件里仍累积到 64 GB。
建议按 patch 建议拆成 `Q11Base` + `Q11Fac` 两文件（每文件 12 个 box），
并单独测量每个 box 的峰值；若单 box 仍 >16 GB，则需要把 `conv whnf` 改成
按 chunk 分段求值。

## 日志

- `next-steps/deepseek-opencode/logs/q11basefac_listfin_2100.log`
- `next-steps/deepseek-opencode/logs/bridge_endpoints_fix_2100.log`

---

# 21:10 更新（`decouple-bc-q11` 补丁验证）

## ✅ `Q11Base` 通过（接近 CI 上限）

```
✔ Built ...Q11Base (11s)
Elapsed: 16.08 s
Maximum resident set size: 14,271,084 KB ≈ 13.6 GiB
```

`Q11Base`（10 个 `c1Word`）已落在 16 GiB 预算内，但余量很小。

## ❌ `BridgeAndCheck` 仍然 30 GB / 200 s+

补丁把 SharedPins 逻辑迁出、`endpoints` 改用
`rw [h, ← posNode_eq, endAt]` + `TileEdges.quick`，但实测：
```
86 s  : 30.2 GB RSS
212 s : 23.1 GB RSS（仍在跑）
```
说明 `endpoints11..41` 的 `decide +kernel` 仍然是高内存点；
`TileEdges.quick` 在 kernel 中并没有文档预期的“秒级”。

建议下一步：**不要再用 `decide +kernel` 算 `endpoints`**。
`params_a905_raw.json` 已有每 q 的 `topNode`/`threshold` 字面量；
把 `endpoints` 改成引用预计算常量的引理（`norm_num`/`rfl`），
或拆成 9 个独立文件分别验证（单 q 单文件），避免一次 9 路 kernel 计算。

## ⚠️ `Q11Fac` 正在单独测量

当前 81 s 时约 **44–52 GB RSS**（两个 Q11Fac lean 进程，可能是 lake 并行 facet），
仍未结束；远超 16 GB。
若最终仍 >16 GB，需要把 24 个 box 再按 `box2..box7` 或 `D1/D5` 拆成更多文件，
并把 `conv => rhs; whnf` 改成按 chunk 分段求值。

## 日志

- `next-steps/deepseek-opencode/logs/q11base_2110.log`
- `next-steps/deepseek-opencode/logs/bridge_decouple_2110.log`

---

# 21:15 更新：`Q11Fac` 最终峰值 66.8 GB（通过但超 CI 4×）

```
✔ Built ...Q11Fac (155 s)
Elapsed: 2:39.87
Maximum resident set size: 66,816,836 KB ≈ 63.7 GiB
Q11FAC EXIT 0
```

结论：
- `Q11Fac` **逻辑上编译通过**（155 s < 30 min），但 **RSS 66.8 GB**，远超 CI 16 GiB；
- `Q11Base` 11 s / 13.6 GiB ✅（余量很小）；
- `BridgeAndCheck` 仍 30 GB / 200 s+（`endpoints` 的 `decide +kernel`）。

**下一步建议（Q11Fac）**：把 24 个 box 按顺序拆成 4–6 个模块
（例如 `Q11FacA/B/C/D`，每个 4–6 个 box，后一个 import 前一个），
让单文件器堆峰值降到 ~11–17 GB；文件预算仍充足（当前约 27/64）。
或把每个 `conv => rhs; whnf` 改成按 chunk 分段求值。

---

# 21:30 验证：Q11Fac 5 路拆分结果 + BridgeAndCheck 仍慢

## `Q11Fac*` 5 个模块全部编译通过，但峰值分化明显

| 模块 | 时间 | 峰值 RSS | 16 GiB 预算 |
|---|---:|---:|---|
| `Q11FacD1` | 22.0 s | **14.0 GB** | ✅ |
| `Q11FacB0D5a` | 62.3 s | **46.5 GB** | ❌ |
| `Q11FacB0D5b` | 28.9 s | **21.2 GB** | ❌ |
| `Q11FacB1D5a` | 73.1 s | **40.9 GB** | ❌ |
| `Q11FacB1D5b` | 29.1 s | **19.1 GB** | ❌ |

结论：`D1` 已达标；`D5` 的 6 个 box（12 lanes）仍太重。
建议把每个 `D5` 命名空间按 **每 2–3 个 box 一个文件**再拆
（`box2..4` → 约 20–23 GB；`box5..7` → 约 10–12 GB），
或直接把 6 个 box 各自拆成单独文件（每文件约 7–9 GB）。
文件预算：当前 31/64，再拆 8–10 个仍有余量。

## `BridgeAndCheck` 仍然不是秒级

- `lake build ...BridgeAndCheck`：**25.8 GB / 76 s**（仍高于 16 GiB）；
- `head -n 155` + `profiler` 快验在 **180 s 超时仍无输出**（HEX EXIT 124），说明
  `endpoints11..41` 是第一个慢声明，profiler 还没来得及打印下一条。
- 结论：`TileEdges.quick` 重写仍未把 kernel 求值压到秒级。

**建议（结构性，非 maxRecDepth）**：
1. 不再用 `decide +kernel` 算 `endpoints`；用 `params_a905_raw.json` 的
   `topNode`/`threshold` 字面量，配合 `norm_num`/`rfl`（或用 `Mesh.endpoints`
   的已证结果 + 单调性）证明数值不等式；
2. 或把 9 个 `endpoints` 各拆独立文件，单文件只含一个 q（先测 q=11 的峰值，
   若仍 >16 GB 则方案 1 是唯一出路）。

## 日志
- `next-steps/deepseek-opencode/logs/q11fac_split_2130.log`

---

# 21:45 更新（`fix-atIndex-endpoints-and-pretruncate-q11facd5` 验证）

## `AlgebraFactor.lean`：patch 的预截断证明不通过

应用 `20821bb` 后，`AlgebraFactor` 编译失败：

1. **line 224 `mod_intModEq`**：`push_cast` 把 `↑(a / m)` 改写成 `↑a / ↑m`，
   `linarith` 失败（报 `a - a%m < m*(a/m)` 反例）。
   本地已改成 `simpa only [Nat.cast_add, Nat.cast_mul] using congrArg ...`，
   这一处已修。
2. **line 274 / 286**（`fromPacked2` 的 `rw [if_neg/if_pos, hcoll1, hcoll2, hrun, read_listFin]`）：
   - `rw` 找不到 `hcoll1/hcoll2` 的模式（目标里的 binder 名是 `us`，`hcoll` 是 `xs`，
     rw 不做 alpha 匹配）；
   - 改成 `simp only [hcoll1, hcoll2, hrun]` 后报 `simp made no progress`；
   - 去掉 `if_neg/if_pos` 后仍在 `rw [read_listFin]` 处 pattern 失败。
   
   **需要 Gemini 重写 `fromPacked2` 这段证明**：`cases sq` 已经把 `sq` 特化，
   `packedOutputs2` 展开后是嵌套的 `collect`；建议用
   `conv => lhs; rw [hcoll1]` 或先 `change` 成与 `hcoll1` 完全相同的 binder 形式，
   再逐步替换，而不是一条 `rw` 列表。

## `BridgeAndCheck`：改用 `Edges.atIndex` 后仍然 27.8 GB / 145 s

```
145 s : 27.8 GB RSS（仍在跑）
```
`node0_le_9` / `top_ok_*` 现在确实用的是 `Edges.atIndex`（见 line 36–70），
但 kernel 仍然重；说明 **`atIndex` 的 well-founded recursion 在 `decide +kernel`
里本身就不是秒级**，不是 `quick` 独有的问题。

**结论**：`endpoints` 必须彻底避免 kernel 求值：
- 直接用 `params_a905_raw.json` 的 `topNode`/`threshold` 字面量，
  用 `norm_num`/`rfl` 做纯算术不等式；或
- 用已证 `Mesh.endpoints`（q=9/25/49）+ `node` 单调性做区间夹逼；
- 不要再在 `decide +kernel` 里展开 `atIndex`。

## `Q11FacD5` 拆分：未测到

因为 `AlgebraFactor` 先失败，`Q11FacD5Init` / `Q11FacB0D5_2` 都未能开始编译。
`AlgebraFactor` 修好后按原顺序测。

## 日志
- `next-steps/deepseek-opencode/logs/algebrafactor_pretruncate_2145.log`
- `next-steps/deepseek-opencode/logs/bridge_atindex_2145.log`

---

# 22:00 更新（v2 补丁：SharedPins 已秒级通过）

## ✅ `AlgebraFactor` / `AlgebraAll`
```
AlgebraFactor EXIT 0
AlgebraAll EXIT 0
```
`fromPacked2` 的 `checked.trans (...)` 拼接与 `match sq` 提升这次通过。

## ✅ `SharedPins` 15.1 s / 8.5 GB

```
✔ SharedPins18 (7.2s), SharedPins19B (7.6s), SharedPins19A (7.9s), SharedPins (3.1s)
Build completed successfully (19933 jobs)
Elapsed: 15.11 s
Maximum resident: 8,519,128 KB ≈ 8.1 GiB
SP EXIT 0
```
说明去掉 tile 文件里的 `decide +kernel`（改用解析证明）后，SharedPins 已完全落回预算内。

**注意（需要 Gemini 同步到补丁）**：tile 文件改为只 import `FiniteBridge` 后，
`tileJoin` / `Tiles` / `tileBatch` / `PrimePowerAP.Registers` 都不在作用域；
我在云端给 `SharedPins19A/19B/18/17` 各补了：
```lean
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbe274a9d.NodeCertificate
```
（否则会报 `Unknown identifier tileJoin/Tiles/tileBatch` 与 `unknown namespace PrimePowerAP.Registers`。）
本仓库已同步这 4 个 import 修改。

## 正在测
- `BridgeAndCheck`（预期秒级）
- `Q11FacD5Init` → `Q11FacB0D5_2`（看预截断+单 box 拆分后的峰值）

---

# 22:40 更新（v2 补丁单进程复测）

## ✅ 通过
- `AlgebraFactor` / `AlgebraAll`：`EXIT 0`
- `SharedPins`：**15.1 s / 8.5 GB**（需补 3 个 Task0ad import，已在 `142bd12` 修正）

## ❌ `BridgeAndCheck`：单进程仍然 300 s 超时

清掉所有重复 `lake/lean` 后，单进程：
```
/usr/bin/time -v timeout 300 lake build ...BridgeAndCheck
Exit status: 124
BC_DONE_0
```
- **300 s 仍未编译完**，不是并发/锁竞争问题；
- 文件已经按 v2 补丁删除了 `decide +kernel`（可以 `grep` 确认），
  因此慢点不再是 `atIndex` kernel 求值，而是 patch 新增的
  **解析式 `threshold_le_node_top` / `78` 次幂 `norm_num`** 或其它重型证明；
- 需要 `profiler` 精确定位到具体声明（注意把 `set_option profiler true`
  插在 import 之后），或按声明拆分单独测。

## 尚未测
`Q11FacD5Init` / `Q11FacB0D5_2` 因为 BC 占用串行时间，还没开始；
下一轮先单测这两个（它们不依赖 BC）。

---

# 22:50 更新：`Q11FacD5Init` 通过，`Q11FacB0D5_2` 仍 max recursion

## ✅ `Q11FacD5Init`
```
Elapsed: 4.05 s
Maximum resident: 1,012,992 KB ≈ 1.0 GiB
```
layer1 缓存方案有效。

## ❌ `Q11FacB0D5_2`（单 box）仍失败

```lean
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : List ℕ // v = packedOutputs2 hq hd layer1 layer1 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
```
日志：
```
warning: Q11FacB0D5_2.lean:9:42: exponent 281072376 exceeds the threshold 256, exponentiation operation was not evaluated
error: Q11FacB0D5_2.lean:9:42: maximum recursion depth has been reached
error: Q11FacB0D5_2.lean:8:96: unsolved goals
```
- `box2` 的 `conv => rhs; whnf` 仍然抛 **max recursion**（文件已有 65536，且我们不能加 maxRecDepth）；
- 还出现 `exponent 281072376` 的告警，说明 `listFin` 之后仍有一个巨大的幂/打包运算在 kernel 里展开；
- 结论：单 box 拆分 + 预截断 **尚未解决** box2 的 kernel 递归；需要把 `packedOutputs2` 的求值改成
  **按 chunk 分段**（或改 `listFin` 的内部实现，避免一次性构造 281M 位的中间项）。

## `BridgeAndCheck`
仍是 **300 s 超时（exit 124）**，详见上一条；需要 profiler 定位其解析证明中的慢声明。

---

# 23:15 更新（`fix-packedoutputs2-shift-and-bc-squaring-chain-v2` 验证）

## ✅ 通过
- `AlgebraFactor` / `AlgebraAll`（23:01 生成 olean）
- `Q11FacD5Init`：4.05 s / 1.0 GiB
- `Q11FacB0D5_2`（单 box）：**34.85 s / 19.1 GiB**
  ```
  ✔ Built Q11FacB0D5_2 (30 s)
  Elapsed: 0:34.85
  Maximum resident: 20,068,268 KB ≈ 19.1 GiB
  ```
  （`TraceMachine.difference` 修复确实解决了原来的 max recursion / exponent 281M 问题，
  但仍比 16 GiB 高约 20%，需要再压一点。）

## ❌ `BridgeAndCheck`：单进程仍然超时

```
577 s : 20.7 GB RSS（仍未结束，无 olean）
```
- 已确认云端文件是 v2 版本（有 `exp_lb_chain` / `exp_taylor4`，0 个 `decide +kernel`）；
- 但 8 步平方链仍未把 BC 压到秒级；仍有别的声明在跑 20 GB+ / 10 分钟。
- 需要 `profiler` 定位（`set_option profiler true` 插在 import 后），
  重点怀疑：`ideal_ge_*` / `exp_lb_chain` 的 `decide` 链、或 `low_of_cells2` 的证明。

## 建议下一步
1. `BridgeAndCheck`：profiler 逐声明；若 `ideal_ge_*` 是元凶，把 7 条常数换成
   `params_a905_raw.json` 的 `topNode` 字面量，直接 `norm_num`/`rfl`（不再用 exp 链）。
2. `Q11FacB0D5_2`：19.1 GiB 只差一点，优先试
   - 把 `box2` 的输入 `layer1` 再按坐标 `d=5` 预截断（当前只用 `difference` 做模约简）；
   - 或把 `Q11FacB0D5_2` 拆成 `_2a/_2b` 两个坐标（φ(5)=4 → 2+2）。

---

# 00:05 更新（Bridge 4 模块拆分验证）

## 现象：4 个模块都恰好 180 s 超时，但 RSS 只有 ~1 GB

```
BridgeEndpoints: 3:00.02, 1.08 GB
BridgeNode:     3:00.02, 1.06 GB
BridgePages:    3:00.03, 1.08 GB
BridgeAndCheck: 3:00.02, 1.05 GB
```

这不是 Bridge 模块本身重，而是 **`lake` 在重编依赖**：
`lake build ...BridgeEndpoints -v` 显示正在 `Ran Task0ad.../CellCheck:irArts`
（之前的多次 `kill -9 lean` 留下了不完整/时间戳错乱的 olean，触发依赖重编）。
因此 4 个 180 s 超时是依赖重建，不是 Bridge 逻辑卡死。

**处理**：已启动一次**不带 timeout**的完整串行构建
（`BridgeEndpoints → BridgeNode → BridgePages → BridgeAndCheck`），
让依赖一次性重建完；完成后再看真实的单模块耗时/RSS。

## 结论待定
在依赖重编完成之前，不能判定 Bridge 拆分是否成功；
当前只是确认“180 s 超时”不是模块本身的证据。

---

# 00:55 突破：Bridge 4 模块全部秒级通过

根因修复：
1. **变量索引 `node_eq_ref` 的 defeq 死循环**：`node q i = Mesh.node (refMod q) i`
   在 `i` 为变量时会让 Lean 展开 `atIndex` 的 well-founded recursion
   （单文件 35.8 GB / 68 min）；具体字面量 `rfl` 只需 3 s。
   - 删掉变量版 `node_eq_ref`，改为 `node_zero_eq`（i=0）与
     `node_top_eq`（i=cellCount q），`rcases hm <;> rfl`。
2. **`checked2` 改用 `Mesh.node (refMod q)`**（不再用 `SmallModAP.node q`），
   这样 `BridgePages.rangeTests2_sound` 不再需要变量索引 rewrite。
3. 命名空间修正：
   - `Pins` 在 `PrimePowerAP.RangeEnvelope.Pins`；
   - `posNode_eq` 在 `PrimePowerAP.Thresholds.posNode_eq`；
   - `posNode` 需 `change` 成 `endAt (nodeBin ...)` 后再 `exact pf.edge`。

## 实测（单进程）

| 模块 | 耗时 | 峰值 RSS |
|---|---:|---:|
| `BridgeEndpoints` | 3.4 s | ~8.1 GB |
| `BridgeNode` | 3.3 s | ~8.2 GB |
| `BridgePages` | 4.9 s | ~8.4 GB |
| `BridgeAndCheck` | 2.9 s | ~8.2 GB |

全部通过，且远低于 16 GiB。

## 下一步
- `Checks19`（q=11 首闭环）
- `Q11FacB0D5_2` 19.1 GiB 仍需按坐标拆 `_2a/_2b`。

---

# 01:10 更新：Bridge 4 模块全秒级通过；Checks19 卡在 gate0..9

## ✅ Bridge 4 模块实测

| 模块 | 耗时 | 峰值 |
|---|---:|---:|
| BridgeEndpoints | 3.4 s | 8.1 GB |
| BridgeNode | 3.3 s | 8.2 GB |
| BridgePages | 4.9 s | 8.4 GB |
| BridgeAndCheck | 2.9 s | 8.2 GB |

根因与修复：
1. 变量索引 `node q i = Mesh.node (refMod q) i` 的 defeq 会展开 `atIndex` 的
   well-founded recursion（35.8 GB / 68 min）；改为只在 `i=0` / `i=cellCount q`
   用具体字面量 `rfl`（`node_zero_eq` / `node_top_eq`）。
2. `checked2` 改用 `Mesh.node (refMod q)`（不再用 `SmallModAP.node q`）。
3. 命名空间：`Pins` 在 `PrimePowerAP.RangeEnvelope.Pins`；`posNode_eq` 在
   `PrimePowerAP.Thresholds.posNode_eq`；`posNode` 先 `change` 到 `endAt (nodeBin ...)`。

## ❌ Checks19：gate0..gate9 的 `run2` 全为 false

```
error: Checks19.lean:1342:10: Tactic `decide` proved that the proposition
  run2 11 (↑lower) (↑upper) (words2 Q11Family.family 0) = true
is false
... 1349/1357/1365/1373/1381/1389/1397/1405/1413 同样失败 (c=1..9)
```
- `lower`/`upper` 是 `Q11Knots.grid.lo/hi` 的 cache（`conv => rhs; whnf` 通过）；
- 失败点是 **q=11 的 10 个剩余类的 `words2`/`run2` 证书**，不是类型错误；
- 需要 Gemini 检查：`Q11Family.family` 的层、`SharedPins.pinsOf` 或 knots 数据
  是否与 `listFin`/`checked2` 改造后的 `Q11Base`/`Q11Fac` 一致。

## 其它
- `Q11FacB0D5_2` 19.1 GiB（仍略超 16）；其余 D5 文件按同规模估计。
- 建议下一步：先修 `Checks19` 的 gate 证书（最可能是 `Q11Base.c1` 或
  `Q11Family` 的 packed 值与新的 `listFin` 数据不一致），再回头压 D5 的内存。

---

# 01:35 更新（`fix-q11-knots-and-d5-ram` 验证）

实例已重启（新 IP `119.45.220.161`，/data 已挂载），补丁已应用（`3221ae7`）。

## ❌ `AlgebraFactor` 先失败，后续 D5/Checks19 未开始

```
error: AlgebraFactor.lean:439:73: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  modulus (M.den * h) w
in the target expression
  ↑(FactorMixer.normalized (M.den * h * 2 ^ bits30 q (a + b)) ...)
```
以及同样的 `line 460:48`。

原因：`sampleProd30`/`combineSamples30` 这段在 `dsimp only` 之后，
`FactorMixer.modulus (M.den*h) w` 已经被展开成 `M.den*h*2^w`，
所以 `TraceIdentities.difference_eq` 的 `modulus` 模式匹配不到。

建议 Gemini：
1. 在 `difference_eq` 前显式加
   `rw [show M.den * h * 2 ^ w = FactorMixer.modulus (M.den * h) w from rfl]`；
2. 或去掉对应的 `dsimp only`（`line 438` / `line 460` 前），让 `modulus` 保持折叠；
3. 或把 `difference_eq` 的结论也用 `show` 改写成 `M.den*h*2^w` 形式。

## 尚未测到
- `Q11FacB0D5_2 / B1D5_2 / B0D5_3 / B1D5_3` 的 4–6 GiB 目标（AF 未过，全部 `EXIT 1`）
- `Checks19`（同上）

## 已确认同步
- `data/knots_a905.json`、`scripts/compute_knots_a905.py`、`scripts/fast_hist1.c` 已按补丁更新；
- 新 IP 已写入 `/tmp/a905_ip.txt`，实例正在运行。

---

# 02:00 里程碑：`Checks19` 通过，q=11 主定理闭环

## ✅ 编译与公理检查

```
✔ Built Checks19 (76 s)
Elapsed: 1:54.45
Maximum resident: 23,220,252 KB ≈ 22.1 GiB
Checks19 EXIT 0
```

```lean
#print axioms SmallModAP.Q11Checks.q11_3361
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

**q = 11 的 3361 主定理已全链路通过，无 sorry / 额外公理。**

## 本轮 AlgebraFactor 修补（本地）

补丁 `336d173` 之后还剩两处机械问题，已本地修好：
1. `hprod_eq` 的 `if sq then` 与目标里的 `if sq = true then` 形式不一致；
   统一成 `if sq = true then`。
2. `rw [hprod_eq, ...]` 改为 `rw [hprod_eq]` + `simp only [polyEvalNat_eq, ...]`，
   避免 `0 * n` 模式未命中。

## Q11Fac 内存实测

| 模块 | 时间 | 峰值 |
|---|---:|---:|
| Q11FacB0D5_2 | 59.7 s | 17.4 GB |
| Q11FacB1D5_2 | 32.5 s | 15.7 GB |
| Q11FacB0D5_3 | 27.5 s | 20.7 GB |
| Q11FacB1D5_3 | 28.0 s | 16.9 GB |
| Checks19 | 114 s | 23.2 GB |

- 逐样本 Toom-Cook 把 D5 从 46 GB 降到了 15–21 GB；
- 但 `B0D5_2` / `B0D5_3` / `Checks19` 仍高于 16 GiB 红线；
- 下一步优先把 `B0D5_2`、`B0D5_3` 再按样本/坐标拆（或降低 `Checks19` 的
  `lower/upper` 缓存峰值），目标全部 ≤16 GiB。

## 结论
q=11 的数学闭环已完成；剩余是 **CI 内存预算** 的工程问题，不是证明问题。
