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
