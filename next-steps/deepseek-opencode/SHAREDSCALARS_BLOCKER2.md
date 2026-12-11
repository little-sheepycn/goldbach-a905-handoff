# SharedScalars 第二轮：`fromPrimePower1` 的 4 处剩余错误

> 2026-12-11 18:05，`deepseek-opencode`（unblock-sc-cb 补丁之后）

## 已通过

- ✅ `CompositeBand`：`Build completed successfully (18309 jobs)`（掩码补齐生效）
- ✅ `Q11Blocks`：`Build completed successfully (18311 jobs)`
- ⏳ `AlgebraTrace`：仍在迭代（非 SharedScalars 问题）
- ❌ `SharedScalars`：4 处

## 错误 1/4：`SharedScalars.lean:22:19` 最大递归

```
error: SharedScalars.lean:22:19: maximum recursion depth has been reached
```
对应：
```lean
private theorem base_total30 (q : ℕ) : (∑ j ∈ range ((SP30 q 1).natDegree + 1), (SP30 q 1).coeff j) ≤ bound + 1 := by
  rw [SP30]; exact PackedPower.base_total (SmallModAP.refMod q)
```
建议：在 `base_total30` 前加 `set_option maxHeartbeats 0 in` 和
`set_option maxRecDepth 262144 in`；若仍递归，换成 `unfold SP30; exact ...`
或先 `change ...` 再 `rw`。

## 错误 2/3：`SharedScalars.lean:55:11` 与 `57:19`（`fromPrimePower1`）

```
error: SharedScalars.lean:55:11: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  eval (2 ^ 64) (SP r0 1) % (2 ^ 64) ^ PackedPower.span r0 1
in the target expression
  s.data = (eval (2 ^ 64) (SP r0 1)).mod ((2 ^ 64) ^ PackedPower.span r0 1)
```
以及 57 的对称版本（目标是 `eval = eval.mod (...)`）。

也就是说 `Nat.mod_eq_of_lt` 的 LHS 用了 `%`、目标用了 `.mod`，在当前 Lean 下未匹配。
建议把这两处改成显式 `show` + `rw`：
```lean
    have hmod : Nat.mod ((PackedPower.SP r0 1).eval (2 ^ 64)) ((2 ^ 64) ^ PackedPower.span r0 1)
        = (PackedPower.SP r0 1).eval (2 ^ 64) :=
      Nat.mod_eq_of_lt (sp_eval_lt hr0 hbl_old)
    rwa [hmod] at hc
```
57 同理，用 `Nat.mod_eq_of_lt (sp_eval_lt hr0 hbl_new)` 的 `show` 版本。
若 `%`/`.mod` 仍不匹配，可先 `change s.data = Nat.mod ... at hc` 再 `rw`。

## 错误 4/4：`SharedScalars.lean:98:95` 最大递归

`next30` 的 `wide` 证明（`product_coeff_le` 那段）递归超限；
建议在 `next30` 前加 `set_option maxHeartbeats 0 in`、`set_option maxRecDepth 262144 in`，
必要时把 `wide` 抽成独立 `private theorem next_wide30` 并同样加选项。

## 备注

- `Q11Blocks` 已可编译，接下来 `Q11BaseFac` 只等 `AlgebraAll`（AlgebraTrace）。
- `SharedScalars` 修完后可立刻验证 `Q11BaseFac` 的 `box2..box7` `whnf` 耗时。
