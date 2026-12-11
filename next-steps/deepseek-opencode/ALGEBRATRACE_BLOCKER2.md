# AlgebraTrace 第二轮（patch2 新引理）：4 处编译错误

> 2026-12-11 18:45，`deepseek-opencode`
> 已应用 `q11-close.patch` + `fix-sc-at-roadmap.patch`（提交 `301b37b`），
> `AlgebraTrace.lean` 在云端 `lake build` 报以下 4 处。

## 1. `line 495`：`tag_decomp` 的 `split_ifs <;> omega`

```lean
private theorem tag_decomp (tag : ℕ) :
    tag = tagOf (decide (Nat.mod (tag / 2) 2 = 1)) (decide (Nat.mod tag 2 = 1)) (tag / 4) := by
  unfold tagOf
  have h1 : Nat.mod tag 2 < 2 := Nat.mod_lt tag (by decide)
  have h2 : Nat.mod (tag / 2) 2 < 2 := Nat.mod_lt (tag / 2) (by decide)
  have h3 := Nat.div_add_mod tag 2
  have h4 := Nat.div_add_mod (tag / 2) 2
  have h5 : tag / 4 = (tag / 2) / 2 := by rw [Nat.div_div_eq_div_mul]
  rw [h5]
  split_ifs <;> omega
```
`omega` 报 `0 ≤ d - 4*e ≤ 2` 之类的反例，说明它把 `Nat.mod` 当原子。
建议：`split_ifs` 后用
```lean
have e1 : Nat.mod tag 2 = 0 ∨ Nat.mod tag 2 = 1 := Nat.mod_two_eq_zero_or_one tag
have e2 : Nat.mod (tag / 2) 2 = 0 ∨ Nat.mod (tag / 2) 2 = 1 := Nat.mod_two_eq_zero_or_one (tag / 2)
rcases e1 with h1|h1 <;> rcases e2 with h2|h2 <;> omega
```
（或先 `have` 把 `Nat.mod` 换成 `%` 再 omega）。

## 2. `line 508`：`indicator30` 的 cast 位置

```lean
    (∑ d ∈ s3.divisors, ∑ j ∈ range d.totient,
      paritySum s1 (fun p1 => paritySum s2 (fun p2 =>
        ((if tagOf p1 p2 d = divisor t ∧ j = index t then weight t else 0) * x (tagOf p1 p2 d) j : ℕ) : ℤ))) =
```
编译报：
```
fun p2 => (...) * x (...) has type Bool → ℕ but is expected to have type ℤ
```
即 `: ℤ` 落在了 `paritySum s2` 外层。改成内层显式 cast：
```lean
      paritySum s1 (fun p1 => paritySum s2 (fun p2 =>
        (((if ... then weight t else 0) * x (tagOf p1 p2 d) j : ℕ) : ℤ)))
```

## 3/4. `line 532` / `line 534`：`indicator30` 后续 `pos` 分支 unsolved

这是 `508` 的连锁（`sum_eq_single_of_mem` 后 `paritySum`/cast 形状不对）。
修好 508 后应连带消失；若仍在，请贴 `trace_state` 后的目标，我再补细节。

## 备注

- `SharedScalars` 与 `AnalyticWheel` 的其余错误我已直接修（`simpa [refMod]`、`hdiv` 后显式 `i+1=j+1`），正在重编。
- `AnalyticWheel` 若通过，`BridgeAndCheck` 也会继续。
