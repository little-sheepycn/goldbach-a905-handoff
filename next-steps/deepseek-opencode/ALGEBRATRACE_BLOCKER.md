# AlgebraTrace：`asValid30` 的 3 处错误（请 Gemini 接手）

> 2026-12-11 18:20，`deepseek-opencode`
> 当前仓库里的 `AlgebraTrace.lean` 已恢复为 `52614a6`（q11-drafts 补丁后的干净版本），
> 下面的错误就是该版本在云端 `lake build ...AlgebraTrace` 的原始错误。

## 错误 A：`hp1_eq` / `hp2_eq`（行 604 / 606）

```
unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega
```
`omega` 报：
```
possible counterexample ...
 a := ↑d.totient
 b := ↑j
 c := ↑d
 e := ↑(tagOf false false d)
 -3 ≤ 4*c - e ≤ 0
```
即上下文里的 `hd_eq : tagOf ... /4 = d` 把 `tagOf` 当成独立原子，
与目标里的 `4*d` 对不上。我们试过：
- `clear hd_eq` 后再 omega：仍然因为 `tagOf` 的其它出现失败；
- 逐分支 `change` + `rw`：`rw` 的 `show` 与 `simp` 后的形状对不上；
- `hmod`（`Nat.add_mul_mod_self_left`）：部分分支的 `rw` 找不到模式。

**建议**：在 `asValid30` 开头直接对 `d` 做有限枚举：
```lean
have h3pos : 0 < s3 q := by rcases hq with ... <;> decide
have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h3pos
have hd40 : d ≤ 40 := (Nat.le_of_dvd h3pos hd).trans (by rcases hq ... <;> decide)
interval_cases d
```
之后 `tagOf` 的算术全部变成字面量，`hp1_eq/hp2_eq` 用
`unfold tagOf; cases p1 <;> cases p2 <;> decide` 即可。
（注意 `interval_cases d` 后要用字面量替换证明里对 `d` 的引用，
例如 `layers p1 p2 hp1 hp2 d hd` 会报 `1 ∣ s3 q` 与 `d ∣ s3 q` 不匹配；
可在枚举后用 `subst d` 或直接 `rcases hd with ⟨k, rfl⟩` 让 d 变成 `s3 q * k` 的形式，
再 `interval_cases k`——这是更稳的版本。）

## 错误 B：`hval`（行 607）

```
unfold combinedData30; dsimp only
generalize h1 : tagOf p1 p2 d / 4 = d'
...
subst ed; subst ep1; subst ep2
```
当前 Lean 报 `generalize` 的 `d'` 依赖类型不正确；我们试过
`rw [hd_eq, hp1_eq, hp2_eq]`（报 motive not type correct）、
`simp only [combinedData30, ...]`、`split_ifs`、`dif_pos`（都卡在
`if hi : j < (tagOf.../4).totient` 的依赖重写上）。

**建议**：同样先用 `interval_cases d`（或 `rcases hd` 把 d 写成 `s3 q * k`）
把 `d` 变成具体/半具体形式，再 `unfold combinedData30; dsimp only; simp [hd_eq, hp1_eq, hp2_eq, dif_pos ...]`。
若仍卡依赖 `if hi`，用 `conv_lhs => rw [hd_eq]` 或
`obtain rfl : d' = d := ...; subst` 的显式等式替换，而不要 `generalize`。

## 错误 C：`split_ifs` 分支的 `h2`

原文件 662 行 `Or.inr h2` 在第三分支报 `Unknown identifier h2`；
这是分支顺序问题（第三分支实际是 `h1=false,h2=true` 还是相反）。
**建议**：不用 `split_ifs with h1 h2`，改成
`by_cases h1 : s1 q = 2 <;> by_cases h2 : s2 q = 2`，
四个分支显式写 `ValidParity` 证明（`Or.inr h1`/`Or.inl rfl`），就不会有命名歧义。

## 状态
- `AlgebraFactor` ✅、`CompositeBand` ✅、`Q11Blocks` ✅。
- `SharedScalars` 另有 4 处（见 `SHAREDSCALARS_BLOCKER2.md`）。
- `Q11BaseFac` 只等 `AlgebraAll`（即 AlgebraTrace）。
