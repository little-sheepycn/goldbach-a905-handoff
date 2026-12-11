import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.BridgeAndCheck

/-! # Low-range (finite band) certificates with the `3361` target

The verified tasks `Task0ad539d` (prime powers 9,25,27,49) and `Task1e6f865`
(composites 15,21,33,35,39,45,51) certify their cells with the *3361* budget
(`MeshBridge.CellBound`, `BridgeAndCheck.CellBound2`), then weaken the final
statement to `n/(3360 log n) - log n` through `PrimePowerAP.log_reserve`.

For the cut `3 ≤ q ≤ 52, q odd` with target `n/(3361 log n)` we stop directly at
`FiniteBand.interpolate 3361`, so the very same numerical certificates give the
stronger conclusion.  No new data is needed.
-/

namespace SmallModAP.Composites
open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.FiniteBand

private theorem bracketPP (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k)
    (hl : g 0 ≤ n) (hu : n ≤ g k) : ∃ i < k, g i ≤ n ∧ n ≤ g (i + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i, hi, h1, h2⟩ := ih hp (by omega)
      exact ⟨i, by omega, h1, h2⟩

/-- Prime powers `q ∈ {9,25,27,49}`: cells give the `3361` bound. -/
theorem lowPrimePower {q a n : ℕ} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49)
    (hn : 10 ^ 12 ≤ n) (ht : n ≤ PrimePowerAP.threshold q)
    (cert : ∀ i < cellCount q, CellBound q a i) :
    |FiniteBand.psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  have ends := endpoints hm
  have hk : 0 < cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, lo, up⟩ :=
    bracketPP (node q) n (cellCount q) hk (ends.1.trans hn) (ht.trans ends.2.1)
  obtain ⟨h2, l, u⟩ := cert i hi
  exact FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h2 lo up l u

namespace Composites

open CompositeAP

private theorem bracket2 (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k)
    (hl : g 0 ≤ n) (hu : n ≤ g k) : ∃ i < k, g i ≤ n ∧ n ≤ g (i + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i, hi, h1, h2⟩ := ih hp (by omega)
      exact ⟨i, by omega, h1, h2⟩

/-- Composites `q ∈ {15,21,33,35,39,45,51}`: cells give the `3361` bound. -/
theorem lowComposite {q a n : ℕ} (hm : CompositeAP.Good q)
    (hn : 10 ^ 12 ≤ n) (ht : n ≤ CompositeAP.threshold q)
    (cert : ∀ i < CompositeAP.cellCount q, CompositeAP.CellCheck2.CellBound2 q a i) :
    |FiniteBand.psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  have ends := CompositeAP.endpoints hm
  have hk : 0 < CompositeAP.cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, lo, up⟩ :=
    bracket2 (CompositeAP.node q) n (CompositeAP.cellCount q) hk
      (ends.1.trans hn) (ht.trans ends.2.1)
  obtain ⟨h2, l, u⟩ := cert i hi
  exact FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h2 lo up l u

end Composites
end SmallModAP.Composites
