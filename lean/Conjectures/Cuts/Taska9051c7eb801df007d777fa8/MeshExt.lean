import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

namespace PrimePowerAP
namespace MeshExt

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Mesh

/-! # Extra rates 2^20 and 2^21 for the a905 cut

`Mesh.rate` is fixed to `2^19 / 2^18 / 2^17` (refMod 9/25/49).  The q = 3, 5, 7
cells need rate `2^21` / `2^20`, so the seed and bin certificates are redone
here.  Seed: `s = floor(2^160 * exp(1/R))`.

Performance note: do *not* use `change` on `Covers ... (unit seed)` — the
definitional-equality search with the `ℕ+` coercion eats >200k heartbeats and
takes minutes.  Stating the goals with the same coercion and using
`refine ⟨?_, ?_⟩` + `show` keeps it fast (seconds). -/

abbrev scale : ℕ := Edges.scale

abbrev seed20 : ℕ := 1461503031128142440576798787045083955581731809442

set_option maxHeartbeats 0 in
theorem unit20 : Covers (2 ^ 20) 1 (unit seed20) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / ((2 ^ 20 : ℕ+) : ℝ) by norm_num) 8
  have hi := Real.exp_bound' (show (0 : ℝ) ≤ 1 / ((2 ^ 20 : ℕ+) : ℝ) by norm_num)
    (show (1 : ℝ) / ((2 ^ 20 : ℕ+) : ℝ) ≤ 1 by norm_num) (n := 8) (by norm_num)
  refine ⟨?_, ?_⟩
  · show (seed20 : ℝ) ≤ (scale : ℝ) * Real.exp (1 / ((2 ^ 20 : ℕ+) : ℝ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    norm_num [Finset.sum_range_succ, Nat.factorial, seed20, scale]
  · show (scale : ℝ) * Real.exp (1 / ((2 ^ 20 : ℕ+) : ℝ)) ≤ ((seed20 + 1 : ℕ) : ℝ)
    refine le_trans (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial, seed20, scale]

abbrev seed21 : ℕ := 1461502334229356525811540510844591417150708459476

set_option maxHeartbeats 0 in
theorem unit21 : Covers (2 ^ 21) 1 (unit seed21) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / ((2 ^ 21 : ℕ+) : ℝ) by norm_num) 8
  have hi := Real.exp_bound' (show (0 : ℝ) ≤ 1 / ((2 ^ 21 : ℕ+) : ℝ) by norm_num)
    (show (1 : ℝ) / ((2 ^ 21 : ℕ+) : ℝ) ≤ 1 by norm_num) (n := 8) (by norm_num)
  refine ⟨?_, ?_⟩
  · show (seed21 : ℝ) ≤ (scale : ℝ) * Real.exp (1 / ((2 ^ 21 : ℕ+) : ℝ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    norm_num [Finset.sum_range_succ, Nat.factorial, seed21, scale]
  · show (scale : ℝ) * Real.exp (1 / ((2 ^ 21 : ℕ+) : ℝ)) ≤ ((seed21 + 1 : ℕ) : ℝ)
    refine le_trans (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial, seed21, scale]

abbrev baseBin20 : ℕ := 3943904
abbrev capBin20 : ℕ := 21729919
abbrev startBin20 : ℕ := 28973225

theorem baseBin20_ok : logBin (2 ^ 20) 43 = baseBin20 :=
  pins_sound unit20 (by norm_num) (by decide +kernel)

theorem capBin20_ok : logBin (2 ^ 20) 1000000000 = capBin20 :=
  pins_sound unit20 (by norm_num) (by decide +kernel)

theorem startBin20_ok : logBin (2 ^ 20) 1000000000000 = startBin20 :=
  pins_sound unit20 (by norm_num) (by decide +kernel)

abbrev baseBin21 : ℕ := 7887808
abbrev capBin21 : ℕ := 43459838
abbrev startBin21 : ℕ := 57946451

theorem baseBin21_ok : logBin (2 ^ 21) 43 = baseBin21 :=
  pins_sound unit21 (by norm_num) (by decide +kernel)

theorem capBin21_ok : logBin (2 ^ 21) 1000000000 = capBin21 :=
  pins_sound unit21 (by norm_num) (by decide +kernel)

theorem startBin21_ok : logBin (2 ^ 21) 1000000000000 = startBin21 :=
  pins_sound unit21 (by norm_num) (by decide +kernel)

def nodeBin20 (i : ℕ) : ℕ := startBin20 + 4 * i
def node20 (i : ℕ) : ℕ := up (atIndex seed20 (nodeBin20 i)).1
def nodeBin21 (i : ℕ) : ℕ := startBin21 + 4 * i
def node21 (i : ℕ) : ℕ := up (atIndex seed21 (nodeBin21 i)).1

def downStep20 (x : ℕ) : ℕ := ((x - 1) * ((atIndex seed20 4).1 - scale)) / scale
def upStep20 (x : ℕ) : ℕ := (x * ((atIndex seed20 4).2 - scale)) / scale + 1
def downStep21 (x : ℕ) : ℕ := ((x - 1) * ((atIndex seed21 4).1 - scale)) / scale
def upStep21 (x : ℕ) : ℕ := (x * ((atIndex seed21 4).2 - scale)) / scale + 1

end MeshExt
end PrimePowerAP
