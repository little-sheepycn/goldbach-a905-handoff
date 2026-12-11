import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Parameters
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins19A
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins19B
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins18
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins17

-- ============================================================================
-- 4. SharedPins (covering max cellCount for rate 2^19, 2^18, 2^17)
-- ============================================================================
namespace SmallModAP.SharedPins
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.Registers PrimePowerAP.GridTree PrimePowerAP.Thresholds PrimePowerAP.RangeEnvelope

private theorem sep_base9 : scale * (Mesh.rate 9 : ℕ) ≤ (atIndex (Mesh.seed 9) (Mesh.startBin 9)).1 := by
  rw [← quick_eq]; decide +kernel
private theorem sep_base25 : scale * (Mesh.rate 25 : ℕ) ≤ (atIndex (Mesh.seed 25) (Mesh.startBin 25)).1 := by
  rw [← quick_eq]; decide +kernel
private theorem sep_base27 : scale * (Mesh.rate 27 : ℕ) ≤ (atIndex (Mesh.seed 27) (Mesh.startBin 27)).1 := by
  rw [← quick_eq]; decide +kernel
private theorem sep_base49 : scale * (Mesh.rate 49 : ℕ) ≤ (atIndex (Mesh.seed 49) (Mesh.startBin 49)).1 := by
  rw [← quick_eq]; decide +kernel

private theorem separated2 {r j : ℕ} (hm : PrimePowerAP.HistBank.Good r) (hj : Mesh.startBin r ≤ j) :
    ideal (Mesh.rate r) j < ideal (Mesh.rate r) (j + 1) := by
  let R := Mesh.rate r
  let Y := Real.exp ((j : ℝ) / (R : ℕ))
  have rp : (0 : ℝ) < (R : ℕ) := Nat.cast_pos.mpr R.2
  have base : scale * (R : ℕ) ≤ (atIndex (Mesh.seed r) (Mesh.startBin r)).1 := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact sep_base9
    · exact sep_base25
    · exact sep_base27
    · exact sep_base49
  have cover := (atIndex_covers (Mesh.seed_ok hm) (Mesh.startBin r)).1
  have lb : (R : ℕ) ≤ Real.exp ((Mesh.startBin r : ℝ) / (R : ℕ)) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < scale by norm_num)
    exact (show (scale : ℝ) * (R : ℕ) ≤ (atIndex (Mesh.seed r) (Mesh.startBin r)).1 by exact_mod_cast base).trans cover
  have rise : ((R : ℕ) : ℝ) ≤ Y := lb.trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) rp.le))
  have t : (1 : ℝ) ≤ Y / (R : ℕ) := (one_le_div₀ rp).mpr rise
  have st := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / ((R : ℕ) : ℝ))) (show 0 ≤ Y from (Real.exp_pos _).le)
  have ex : Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ)) = Y * Real.exp (1 / ((R : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
  have gap : Y + 1 ≤ Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ)) := by
    rw [ex]; calc
      _ ≤ Y + Y / (R : ℕ) := by linarith only [t]
      _ = Y * (1 / ((R : ℕ) : ℝ) + 1) := by ring
      _ ≤ _ := st
  exact_mod_cast ((Nat.ceil_lt_add_one (show 0 ≤ Y from (Real.exp_pos _).le)).trans_le
    (gap.trans (Nat.le_ceil _)) : (⌈Y⌉₊ : ℝ) < ⌈Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ))⌉₊)

private theorem exact_facts2 {r j : ℕ} (hm : PrimePowerAP.HistBank.Good r) (hj : Mesh.startBin r ≤ j)
    (a : exactEdge (atIndex (Mesh.seed r) j) = true) (b : exactEdge (atIndex (Mesh.seed r) (j + 1)) = true) :
    EdgeFacts r j := by
  have e : endAt r j = ideal (Mesh.rate r) j := by rw [endAt, quick_eq]; exact terminal hm a
  have sep : up (atIndex (Mesh.seed r) j).1 < up (atIndex (Mesh.seed r) (j + 1)).1 := by
    rw [terminal hm a, terminal hm b]; exact separated2 hm hj
  have pos : 0 < endAt r j := by rw [e]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have pinOk : pin r (endAt r j) j = true := by
    simp only [pin, endAt, quick_eq, a, b, Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true_iff, le_refl, and_true, true_and]
    exact sep
  exact ⟨e, pin_sound hm pos pinOk, pinOk⟩

theorem pins_of_tiles {r N : ℕ} (hm : PrimePowerAP.HistBank.Good r)
    (maxJ : Mesh.nodeBin r N + 1 < 2 ^ (TileEdges.depth r))
    (tiles : Tiles r (firstTile r) ((Mesh.nodeBin r N + 1) / 256 + 1 - firstTile r)) :
    Pins r (KnotGrid.origin r) (N + 1) := by
  have edge {j : ℕ} (lo : Mesh.startBin r ≤ j) (hi : j ≤ Mesh.nodeBin r N + 1) :
      exactEdge (atIndex (Mesh.seed r) j) = true := by
    have mid := tiles (j / 256) (by dsimp only [firstTile]; omega) (by dsimp only [firstTile]; omega)
    have e : 256 * (j / 256) + Nat.mod j 256 = j := Nat.div_add_mod ..
    have result := buffered_exact (i := Nat.mod j 256) hm (Nat.mod_lt j (by decide : 0 < 256)) (by rw [e]; omega) mid
    rwa [e] at result
  intro v lo hi
  let i := v - KnotGrid.origin r
  have dom : i ≤ N := by dsimp [i]; omega
  have vEq : v = KnotGrid.origin r + i := by dsimp [i]; omega
  have idx : 4 * (KnotGrid.origin r + i) + KnotGrid.phase r = Mesh.nodeBin r i := by
    have d : 4 * (Mesh.startBin r / 4) + Nat.mod (Mesh.startBin r) 4 = Mesh.startBin r := Nat.div_add_mod _ _
    dsimp only [KnotGrid.origin, KnotGrid.phase, Mesh.nodeBin]
    rw [Nat.mul_add]; omega
  rw [vEq, idx]
  have a : Mesh.startBin r ≤ Mesh.nodeBin r i := Nat.le_add_right ..
  have b : Mesh.nodeBin r i ≤ Mesh.nodeBin r N := by unfold Mesh.nodeBin; omega
  exact exact_facts2 hm a (edge a (by omega)) (edge (by omega) (by omega))

theorem pins_extend {r M N : ℕ} (hm : PrimePowerAP.HistBank.Good r)
    (base : Pins r (KnotGrid.origin r) (M + 1))
    (maxJ : Mesh.nodeBin r N + 1 < 2 ^ (TileEdges.depth r))
    (tStart : ℕ) (htStart : 256 * tStart ≤ Mesh.nodeBin r M)
    (tiles : Tiles r tStart ((Mesh.nodeBin r N + 1) / 256 + 1 - tStart)) :
    Pins r (KnotGrid.origin r) (N + 1) := by
  have edge {j : ℕ} (lo : Mesh.nodeBin r M ≤ j) (hi : j ≤ Mesh.nodeBin r N + 1) :
      exactEdge (atIndex (Mesh.seed r) j) = true := by
    have mid := tiles (j / 256) (by omega) (by omega)
    have e : 256 * (j / 256) + Nat.mod j 256 = j := Nat.div_add_mod ..
    have result := buffered_exact (i := Nat.mod j 256) hm (Nat.mod_lt j (by decide : 0 < 256)) (by rw [e]; omega) mid
    rwa [e] at result
  intro v lo hi
  by_cases hM : v < KnotGrid.origin r + (M + 1)
  · exact base v lo hM
  · let i := v - KnotGrid.origin r
    have domM : M ≤ i := by dsimp [i]; omega
    have dom : i ≤ N := by dsimp [i]; omega
    have vEq : v = KnotGrid.origin r + i := by dsimp [i]; omega
    have idx : 4 * (KnotGrid.origin r + i) + KnotGrid.phase r = Mesh.nodeBin r i := by
      have d : 4 * (Mesh.startBin r / 4) + Nat.mod (Mesh.startBin r) 4 = Mesh.startBin r := Nat.div_add_mod _ _
      dsimp only [KnotGrid.origin, KnotGrid.phase, Mesh.nodeBin]
      rw [Nat.mul_add]; omega
    rw [vEq, idx]
    have a : Mesh.startBin r ≤ Mesh.nodeBin r i := Nat.le_add_right ..
    have aM : Mesh.nodeBin r M ≤ Mesh.nodeBin r i := by unfold Mesh.nodeBin; omega
    have b : Mesh.nodeBin r i ≤ Mesh.nodeBin r N := by unfold Mesh.nodeBin; omega
    exact exact_facts2 hm a (edge aM (by omega)) (edge (by omega) (by omega))

theorem pins_mono {r orig N M : ℕ} (h : Pins r orig (M + 1)) (hle : N ≤ M) :
    Pins r orig (N + 1) :=
  fun v lo hi => h v lo (by omega)


theorem pins19 : Pins 9 (KnotGrid.origin 9) (292480 + 1) :=
  pins_of_tiles (r := 9) (N := 292480) (by decide) (by decide) (tileJoin tiles19A tiles19B)

theorem pins18 : Pins 25 (KnotGrid.origin 25) (146560 + 1) :=
  pins_of_tiles (r := 25) (N := 146560) (by decide) (by decide) tiles18

theorem pins17 : Pins 49 (KnotGrid.origin 49) (73344 + 1) :=
  pins_of_tiles (r := 49) (N := 73344) (by decide) (by decide) tiles17

set_option maxRecDepth 32768 in
theorem pinsOf {q : ℕ} (hm : SmallModAP.Good q) :
    Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins17 (by decide)
  · exact pins_mono pins17 (by decide)
  · exact pins_mono pins17 (by decide)

end SmallModAP.SharedPins
