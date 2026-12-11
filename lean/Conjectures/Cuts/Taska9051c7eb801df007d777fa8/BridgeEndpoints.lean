import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Parameters
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Slabs

namespace SmallModAP

private theorem node_eq_ref11 (i : ℕ) : node 11 i = PrimePowerAP.Mesh.node 9 i := by simp only [node]
private theorem node_eq_ref13 (i : ℕ) : node 13 i = PrimePowerAP.Mesh.node 9 i := by simp only [node]
private theorem node_eq_ref17 (i : ℕ) : node 17 i = PrimePowerAP.Mesh.node 9 i := by simp only [node]
private theorem node_eq_ref19 (i : ℕ) : node 19 i = PrimePowerAP.Mesh.node 25 i := by simp only [node]
private theorem node_eq_ref23 (i : ℕ) : node 23 i = PrimePowerAP.Mesh.node 25 i := by simp only [node]
private theorem node_eq_ref29 (i : ℕ) : node 29 i = PrimePowerAP.Mesh.node 25 i := by simp only [node]
private theorem node_eq_ref31 (i : ℕ) : node 31 i = PrimePowerAP.Mesh.node 49 i := by simp [node]
private theorem node_eq_ref37 (i : ℕ) : node 37 i = PrimePowerAP.Mesh.node 49 i := by simp [node]
private theorem node_eq_ref41 (i : ℕ) : node 41 i = PrimePowerAP.Mesh.node 49 i := by simp [node]

theorem node_eq_ref {q i : ℕ} (hm : Good q) :
    node q i = PrimePowerAP.Mesh.node (refMod q) i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show refMod 11 = 9 by decide]; exact node_eq_ref11 i
  · rw [show refMod 13 = 9 by decide]; exact node_eq_ref13 i
  · rw [show refMod 17 = 9 by decide]; exact node_eq_ref17 i
  · rw [show refMod 19 = 25 by decide]; exact node_eq_ref19 i
  · rw [show refMod 23 = 25 by decide]; exact node_eq_ref23 i
  · rw [show refMod 29 = 25 by decide]; exact node_eq_ref29 i
  · rw [show refMod 31 = 49 by decide]; exact node_eq_ref31 i
  · rw [show refMod 37 = 49 by decide]; exact node_eq_ref37 i
  · rw [show refMod 41 = 49 by decide]; exact node_eq_ref41 i

theorem node_zero_le {q : ℕ} (hm : Good q) : node q 0 ≤ 1000000000000 := by
  rw [node_eq_ref hm]
  exact (PrimePowerAP.Mesh.endpoints (refGood hm)).1

private theorem exp_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  linarith only [h]

private theorem exp_sq_step {a b : ℕ} {t : ℝ} (h : b * 10000000 ≤ a * a)
    (ha : ((a : ℕ) : ℝ) / 10000000 ≤ Real.exp t) :
    ((b : ℕ) : ℝ) / 10000000 ≤ Real.exp (2 * t) := by
  have hS : (0 : ℝ) < 10000000 := by norm_num
  have h1 : ((b : ℕ) : ℝ) / 10000000 ≤ (((a : ℕ) : ℝ) / 10000000) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hS (by positivity), sq, sq]
    have h' : ((b : ℕ) : ℝ) * 10000000 ≤ ((a : ℕ) : ℝ) * ((a : ℕ) : ℝ) := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' hS.le]
  have h2 : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
    rw [sq, ← Real.exp_add, two_mul]
  exact h1.trans ((pow_le_pow_left₀ (by positivity) ha 2).trans h2.le)

private theorem exp_lb_chain (j R thr p0 p1 p2 p3 p4 p5 p6 p7 : ℕ)
    (hR : 0 < R)
    (h0 : 24 * p0 * (256 * R) ^ 4 ≤
      10000000 * (24 * (256 * R) ^ 4 + 24 * j * (256 * R) ^ 3 + 12 * j ^ 2 * (256 * R) ^ 2 +
        4 * j ^ 3 * (256 * R) + j ^ 4))
    (h1 : p1 * 10000000 ≤ p0 * p0)
    (h2 : p2 * 10000000 ≤ p1 * p1)
    (h3 : p3 * 10000000 ≤ p2 * p2)
    (h4 : p4 * 10000000 ≤ p3 * p3)
    (h5 : p5 * 10000000 ≤ p4 * p4)
    (h6 : p6 * 10000000 ≤ p5 * p5)
    (h7 : p7 * 10000000 ≤ p6 * p6)
    (h8 : thr * 10000000 * 10000000 ≤ p7 * p7) :
    ((thr : ℕ) : ℝ) ≤ Real.exp (((j : ℕ) : ℝ) / ((R : ℕ) : ℝ)) := by
  let D : ℝ := 256 * ((R : ℕ) : ℝ)
  have hR' : (0 : ℝ) < (R : ℕ) := Nat.cast_pos.mpr hR
  have hD : 0 < D := by dsimp [D]; positivity
  let x : ℝ := ((j : ℕ) : ℝ) / D
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp0 : ((p0 : ℕ) : ℝ) / 10000000 ≤ Real.exp x := by
    have ht : ((p0 : ℕ) : ℝ) / 10000000 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      have h0' : 24 * ((p0 : ℕ) : ℝ) * D ^ 4 ≤
          10000000 * (24 * D ^ 4 + 24 * ((j : ℕ) : ℝ) * D ^ 3 + 12 * ((j : ℕ) : ℝ) ^ 2 * D ^ 2 +
            4 * ((j : ℕ) : ℝ) ^ 3 * D + ((j : ℕ) : ℝ) ^ 4) := by
        dsimp [D]; exact_mod_cast h0
      have hden : 0 < 10000000 * (24 * D ^ 4) := by positivity
      apply (le_of_mul_le_mul_right · hden)
      have heq1 : ((p0 : ℕ) : ℝ) / 10000000 * (10000000 * (24 * D ^ 4)) = 24 * ((p0 : ℕ) : ℝ) * D ^ 4 := by
        ring
      have heq2 : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * (10000000 * (24 * D ^ 4)) =
          10000000 * (24 * D ^ 4 + 24 * ((j : ℕ) : ℝ) * D ^ 3 + 12 * ((j : ℕ) : ℝ) ^ 2 * D ^ 2 +
            4 * ((j : ℕ) : ℝ) ^ 3 * D + ((j : ℕ) : ℝ) ^ 4) := by
        have hD' : D ≠ 0 := hD.ne'
        dsimp [x]; field_simp; ring
      linarith only [h0', heq1, heq2]
    exact ht.trans (exp_taylor4 hx)
  have hp1 := exp_sq_step h1 hp0
  have hp2 := exp_sq_step h2 hp1
  have hp3 := exp_sq_step h3 hp2
  have hp4 := exp_sq_step h4 hp3
  have hp5 := exp_sq_step h5 hp4
  have hp6 := exp_sq_step h6 hp5
  have hp7 := exp_sq_step h7 hp6
  have h8' : ((thr : ℕ) : ℝ) ≤ (((p7 : ℕ) : ℝ) / 10000000) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), sq, sq]
    have h8r : ((thr : ℕ) : ℝ) * 10000000 * 10000000 ≤ ((p7 : ℕ) : ℝ) * ((p7 : ℕ) : ℝ) := by
      exact_mod_cast h8
    linarith only [h8r]
  have hfin : (Real.exp (2 * (2 * (2 * (2 * (2 * (2 * (2 * x)))))))) ^ 2 =
      Real.exp (((j : ℕ) : ℝ) / ((R : ℕ) : ℝ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * x)))))) +
        2 * (2 * (2 * (2 * (2 * (2 * (2 * x)))))) = 256 * x := by ring
    rw [harg]
    dsimp [x, D]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (256 : ℝ) ≠ 0)]
  exact h8'.trans ((pow_le_pow_left₀ (by positivity) hp7 2).trans hfin.le)

private theorem ideal_ge_11 :
    ((9290000000000 : ℕ) : ℝ) ≤ Real.exp (((15655252 : ℕ) : ℝ) / ((524288 : ℕ) : ℝ)) :=
  exp_lb_chain 15655252 524288 9290000000000
    11237154 12627363 15945029 25424394 64639981 417832714 17458417688 30479634816867
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_17 :
    ((9310000000000 : ℕ) : ℝ) ≤ Real.exp (((15656532 : ℕ) : ℝ) / ((524288 : ℕ) : ℝ)) :=
  exp_lb_chain 15656532 524288 9310000000000
    11237261 12627603 15945635 25426327 64649810 417959793 17469038856 30516731855243
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_19 :
    ((9320000000000 : ℕ) : ℝ) ≤ Real.exp (((7828522 : ℕ) : ℝ) / ((262144 : ℕ) : ℝ)) :=
  exp_lb_chain 7828522 262144 9320000000000
    11237304 12627700 15945880 25427108 64653782 418011152 17473332319 30531734233020
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_23 :
    ((9340000000000 : ℕ) : ℝ) ≤ Real.exp (((7829034 : ℕ) : ℝ) / ((262144 : ℕ) : ℝ)) :=
  exp_lb_chain 7829034 262144 9340000000000
    11237390 12627893 15946368 25428665 64661700 418113544 17481893567 30561660268791
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_29 :
    ((9350000000000 : ℕ) : ℝ) ≤ Real.exp (((7829546 : ℕ) : ℝ) / ((262144 : ℕ) : ℝ)) :=
  exp_lb_chain 7829546 262144 9350000000000
    11237475 12628084 15946850 25430202 64669517 418214642 17490348678 30591229687801
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_31 :
    ((9350000000000 : ℕ) : ℝ) ≤ Real.exp (((3914773 : ℕ) : ℝ) / ((131072 : ℕ) : ℝ)) :=
  exp_lb_chain 3914773 131072 9350000000000
    11237475 12628084 15946850 25430202 64669517 418214642 17490348678 30591229687801
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ideal_ge_37 :
    ((9360000000000 : ℕ) : ℝ) ≤ Real.exp (((3915029 : ℕ) : ℝ) / ((131072 : ℕ) : ℝ)) :=
  exp_lb_chain 3915029 131072 9360000000000
    11237561 12628277 15947337 25431755 64677416 418316814 17498895687 30621135026450
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem threshold_le_ideal {q : ℕ} (hm : Good q) :
    threshold q ≤ PrimePowerAP.TileEdges.ideal (PrimePowerAP.Mesh.rate (refMod q))
      (PrimePowerAP.Mesh.nodeBin (refMod q) (cellCount q)) := by
  have hr : (threshold q : ℝ) ≤
      Real.exp ((PrimePowerAP.Mesh.nodeBin (refMod q) (cellCount q) : ℝ) /
        ((PrimePowerAP.Mesh.rate (refMod q) : ℕ) : ℝ)) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 11) (cellCount 11) = 15655252 ∧
          (PrimePowerAP.Mesh.rate (refMod 11) : ℕ) = 524288 ∧ threshold 11 = 9290000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_11
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 13) (cellCount 13) = 15655252 ∧
          (PrimePowerAP.Mesh.rate (refMod 13) : ℕ) = 524288 ∧ threshold 13 = 9290000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_11
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 17) (cellCount 17) = 15656532 ∧
          (PrimePowerAP.Mesh.rate (refMod 17) : ℕ) = 524288 ∧ threshold 17 = 9310000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_17
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 19) (cellCount 19) = 7828522 ∧
          (PrimePowerAP.Mesh.rate (refMod 19) : ℕ) = 262144 ∧ threshold 19 = 9320000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_19
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 23) (cellCount 23) = 7829034 ∧
          (PrimePowerAP.Mesh.rate (refMod 23) : ℕ) = 262144 ∧ threshold 23 = 9340000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_23
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 29) (cellCount 29) = 7829546 ∧
          (PrimePowerAP.Mesh.rate (refMod 29) : ℕ) = 262144 ∧ threshold 29 = 9350000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_29
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 31) (cellCount 31) = 3914773 ∧
          (PrimePowerAP.Mesh.rate (refMod 31) : ℕ) = 131072 ∧ threshold 31 = 9350000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_31
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 37) (cellCount 37) = 3915029 ∧
          (PrimePowerAP.Mesh.rate (refMod 37) : ℕ) = 131072 ∧ threshold 37 = 9360000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_37
    · have h : PrimePowerAP.Mesh.nodeBin (refMod 41) (cellCount 41) = 3914773 ∧
          (PrimePowerAP.Mesh.rate (refMod 41) : ℕ) = 131072 ∧ threshold 41 = 9350000000000 := by decide
      rw [h.1, h.2.1, h.2.2]; exact ideal_ge_31
  exact_mod_cast hr.trans (Nat.le_ceil _)

theorem threshold_le_node_top {q : ℕ} (hm : Good q)
    (pins : PrimePowerAP.TileEdges.Pins (refMod q)
      (PrimePowerAP.KnotGrid.origin (refMod q)) (cellCount q + 1)) :
    threshold q ≤ node q (cellCount q) := by
  have idx : 4 * (PrimePowerAP.KnotGrid.origin (refMod q) + cellCount q) +
      PrimePowerAP.KnotGrid.phase (refMod q) = PrimePowerAP.Mesh.nodeBin (refMod q) (cellCount q) := by
    have d : 4 * (PrimePowerAP.Mesh.startBin (refMod q) / 4) +
        Nat.mod (PrimePowerAP.Mesh.startBin (refMod q)) 4 = PrimePowerAP.Mesh.startBin (refMod q) :=
      Nat.div_add_mod _ _
    dsimp only [PrimePowerAP.KnotGrid.origin, PrimePowerAP.KnotGrid.phase, PrimePowerAP.Mesh.nodeBin]
    rw [Nat.mul_add]; omega
  have pf := pins (PrimePowerAP.KnotGrid.origin (refMod q) + cellCount q) (Nat.le_add_right _ _) (by omega)
  rw [idx] at pf
  have hnode : node q (cellCount q) =
      PrimePowerAP.TileEdges.ideal (PrimePowerAP.Mesh.rate (refMod q))
        (PrimePowerAP.Mesh.nodeBin (refMod q) (cellCount q)) := by
    rw [node_eq_ref hm, ← PrimePowerAP.KnotGrid.posNode_eq (refMod q) (cellCount q), pf.edge]
  rw [hnode]
  exact threshold_le_ideal hm

theorem good_mem_slabs {q : ℕ} (hm : Good q) : q ∈ SmallModAP.Slabs.Mods := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem thr_eq_threshold {q : ℕ} (hm : Good q) : SmallModAP.Slabs.thr q = threshold q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end SmallModAP
