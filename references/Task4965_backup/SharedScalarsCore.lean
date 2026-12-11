import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.SharedScalars30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers PrimePowerAP.HistTile
open SmallModAP.PackedPower30 SmallModAP.ScalarLayers30

private def force {α : Type} (x : ℕ) (f : ℕ → α) := if Nat.beq x 0 then f 0 else f x
private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  unfold force; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

private theorem width_le30 {q : ℕ} (hm : SmallModAP.Good q) : SmallModAP.width q ≤ 26 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem base_total30 (q : ℕ) : (∑ j ∈ range ((SP30 q 1).natDegree + 1), (SP30 q 1).coeff j) ≤ bound + 1 := by
  rw [SP30]; exact PackedPower.base_total (SmallModAP.refMod q)

noncomputable def scalarInput30 {q r0 : ℕ} (base : ScalarLayers.Input r0) : ℕ :=
  trim 64 (SmallModAP.span q 1) (∑ c ∈ range (Cyclic.size r0), base.data 64 c)

set_option maxRecDepth 131072 in
noncomputable def initial30 {q r0 : ℕ} (hm : SmallModAP.Good q) (hr0 : HistBank.Good r0)
    (hsp : PackedPower.SP r0 1 = SP30 q 1)
    (base : ScalarLayers.Input r0) (x : ℕ)
    (eqn : x = scalarInput30 (q := q) base)
    (ok : fitsTest (SmallModAP.width q) (SmallModAP.span q 1) x = true) : Scalar30 q 1 := by
  have hval : (∑ c ∈ range (Cyclic.size r0), base.data 64 c) = (SP30 q 1).eval (2 ^ 64) := by
    rw [← hsp, PackedPower.scalar_eq_classes hr0, eval_finsetSum]
    apply sum_congr rfl
    intro c hc
    have h64 : 64 ≤ 8 * r0 := by rcases hr0 with rfl | rfl | rfl | rfl <;> decide
    exact base.sound _ (by decide) h64 c (mem_range.mp hc)
  have exactV : Exact 64 (SmallModAP.span q 1) (SP30 q 1) x := by
    rw [eqn, scalarInput30, hval, trim_eq]; rfl
  have wide : Fits 64 (SmallModAP.span q 1) (SP30 q 1).coeff := by
    intro i _
    have part := single_le_sum (fun j _ => Nat.zero_le ((SP30 q 1).coeff j)) (mem_range.mpr (Nat.lt_succ_self i))
    exact ((part.trans (sum_coeff_le _ _)).trans (base_total30 q)).trans_lt (by norm_num [PrimePowerAP.HistTile.bound])
  rw [exact_pack exactV wide] at ok
  exact ⟨x, exactV, of_fits ((width_le30 hm).trans (by decide)) _ wide ok⟩

def nextValue30 (q k first prev : ℕ) :=
  let n := SmallModAP.span q (k + 1)
  mulLow (32 * n) (trim 64 n prev) (trim 64 n first)

private theorem nextValue30_eq (q k first prev : ℕ) :
    nextValue30 q k first prev = trim 64 (SmallModAP.span q (k + 1))
      (trim 64 (SmallModAP.span q (k + 1)) prev * trim 64 (SmallModAP.span q (k + 1)) first) := by
  let n := SmallModAP.span q (k + 1)
  change mulLow (32 * n) (trim 64 n prev) (trim 64 n first) = trim 64 n (trim 64 n prev * trim 64 n first)
  rw [mulLow_eq, trim_eq 64 n (trim 64 n prev * trim 64 n first)]
  rw [← pow_mul, show 2 * (32 * n) = 64 * n by ring]

set_option maxRecDepth 131072 in
noncomputable def next30 {q k : ℕ} (hm : SmallModAP.Good q) (first : Scalar30 q 1) (prev : Scalar30 q k)
    (x : ℕ) (eqn : x = nextValue30 q k first.data prev.data)
    (ok : fitsTest (SmallModAP.width q) (SmallModAP.span q (k + 1)) x = true) : Scalar30 q (k + 1) :=
  let n := SmallModAP.span q (k + 1)
  have hp := ScalarLayers.smaller prev.correct (span30_le (Nat.le_succ k))
  have hb := ScalarLayers.smaller first.correct (span30_le (Nat.succ_le_succ (Nat.zero_le k)))
  have mul := hp.mul hb
  have exactV : Exact 64 n (SP30 q (k + 1)) x := by
    rw [eqn, nextValue30_eq, trim_eq]
    change Nat.mod _ _ = Nat.mod _ _
    unfold SP30
    rw [PackedPower.scalar_add (SmallModAP.refMod q) k 1, eval_mul]
    exact mul
  have wide : Fits 64 n (SP30 q (k + 1)).coeff := by
    intro i hi
    unfold SP30
    rw [PackedPower.scalar_add (SmallModAP.refMod q) k 1]
    have h := product_coeff_le (SP30 q k) (SP30 q 1) (hi.trans_le (span30_le (Nat.le_succ k)))
      (fun j hj => (prev.fits j hj).le)
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (width_le30 hm)) (base_total30 q))).trans_lt
      (by norm_num [PrimePowerAP.HistTile.bound] : 2 ^ 26 * (bound + 1) < 2 ^ 64)
  ⟨x, exactV, of_fits ((width_le30 hm).trans (by decide)) _ wide (exact_pack exactV wide ▸ ok)⟩

def checks30 (q first : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | k, r + 1, prev =>
    force (nextValue30 q k first prev) fun v =>
      fitsTest (SmallModAP.width q) (SmallModAP.span q (k + 1)) v && checks30 q first (k + 1) r v

theorem available30 {q : ℕ} (hm : SmallModAP.Good q) (first : Scalar30 q 1) (r k : ℕ)
    (prev : Scalar30 q k) (ok : checks30 q first.data k r prev.data = true) :
    ∀ j ≤ r, Nonempty (Scalar30 q (k + j)) := by
  induction r generalizing k with
  | zero =>
    intro j hj
    have e : j = 0 := by omega
    rw [e, Nat.add_zero]; exact ⟨prev⟩
  | succ r ih =>
    rw [checks30, force_eq, Bool.and_eq_true_iff] at ok
    let v := nextValue30 q k first.data prev.data
    have step : Scalar30 q (k + 1) := next30 hm first prev v rfl ok.1
    intro j hj
    cases j with
    | zero => exact ⟨prev⟩
    | succ m =>
      have h := ih (k + 1) (next30 hm first prev v rfl ok.1) (by change checks30 q first.data (k + 1) r v = true; exact ok.2) m (by omega)
      rwa [show k + 1 + m = k + (m + 1) by omega] at h

noncomputable def atOrder30 {q : ℕ} (hm : SmallModAP.Good q) (first : Scalar30 q 1)
    (ok : checks30 q first.data 1 6 first.data = true) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 7) :
    Scalar30 q k := by
  have h := available30 hm first 6 1 first ok (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at h
  exact Classical.choice h


end SmallModAP.SharedScalars30
