import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcB
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll

namespace SmallModAP.SharedScalars30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
set_option maxRecDepth 131072
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers PrimePowerAP.HistTile
open SmallModAP.PackedPower30 SmallModAP.ScalarLayers30

private def force {α : Type} (x : ℕ) (f : ℕ → α) := if Nat.beq x 0 then f 0 else f x
private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  unfold force; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

private theorem width_le30 {q : ℕ} (hm : SmallModAP.Good q) : SmallModAP.width q ≤ 26 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private theorem sp_vanish {r0 : ℕ} (hr0 : HistBank.Good r0) {j : ℕ}
    (hj : PackedPower.baseLength r0 ≤ j) : (PackedPower.SP r0 1).coeff j = 0 := by
  rw [PackedPower.scalar_eq_classes hr0, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun c hc => PackedPower.base_vanish hr0 (mem_range.mp hc) hj

private theorem sp_eval_lt {r0 n : ℕ} (hr0 : HistBank.Good r0) (hn : PackedPower.baseLength r0 ≤ n) :
    (PackedPower.SP r0 1).eval (2 ^ 64) < (2 ^ 64) ^ n := by
  rw [PackedPower.eval_of_vanish _ _ n (fun j hj => sp_vanish hr0 (hn.trans hj))]
  have wide : Fits 64 n (PackedPower.SP r0 1).coeff := by
    intro i _
    have part := single_le_sum (fun j _ => Nat.zero_le ((PackedPower.SP r0 1).coeff j))
      (mem_range.mpr (Nat.lt_succ_self i))
    exact ((part.trans (sum_coeff_le _ _)).trans (PackedPower.base_total r0)).trans_lt
      (by norm_num [PrimePowerAP.HistTile.bound])
  have hlt := packed_lt 64 n (PackedPower.SP r0 1).coeff wide
  rw [pow_mul] at hlt
  exact hlt

/-- Zero-`whnf` reuse of `Task0ad539d` verified `Q9/Q25/Q49Family.s1` scalars,
valid for both smaller (`q=17`) and larger (`q=29, 37`) target spans since `deg(SP r0 1) < baseLength r0`. -/
noncomputable def fromPrimePower1 {q r0 : ℕ} (hr0 : HistBank.Good r0)
    (hsp : PackedPower.SP r0 1 = SP30 q 1)
    (hw : SmallModAP.width q = PackedPower.width r0)
    (hbl_old : PackedPower.baseLength r0 ≤ PackedPower.span r0 1)
    (hbl_new : PackedPower.baseLength r0 ≤ SmallModAP.span q 1)
    (s : ScalarLayers.Scalar r0 1) : Scalar30 q 1 where
  data := s.data
  correct := by
    have h1 : s.data = (PackedPower.SP r0 1).eval (2 ^ 64) := by
      have hc := s.correct
      unfold Exact at hc
      have hmod : Nat.mod ((PackedPower.SP r0 1).eval (2 ^ 64)) ((2 ^ 64) ^ PackedPower.span r0 1) =
          (PackedPower.SP r0 1).eval (2 ^ 64) :=
        Nat.mod_eq_of_lt (sp_eval_lt hr0 hbl_old)
      exact hc.trans hmod
    unfold Exact
    rw [← hsp, h1]
    have hmod2 : Nat.mod ((PackedPower.SP r0 1).eval (2 ^ 64)) ((2 ^ 64) ^ SmallModAP.span q 1) =
        (PackedPower.SP r0 1).eval (2 ^ 64) :=
      Nat.mod_eq_of_lt (sp_eval_lt hr0 hbl_new)
    exact hmod2.symm
  fits := by
    intro i hi
    rw [← hsp, hw]
    by_cases h : i < PackedPower.span r0 1
    · exact s.fits i h
    · rw [sp_vanish hr0 (by omega)]
      exact Nat.two_pow_pos _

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
    have hprev : ∀ j < SmallModAP.span q k,
        (PackedPower.SP (SmallModAP.refMod q) k).coeff j ≤ 2 ^ SmallModAP.width q := by
      intro j hj
      have hf := prev.fits j hj
      unfold SP30 at hf
      exact hf.le
    generalize SmallModAP.refMod q = r0 at hprev ⊢
    rw [PackedPower.scalar_add r0 k 1]
    have h := product_coeff_le (PackedPower.SP r0 k) (PackedPower.SP r0 1)
      (hi.trans_le (span30_le (Nat.le_succ k))) hprev
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (width_le30 hm))
      (PackedPower.base_total r0))).trans_lt
      (by norm_num [PrimePowerAP.HistTile.bound])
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
      have h := ih (k + 1) (next30 hm first prev v rfl ok.1)
        (by change checks30 q first.data (k + 1) r v = true; exact ok.2) m (by omega)
      rwa [show k + 1 + m = k + (m + 1) by omega] at h

noncomputable def atOrder30 {q : ℕ} (hm : SmallModAP.Good q) (first : Scalar30 q 1)
    (ok : checks30 q first.data 1 6 first.data = true) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 7) :
    Scalar30 q k := by
  have h := available30 hm first 6 1 first ok (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at h
  exact Classical.choice h

/-! ### Reference 9 (rate 2^19): max cellCount = 292480 at q = 17 (reuses Q9Family.s1) -/
noncomputable def s17_1 : Scalar30 17 1 :=
  fromPrimePower1 (by decide) rfl (by decide) (by decide) (by decide) Q9Family.s1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard17 : {_u : PUnit // checks30 17 s17_1.data 1 6 s17_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref17 : (m : Fin 7) → Scalar30 17 (m.val + 1)
  | ⟨0, _⟩ => s17_1
  | ⟨1, _⟩ => atOrder30 (by decide) s17_1 guard17.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s17_1 guard17.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s17_1 guard17.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s17_1 guard17.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s17_1 guard17.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s17_1 guard17.property 7 (by decide) (by decide)

/-! ### Reference 25 (rate 2^18): max cellCount = 146560 at q = 29 (reuses Q25Family.s1) -/
noncomputable def s29_1 : Scalar30 29 1 :=
  fromPrimePower1 (by decide) rfl (by decide) (by decide) (by decide) Q25Family.s1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard29 : {_u : PUnit // checks30 29 s29_1.data 1 6 s29_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref29 : (m : Fin 7) → Scalar30 29 (m.val + 1)
  | ⟨0, _⟩ => s29_1
  | ⟨1, _⟩ => atOrder30 (by decide) s29_1 guard29.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s29_1 guard29.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s29_1 guard29.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s29_1 guard29.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s29_1 guard29.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s29_1 guard29.property 7 (by decide) (by decide)

/-! ### Reference 49 (rate 2^17): max cellCount = 73344 at q = 37 (reuses Q49Family.s1) -/
noncomputable def s37_1 : Scalar30 37 1 :=
  fromPrimePower1 (by decide) rfl (by decide) (by decide) (by decide) Q49Family.s1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard37 : {_u : PUnit // checks30 37 s37_1.data 1 6 s37_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref37 : (m : Fin 7) → Scalar30 37 (m.val + 1)
  | ⟨0, _⟩ => s37_1
  | ⟨1, _⟩ => atOrder30 (by decide) s37_1 guard37.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s37_1 guard37.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s37_1 guard37.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s37_1 guard37.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s37_1 guard37.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s37_1 guard37.property 7 (by decide) (by decide)

noncomputable def scalarOf {q : ℕ} (hm : SmallModAP.Good q) (m : Fin 7) : Scalar30 q (m.val + 1) :=
  if h9 : SmallModAP.refMod q = 9 then
    trimScalar30 (q0 := 17) hm (by decide) (by simpa [SmallModAP.refMod] using h9)
      (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h9 <;> decide)
      (ref17 m)
  else if h25 : SmallModAP.refMod q = 25 then
    trimScalar30 (q0 := 29) hm (by decide) (by simpa [SmallModAP.refMod] using h25)
      (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h25 <;> decide)
      (ref29 m)
  else
    have h49 : SmallModAP.refMod q = 49 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h9 h25 ⊢
    trimScalar30 (q0 := 37) hm (by decide) (by simpa [SmallModAP.refMod] using h49)
      (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h49 <;> decide)
      (ref37 m)

end SmallModAP.SharedScalars30
