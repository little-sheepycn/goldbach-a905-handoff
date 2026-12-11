import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FourPole
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.FourPoleEven
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Parameters

namespace SmallModAP.FourPole30

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole

def primeAvgHiEven1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let tot := ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      let c := (divOut p 7 d).totient - 2
      let s := ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1))
      c * logHi p * s
    else 0
  ceilDiv tot (ph * 10 ^ 6)

def checkSlabEven (xl xr d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3361 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHiEven1e6 d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50150000 + 7 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 2 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    Z_tot + extra + smooth ≤ target)

def slabs30 : ℕ → List (ℕ × ℕ)
  | 3 => [(10550000000000, 10750000000000),
      (10750000000000, 12374000000000),
      (12374000000000, 36022000000000),
      (36022000000000, 110000000000000)]
  | 4 => [(11130000000000, 11298000000000),
      (11298000000000, 12656000000000),
      (12656000000000, 30201000000000),
      (30201000000000, 110000000000000)]
  | 5 => [(9550000000000, 9737000000000),
      (9737000000000, 11195000000000),
      (11195000000000, 31018000000000),
      (31018000000000, 110000000000000)]
  | 7 => [(9360000000000, 9538000000000),
      (9538000000000, 10909000000000),
      (10909000000000, 28819000000000),
      (28819000000000, 110000000000000)]
  | 8 => [(10210000000000, 10368000000000),
      (10368000000000, 11598000000000),
      (11598000000000, 26550000000000),
      (26550000000000, 110000000000000)]
  | 11 => [(9310000000000, 9499000000000),
      (9499000000000, 10956000000000),
      (10956000000000, 30653000000000),
      (30653000000000, 110000000000000)]
  | 12 => [(9680000000000, 9871000000000),
      (9871000000000, 11367000000000),
      (11367000000000, 31963000000000),
      (31963000000000, 110000000000000)]
  | 13 => [(9310000000000, 9459000000000),
      (9459000000000, 10587000000000),
      (10587000000000, 23769000000000),
      (23769000000000, 110000000000000)]
  | 16 => [(9860000000000, 10033000000000),
      (10033000000000, 11371000000000),
      (11371000000000, 28325000000000),
      (28325000000000, 110000000000000)]
  | 17 => [(9330000000000, 9477000000000),
      (9477000000000, 10588000000000),
      (10588000000000, 23453000000000),
      (23453000000000, 110000000000000)]
  | 19 => [(9340000000000, 9490000000000),
      (9490000000000, 10624000000000),
      (10624000000000, 23881000000000),
      (23881000000000, 110000000000000)]
  | 20 => [(9370000000000, 9553000000000),
      (9553000000000, 10968000000000),
      (10968000000000, 29834000000000),
      (29834000000000, 110000000000000)]
  | 23 => [(9360000000000, 9539000000000),
      (9539000000000, 10910000000000),
      (10910000000000, 28668000000000),
      (28668000000000, 110000000000000)]
  | 24 => [(9460000000000, 9604000000000),
      (9604000000000, 10699000000000),
      (10699000000000, 23351000000000),
      (23351000000000, 110000000000000)]
  | 28 => [(9370000000000, 9559000000000),
      (9559000000000, 11022000000000),
      (11022000000000, 30920000000000),
      (30920000000000, 110000000000000)]
  | 29 => [(9370000000000, 9527000000000),
      (9527000000000, 10717000000000),
      (10717000000000, 24941000000000),
      (24941000000000, 110000000000000)]
  | _ => []

set_option maxHeartbeats 0 in
theorem slabs30_checked :
    ∀ q ∈ [3, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20, 23, 24, 28, 29], ∀ s ∈ slabs30 q,
      9000000000000 ≤ s.1 ∧ checkSlabEven s.1 s.2 q = true := by decide +kernel

noncomputable section
open scoped Classical

theorem slabs30_cover {q n : ℕ} (hq : SmallModAP.Good q)
    (h : SmallModAP.threshold q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabs30 q, s.1 ≤ n ∧ n ≤ s.2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 10550000000000 ≤ n at h
    by_cases u0 : n ≤ 10750000000000
    · exact ⟨(10550000000000, 10750000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 12374000000000
    · exact ⟨(10750000000000, 12374000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 36022000000000
    · exact ⟨(12374000000000, 36022000000000), by decide, by omega, by omega⟩
    exact ⟨(36022000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11130000000000 ≤ n at h
    by_cases u0 : n ≤ 11298000000000
    · exact ⟨(11130000000000, 11298000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 12656000000000
    · exact ⟨(11298000000000, 12656000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 30201000000000
    · exact ⟨(12656000000000, 30201000000000), by decide, by omega, by omega⟩
    exact ⟨(30201000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9550000000000 ≤ n at h
    by_cases u0 : n ≤ 9737000000000
    · exact ⟨(9550000000000, 9737000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11195000000000
    · exact ⟨(9737000000000, 11195000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 31018000000000
    · exact ⟨(11195000000000, 31018000000000), by decide, by omega, by omega⟩
    exact ⟨(31018000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9360000000000 ≤ n at h
    by_cases u0 : n ≤ 9538000000000
    · exact ⟨(9360000000000, 9538000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10909000000000
    · exact ⟨(9538000000000, 10909000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 28819000000000
    · exact ⟨(10909000000000, 28819000000000), by decide, by omega, by omega⟩
    exact ⟨(28819000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 10210000000000 ≤ n at h
    by_cases u0 : n ≤ 10368000000000
    · exact ⟨(10210000000000, 10368000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11598000000000
    · exact ⟨(10368000000000, 11598000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 26550000000000
    · exact ⟨(11598000000000, 26550000000000), by decide, by omega, by omega⟩
    exact ⟨(26550000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9310000000000 ≤ n at h
    by_cases u0 : n ≤ 9499000000000
    · exact ⟨(9310000000000, 9499000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10956000000000
    · exact ⟨(9499000000000, 10956000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 30653000000000
    · exact ⟨(10956000000000, 30653000000000), by decide, by omega, by omega⟩
    exact ⟨(30653000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9680000000000 ≤ n at h
    by_cases u0 : n ≤ 9871000000000
    · exact ⟨(9680000000000, 9871000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11367000000000
    · exact ⟨(9871000000000, 11367000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 31963000000000
    · exact ⟨(11367000000000, 31963000000000), by decide, by omega, by omega⟩
    exact ⟨(31963000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9310000000000 ≤ n at h
    by_cases u0 : n ≤ 9459000000000
    · exact ⟨(9310000000000, 9459000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10587000000000
    · exact ⟨(9459000000000, 10587000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 23769000000000
    · exact ⟨(10587000000000, 23769000000000), by decide, by omega, by omega⟩
    exact ⟨(23769000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9860000000000 ≤ n at h
    by_cases u0 : n ≤ 10033000000000
    · exact ⟨(9860000000000, 10033000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11371000000000
    · exact ⟨(10033000000000, 11371000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 28325000000000
    · exact ⟨(11371000000000, 28325000000000), by decide, by omega, by omega⟩
    exact ⟨(28325000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9330000000000 ≤ n at h
    by_cases u0 : n ≤ 9477000000000
    · exact ⟨(9330000000000, 9477000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10588000000000
    · exact ⟨(9477000000000, 10588000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 23453000000000
    · exact ⟨(10588000000000, 23453000000000), by decide, by omega, by omega⟩
    exact ⟨(23453000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9340000000000 ≤ n at h
    by_cases u0 : n ≤ 9490000000000
    · exact ⟨(9340000000000, 9490000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10624000000000
    · exact ⟨(9490000000000, 10624000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 23881000000000
    · exact ⟨(10624000000000, 23881000000000), by decide, by omega, by omega⟩
    exact ⟨(23881000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9370000000000 ≤ n at h
    by_cases u0 : n ≤ 9553000000000
    · exact ⟨(9370000000000, 9553000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10968000000000
    · exact ⟨(9553000000000, 10968000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 29834000000000
    · exact ⟨(10968000000000, 29834000000000), by decide, by omega, by omega⟩
    exact ⟨(29834000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9360000000000 ≤ n at h
    by_cases u0 : n ≤ 9539000000000
    · exact ⟨(9360000000000, 9539000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10910000000000
    · exact ⟨(9539000000000, 10910000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 28668000000000
    · exact ⟨(10910000000000, 28668000000000), by decide, by omega, by omega⟩
    exact ⟨(28668000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9460000000000 ≤ n at h
    by_cases u0 : n ≤ 9604000000000
    · exact ⟨(9460000000000, 9604000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10699000000000
    · exact ⟨(9604000000000, 10699000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 23351000000000
    · exact ⟨(10699000000000, 23351000000000), by decide, by omega, by omega⟩
    exact ⟨(23351000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9370000000000 ≤ n at h
    by_cases u0 : n ≤ 9559000000000
    · exact ⟨(9370000000000, 9559000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11022000000000
    · exact ⟨(9559000000000, 11022000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 30920000000000
    · exact ⟨(11022000000000, 30920000000000), by decide, by omega, by omega⟩
    exact ⟨(30920000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9370000000000 ≤ n at h
    by_cases u0 : n ≤ 9527000000000
    · exact ⟨(9370000000000, 9527000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10717000000000
    · exact ⟨(9527000000000, 10717000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 24941000000000
    · exact ⟨(10717000000000, 24941000000000), by decide, by omega, by omega⟩
    exact ⟨(24941000000000, 110000000000000), by decide, by omega, by omega⟩

private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 100, ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) := by
  decide +kernel

private lemma phiPrimComp_eq : ∀ n, 1 ≤ n → n ≤ 100 → phiPrimComp n = phiPrimInt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm100
    haveI : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm100⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma avgQ_primeAvg_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd99 : d ≤ 99)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 ∧
    SmallModAP.FourPoleEven.primePoleSumEven d / (d.totient : ℝ) ≤ (primeAvgHiEven1e6 d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  constructor
  · have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
        ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
      have hf100 : f ≤ 100 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans (by omega)
      rw [(phiPrimComp_eq f hf1 hf100).symm]
      obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
      split_ifs with hnn
      · push_cast
        have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
      · push_cast
        have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
    set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
    have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast this
    have hcd := hceil numZ.toNat ph (by omega)
    dsimp [avgQHi1e6]
    calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
        ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
  · have hsum_le : SmallModAP.FourPoleEven.primePoleSumEven d ≤
        ((∑ p ∈ d.divisors.filter Nat.Prime,
          if 2 < (divOut p 7 d).totient then
            ((divOut p 7 d).totient - 2) * logHi p *
              (ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
          else 0 : ℕ) : ℝ) / 10 ^ 12 := by
      unfold SmallModAP.FourPoleEven.primePoleSumEven
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 3; norm_num at h; exact h
      have hp8_ge : (256 : ℝ) ≤ (p : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 8; norm_num at h; exact h
      have hden1_pos : 0 < (118 / 100 : ℝ) * (p : ℝ) - 1 := by linarith only [hp2R]
      have hden2_pos : 0 < (p : ℝ) ^ 3 - 1 := by linarith only [hp3_ge]
      have hden3_pos : 0 < (p : ℝ) ^ 8 - 1 := by linarith only [hp8_ge]
      split_ifs with hgt2
      · push_cast
        have hlogp := (logLo_le_log_le_logHi (n := p) (by omega)).2
        have hs1 := hceil (1227 * 10 ^ 6) (10 * (118 * p - 100)) (by omega)
        have hs2 := hceil (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) (by
          have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          omega)
        have hs3 := hceil ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) (by
          have : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8
          omega)
        have he1 : (1227 / 1000 : ℝ) / ((118 / 100 : ℝ) * (p : ℝ) - 1) =
            ((1227 * 10 ^ 6 : ℕ) : ℝ) / ((10 * (118 * p - 100) : ℕ) : ℝ) / 10 ^ 6 := by
          have hsub : ((118 * p - 100 : ℕ) : ℝ) = 118 * (p : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hne : (118 : ℝ) * (p : ℝ) - 100 ≠ 0 := by linarith only [hp2R]
          push_cast; rw [hsub]; field_simp [hne]; ring
        have he2 : (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) =
            ((573 * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 3 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
          have hsub : ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden2_pos.ne']; ring
        have he3 : ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) =
            (((937 + 1747) * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 8 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p (by omega)
          have hsub : ((p ^ 8 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 8 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden3_pos.ne']; ring
        have hs_comb :
            (1227 / 1000 : ℝ) / ((118 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) ≤
            ((ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) : ℝ) +
             (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
             (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6 := by
          rw [he1, he2, he3]; linarith only [hs1, hs2, hs3]
        have hs_nn : 0 ≤ (1227 / 1000 : ℝ) / ((118 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) + ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by positivity
        have hmul := mul_le_mul hlogp hs_comb hs_nn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) ((divOut p 7 d).totient - 2))
        linarith only [hmul2, show (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (((logHi p : ℝ) / 1000000) *
            (((ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) : ℝ) +
              (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
              (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6)) =
            (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (logHi p : ℝ) *
              ((ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) : ℝ) +
               (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
               (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 12 by ring]
      · simp
    set totP : ℕ := ∑ p ∈ d.divisors.filter Nat.Prime,
      if 2 < (divOut p 7 d).totient then
        ((divOut p 7 d).totient - 2) * logHi p *
          (ceilDiv (1227 * 10 ^ 6) (10 * (118 * p - 100)) +
           ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
           ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
      else 0
    have hcd := hceil totP (ph * 10 ^ 6) (by positivity)
    dsimp [primeAvgHiEven1e6]
    calc SmallModAP.FourPoleEven.primePoleSumEven d / φ ≤ ((totP : ℝ) / 10 ^ 12) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((totP : ℝ) / ((ph * 10 ^ 6 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv totP (ph * 10 ^ 6) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)


private lemma slab_bound (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d)
    (hmod : SmallModAP.Good d)
    (hlo : SmallModAP.threshold d ≤ n) (hhi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hm : d ∈ [3, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20, 23, 24, 28, 29] := by
    rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨⟨xl, xr⟩, hmem, hxl_n, hn_xr⟩ := slabs30_cover hmod hlo hhi
  obtain ⟨hxl13, hchk⟩ := slabs30_checked d hm (xl, xr) hmem
  dsimp only at hxl_n hn_xr hxl13 hchk
  simp only [checkSlabEven, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf2 : d.primeFactors.card ≤ 2 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (9000000000000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 9000000000000 ≤ n by omega)
  have hmain := SmallModAP.FourPoleEven.psiAP_abs_le_of_all_hadamard_even hGRH hd3 (by omega) hpf2 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd99 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  -- 3. L ≤ L_hi / 10^6 and 2 ≤ L
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  -- 4. Bound Z_core using monotone quadratic in L and Q!
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHiEven1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + SmallModAP.FourPoleEven.primePoleSumEven d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  -- 5. Bound total error by (Z_tot + extra + smooth) / 10^6 ≤ target / 10^6 ≤ √x / (3361 * log x)
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3361 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) * ((3361 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3361 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3361 * Real.log x) := by
      rw [mul_comm 3361 (Real.log (xl : ℝ)), mul_comm 3361 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) ≤
      Real.sqrt x / (3361 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3361 * Real.log x)) = x / (3361 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  rw [hsq_eq] at hfinal
  exact hmain.trans hfinal
private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.596 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (99 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd99)
    have h2 := (logLo_le_log_le_logHi (n := 99) (by norm_num)).2
    have h3 : logHi 99 ≤ 4595128 := by decide +kernel
    have h3R : (logHi 99 : ℝ) ≤ 4595128 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.596 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.596 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.596 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.596 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3361 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((3361 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((3361 : ℝ) * Real.log x) =
        x * (3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k d = Nat.mod a d),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) =
      (Finset.Icc 1 n).filter (fun k => Nat.mod k d = Nat.mod a d) := rfl
  rw [hfilt]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.mod k d = Nat.mod a d) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.mod k d = Nat.mod a d) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp


theorem high_of_grh (hGRH : GRHHyp) {q a n : ℕ}
    (hm : SmallModAP.Good q) (hc : a.Coprime q)
    (h : SmallModAP.threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have hh : 3 ≤ q ∧ q ≤ 99 ∧ 10 ^ 12 ≤ SmallModAP.threshold q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hn : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh.2.2.trans h
  rw [sum_range_modEq_eq_psiAP]
  apply le_trans _ (PrimePowerAP.log_reserve hn)
  by_cases u : 110000000000000 ≤ n
  · exact tail_bound_of_grh hGRH hh.1 hh.2.1 hc u
  · exact slab_bound hGRH hh.1 hh.2.1 hc hm h (by omega)

end
end SmallModAP.FourPole30

namespace SmallModAP

theorem high {q a n : ℕ} (hm : Good q) (hc : a.Coprime q) (hn : threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) :=
  FourPole30.high_of_grh
    (fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne) hm hc hn

end SmallModAP
