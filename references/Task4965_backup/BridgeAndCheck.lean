import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.AnalyticHigh
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.AnalyticWheel
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.RegistersExt
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

-- ============================================================================
-- 1. NodeCert2 & CellCheck2
-- ============================================================================

namespace SmallModAP.SharpPow4
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.WheelCertificate PrimePowerAP.Density PrimePowerAP.Long PrimePowerAP.SharpLong PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.Moebius

private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  change (d * (u : ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  rw [eu, ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ (Nat.mod m q) = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    LogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ (Nat.mod n q) = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ (Nat.mod n q) = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold LogAbel.count indicator count points
  rw [Finset.sum_boole, sets]

private theorem weight2 {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 3 * Real.log (u / b) ≤ L + Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := LogAbel.weighted (indicator q w a) hb hu lu (ρ := ρ) (E := E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp (ep a ha hc)
  have budget : E * (L + Real.log u + Real.log (u / b)) + E₀ * (L + Real.log b) ≤ D * (L + Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE, mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL, budget],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL, budget]⟩

private theorem row_pow4 {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel ^ 4)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  have dc : d.Coprime q := (hcW.pow_right 4).coprime_dvd_right hdiv
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : (Nat.mod (d * m) q) = a ↔ (Nat.mod m q) = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change (Nat.mod (d * m) q) = (Nat.mod (d * r.val) q) ↔ (Nat.mod m q) = (Nat.mod r.val q) at h
    have modr : Nat.mod r.val q = r.val := Nat.mod_eq_of_lt r.isLt
    rw [hmod, modr] at h
    exact h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight2 (w := wheel) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ (Nat.mod m q) = r.val <;> simp [indicator, congruence m, hgood]

theorem total_pow4 {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel ^ 4)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => (Nat.mod n q) = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card : ℝ) * (D * Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D * Real.log x := mul_nonneg (by linarith only [he, hE, hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D * Real.log x) else 0) := by
      apply sum_le_sum; intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row_pow4 hq hdiv ha hc den hB ep hE he hD hx power hd
        rw [ite_eq_left hz, show (μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) = (μ d : ℝ) * ((∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

theorem sharp_bounds_pow4 {R : ℕ+} {q B x a j : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel ^ 4)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 43 ^ (terms + 1))
    {bin : ℕ → ℕ} (good : BinTransfer.binGood R B bin)
    (jl : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let center := ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs B x).card : ℝ) * (D * Real.log x)
    ShortMass.bound R false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ ShortMass.bound R true q B bin a j + center + err + 13 * Real.log x := by
  intro center err
  have hb := ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => (Nat.mod n q) = a)
  have hm := WheelCertificate.full_mass_bounds B q a x hB hx hprod hcap
  have hmu := total_pow4 hq hdiv ha hc den hB hx hE ep he hD power
  have hmod : Nat.mod a q = a := Nat.mod_eq_of_lt ha
  have heq : WheelCertificate.mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold WheelCertificate.mass f; rw [hmod, Finset.sum_add_distrib]
  change WheelCertificate.mass B q a x ≤ psi q a x ∧ psi q a x ≤ WheelCertificate.mass B q a x + _ at hm
  rw [heq] at hm
  rw [hmod] at hb
  change ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end SmallModAP.SharpPow4

namespace SmallModAP.NodeCert2
open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer PrimePowerAP.Long PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.Moebius

abbrev cap : ℕ := 1000000000

def enclosure30 (q j nz : ℕ) (s c : Box) : Box :=
  let f : ℤ := SmallModAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := SmallModAP.allowance q
  ⟨f * s.lo + 840 * h * c.lo - 840 * f * nz * d * (j + 1),
   f * s.hi + 840 * h * c.hi + 840 * f * (nz * d + 13) * (j + 1)⟩

noncomputable def box2 (q a x : ℕ) : Box :=
  let r := SmallModAP.rate q
  let j := logBin r x
  enclosure30 q j (nonzeroDivs cap x).card (ShortInt.shortBox r q cap a j) (Center.center r cap x)

private theorem clear_den2 {f rd R0 F0 H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R0) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840 * R0 * f) (rcenter : rd * ρ = 840 * H * (F0 * R0))
    (hlog : R0 * L ≤ J) (slo : sl = (840 * R0) * l) (shi : su = (840 * R0) * u)
    (clo : cl ≤ F0 * R0 * m) (chi : F0 * R0 * m ≤ cu)
    (vl : l + ρ * m - z * (d * L) ≤ v) (vu : v ≤ u + ρ * m + z * (d * L) + 13 * L) :
    f * sl + 840 * H * cl - 840 * f * z * d * J ≤ rd * v ∧
    rd * v ≤ f * su + 840 * H * cu + 840 * f * (z * d + 13) * J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840 * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840 * H by positivity)
  have cE : rd * (ρ * m) = 840 * H * (F0 * R0 * m) := by rw [← mul_assoc, rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * z * d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * (z * d + 13) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [slo, shi]
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [cL, cU, eL, eU, lv, uv]

theorem sound2 {q a x : ℕ} (hm : SmallModAP.Good q) (ha : a < q)
    (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 11200000000000)
    (discrepancy : Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q)) :
    Contains (box2 q a x) ((SmallModAP.den q : ℝ) * psi q a x) := by
  let R := SmallModAP.rate q
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD : 0 ≤ SmallModAP.uniform q ∧ 0 ≤ SmallModAP.endpointError q ∧
      4 * SmallModAP.uniform q + 3 * SmallModAP.endpointError q ≤ 3 * (SmallModAP.allowance q : ℝ) ∧
      0 < Rank.denominator q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
        Rank.denominator, SmallModAP.allowance, show Nat.totient 3 = 2 by decide, show Nat.totient 4 = 2 by decide, show Nat.totient 5 = 4 by decide, show Nat.totient 7 = 6 by decide, show Nat.totient 8 = 4 by decide, show Nat.totient 11 = 10 by decide, show Nat.totient 12 = 4 by decide, show Nat.totient 13 = 12 by decide, show Nat.totient 16 = 8 by decide, show Nat.totient 17 = 16 by decide, show Nat.totient 19 = 18 by decide, show Nat.totient 20 = 8 by decide, show Nat.totient 23 = 22 by decide, show Nat.totient 24 = 8 by decide, show Nat.totient 28 = 12 by decide, show Nat.totient 29 = 28 by decide]
  have hlog := logBin_bounds R (n := x) (by omega)
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (11200000000000 : ℕ) ^ 2 ≤ cap ^ 3)
  have h := SmallModAP.SharpPow4.sharp_bounds_pow4 (q := q) (a := a) (B := cap) (x := x) (j := logBin R x)
    hq (SmallModAP.modulus_dvd_wheel4 hm) ha hc discrepancy (by decide) (by omega)
    hD.1 (SmallModAP.endpoint hm) hD.2.1 hD.2.2.1 power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := Center.center_ok R (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (SmallModAP.den q : ℝ) = 840 * ((R : ℕ) : ℝ) * (SmallModAP.fac q : ℝ) := by
    simp [SmallModAP.den, R]
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast hD.2.2.2
  have rc : (SmallModAP.den q : ℝ) * Rank.rho q = 840 * (Rank.numerator : ℝ) * ((Center.F : ℝ) * (R : ℕ)) := by
    rw [rden]
    unfold SmallModAP.fac Rank.rho
    push_cast
    field_simp <;> ring
  have upperLog : ((R : ℕ) : ℝ) * Real.log x ≤ (logBin R x : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).1 hlog.2).le
  have bounds := @clear_den2 (SmallModAP.fac q : ℝ) (SmallModAP.den q : ℝ) (R : ℕ) Center.F Rank.numerator
    (Rank.rho q) ((nonzeroDivs cap x).card : ℝ) (SmallModAP.allowance q : ℝ) ((logBin R x : ℝ) + 1)
    (Real.log x) (∑ d ∈ divs cap x, (μ d : ℝ) * mainTerm cap x d)
    _ _ _ _ _ _ (psi q a x) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box2, enclosure30, R, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end SmallModAP.NodeCert2

namespace SmallModAP.CellCheck2
open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.FiniteBand PrimePowerAP.CellCheck
open SmallModAP.NodeCert2

def CellBound2 (q a i : ℕ) : Prop :=
  let l := SmallModAP.node q i
  let u := SmallModAP.node q (i + 1)
  let budget := (l : ℝ) / (3361 * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget ≤ psi q a l ∧
    psi q a u ≤ (l : ℝ) / q.totient + budget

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

theorem low_of_cells2 {q a n : ℕ} (hm : SmallModAP.Good q)
    (hn : 10 ^ 12 ≤ n) (ht : n ≤ SmallModAP.threshold q)
    (cert : ∀ i < SmallModAP.cellCount q, CellBound2 q a i) :
    |psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have ends := SmallModAP.endpoints hm
  have hk : 0 < SmallModAP.cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, lo, up⟩ := bracket2 (SmallModAP.node q) n (SmallModAP.cellCount q) hk (ends.1.trans hn) (ht.trans ends.2.1)
  obtain ⟨h2, l, u⟩ := cert i hi
  exact (FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h2 lo up l u).trans
    (PrimePowerAP.log_reserve (by exact_mod_cast hn))

private theorem compare_bounds2 {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D * v) (wu : D * w ≤ hi)
    (t1 : (u * D - h * lo) * C ≤ D * h * l * r) (t2 : (h * hi - l * D) * C ≤ D * h * l * r) :
    u / h - (l * r) / C ≤ v ∧ w ≤ l / h + (l * r) / C := by
  have pos : 0 < h * C * D := by positivity
  have l1 := mul_le_mul_of_nonneg_left vl (show 0 ≤ h * C by positivity)
  have l2 := mul_le_mul_of_nonneg_left wu (show 0 ≤ h * C by positivity)
  have eq1 : (u / h - (l * r) / C) * (h * C * D) = (u * C - l * r * h) * D := by field_simp <;> ring
  have eq2 : (l / h + (l * r) / C) * (h * C * D) = (l * C + l * r * h) * D := by field_simp <;> ring
  constructor
  · apply (le_of_mul_le_mul_right · pos); rw [eq1]; linarith only [l1, t1]
  · apply (le_of_mul_le_mul_right · pos); rw [eq2]; linarith only [l2, t2]

noncomputable def checked2 (q a i : ℕ) : Prop :=
  let l := SmallModAP.node q i
  let u := SmallModAP.node q (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 11200000000000 ∧
    CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) (logBin (SmallModAP.rate q) u) l u
      (box2 q a l).lo (box2 q a u).hi = true

theorem cell2 {q a i : ℕ} (hm : SmallModAP.Good q)
    (ha : a < q) (hc : a.Coprime q)
    (err : Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q))
    (ok : checked2 q a i) : CellBound2 q a i := by
  let l := SmallModAP.node q i
  let u := SmallModAP.node q (i + 1)
  let j := logBin (SmallModAP.rate q) u
  obtain ⟨hl, hgap, hu, chk⟩ := ok
  change 3 ≤ l at hl; change l ≤ u at hgap; change u ≤ 11200000000000 at hu
  have lp := (sound2 hm ha hc hl (hgap.trans hu) err).1
  have up := (sound2 hm ha hc (hl.trans hgap) hu err).2
  have hiD : 0 < SmallModAP.den q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have dp : (0 : ℝ) < SmallModAP.den q := by exact_mod_cast hiD
  have rp : (0 : ℝ) < (SmallModAP.rate q : ℕ) := by exact_mod_cast (SmallModAP.rate q).2
  have cp : 0 < 3361 * ((j : ℝ) + 1) := by positivity
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have logu := (logBin_bounds (SmallModAP.rate q) (n := u) (by omega)).2
  have lg : ((SmallModAP.rate q : ℕ) : ℝ) * Real.log u ≤ (j : ℝ) + 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ rp).1 logu).le
  have budget : (l : ℝ) * (SmallModAP.rate q : ℕ) / (3361 * ((j : ℝ) + 1)) ≤ (l : ℝ) / (3361 * Real.log u) := by
    apply (div_le_div_iff₀ cp (by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg l)]
  change CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) j l u (box2 q a l).lo (box2 q a u).hi = true at chk
  have tt := of_decide_eq_true chk
  have lh : ((u : ℝ) * SmallModAP.den q - (q.totient : ℝ) * (box2 q a l).lo) * (3361 * ((j : ℝ) + 1)) ≤
      (SmallModAP.den q : ℝ) * q.totient * l * (SmallModAP.rate q : ℕ) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ) * (box2 q a u).hi - (l : ℝ) * SmallModAP.den q) * (3361 * ((j : ℝ) + 1)) ≤
      (SmallModAP.den q : ℝ) * q.totient * l * (SmallModAP.rate q : ℕ) := by exact_mod_cast tt.2
  obtain ⟨h1, h2⟩ := compare_bounds2 hp dp cp lp up lh uh
  exact ⟨by omega, h1.trans' (sub_le_sub_left budget _), h2.trans (add_le_add_right budget _)⟩

theorem of_checks2
    (uniform_bounds : ∀ q : ℕ, SmallModAP.Good q →
      Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q))
    (finite_checks : ∀ q a : ℕ, SmallModAP.Good q → a < q →
      a.Coprime q → ∀ i < SmallModAP.cellCount q, checked2 q a i)
    (q a n : ℕ) (hm : SmallModAP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log n) - Real.log n := by
  by_cases ht : SmallModAP.threshold q ≤ n
  · exact SmallModAP.high hm hc ht
  · exact low_of_cells2 hm hn (by omega) (fun i hi =>
      cell2 hm ha hc (uniform_bounds q hm) (finite_checks q a hm ha hc i hi))

end SmallModAP.CellCheck2

-- ============================================================================
-- 2. Thresholds2, CellPages2, CubicEnvelope2, RangeEnvelope2, CombinedPage2, KnotGrid2
-- ============================================================================
namespace SmallModAP.CellPages2
def maxReg : ℕ → ℕ
  | 9 => 11200
  | 25 => 10300
  | _ => 9500

abbrev RegTable (q : ℕ) := SmallModAP.RegistersExt.TableExt (SmallModAP.refMod q) (maxReg (SmallModAP.refMod q))

noncomputable def regTable (q : ℕ) : RegTable q where
  data n :=
    match SmallModAP.refMod q with
    | 9 => SmallModAP.RegistersExt.table9.data n
    | 25 => SmallModAP.RegistersExt.table25.data n
    | 49 => SmallModAP.RegistersExt.table49.data n
    | _ => PrimePowerAP.Registers.record (PrimePowerAP.Mesh.rate (SmallModAP.refMod q)) n
  correct n hn := by
    split
    · next h =>
      rw [h] at hn ⊢
      exact SmallModAP.RegistersExt.table9.correct n (by simpa [maxReg] using hn)
    · next h =>
      rw [h] at hn ⊢
      exact SmallModAP.RegistersExt.table25.correct n (by simpa [maxReg] using hn)
    · next h =>
      rw [h] at hn ⊢
      exact SmallModAP.RegistersExt.table49.correct n (by simpa [maxReg] using hn)
    · rfl
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.Thresholds PrimePowerAP.CellPages
open PrimePowerAP.KnotGrid PrimePowerAP.CubicEnvelope PrimePowerAP.GridTree PrimePowerAP.AffineEdges
open PrimePowerAP.RangeEnvelope PrimePowerAP.DistinctRegisters PrimePowerAP.FastEnd
open SmallModAP.Group30 SmallModAP.SignedRows30 SmallModAP.NodeCert2 SmallModAP.CellCheck2

def staticPart2 {q : ℕ} (t : RegTable q) (x j : ℕ) :=
  let s := t.data (x / cap)
  enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)

private theorem splitBox2 {q a x j : ℕ} (hm : SmallModAP.Good q)
    (t : RegTable q) (hx : x / cap ≤ maxReg (SmallModAP.refMod q)) (hj : logBin (SmallModAP.rate q) x = j) :
    (box2 q a x).lo = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).lo + (staticPart2 t x j).lo ∧
    (box2 q a x).hi = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).hi + (staticPart2 t x j).hi := by
  have hb := hx
  have bc := (SmallModAP.pin_constants hm).2.1
  let s := record (SmallModAP.rate q) (x / cap)
  have cen : centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s = Center.center (SmallModAP.rate q) cap x := by
    rw [← hj, ← bc]; exact center_use (SmallModAP.rate q) cap x
  have nz : s.nz = (Long.nonzeroDivs cap x).card := nz_use (SmallModAP.rate q) cap x
  simp only [box2, hj, staticPart2]
  have tc : t.data (x / cap) = s := t.correct _ hb
  rw [tc]
  change _ = _ + (enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)).lo ∧
    _ = _ + (enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)).hi
  rw [cen, nz]
  simp only [enclosure30, mul_zero, zero_add]
  constructor <;> ring

structure Certificate30 (q i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low : ℤ) - bias ≤ (ShortInt.shortBox (SmallModAP.rate q) q cap a (SmallModAP.nodeBin q i)).lo) →
    ((ShortInt.shortBox (SmallModAP.rate q) q cap a (SmallModAP.nodeBin q (i + 1))).hi ≤ (high : ℤ) - bias) →
    checked2 q a i

private theorem test_mono2 {h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ 3361 * (j + 1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : CellCheck.test h d r j l u (f * a + cl) (f * b + cu) = true) :
    CellCheck.test h d r j l u (f * sl + cl) (f * su + cu) = true := by
  simp only [CellCheck.test, decide_eq_true_eq] at ok ⊢
  have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hf) hh
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hf) hh
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p1]) hj).trans ok.1
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p2]) hj).trans ok.2

structure Entry2 (q i : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_lt : lo < limit
  hi_lt : hi < limit
  correct : Certificate30 q i lo hi

structure Grid2 (q s n : ℕ) where
  lo : ℕ
  hi : ℕ
  entry : (i : ℕ) → i < n → Entry2 q (s + i)
  lowfun : ℕ → ℕ
  highfun : ℕ → ℕ
  low_ok : ∀ i (h : i < n), lowfun i = (entry i h).lo
  high_ok : ∀ i (h : i < n), highfun i = (entry i h).hi
  lo_eq : lo = packed (4 * SmallModAP.width q) n lowfun
  hi_eq : hi = packed (4 * SmallModAP.width q) n highfun

def check2 {q : ℕ} (G : Grid2 q 0 (SmallModAP.cellCount q)) (F : Family30 q) (c : ℕ) :=
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  let b := ones w n * bias
  pageTest w n (G.lo + cut w n 0 (aggregate30 F c false true))
    (b + cut w n 0 (aggregate30 F c false false)) &&
  pageTest w n (b + cut w n 1 (aggregate30 F c true false))
    (G.hi + cut w n 1 (aggregate30 F c true true))

theorem sound2 {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q)
    (G : Grid2 q 0 (SmallModAP.cellCount q)) (F : Family30 q)
    (ok : check2 G F c = true) (i : ℕ) (hi : i < SmallModAP.cellCount q) :
    checked2 q (res q c) i := by
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  let a := res q c
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have pos : 0 < w := by omega
  have maxv : limit + 1408 * NodeMoments.rowCap < 2 ^ (w - 1) :=
    lt_of_lt_of_le (by decide : limit + 1408 * NodeMoments.rowCap < 2 ^ 95)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have bsmall : bias ≤ limit := by decide
  have cap' (j : ℕ) (hj : j ≤ n) (u m : Bool) := atNode30_le hm hc hj F u m
  have ww : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have fit (u m : Bool) : Fits w (n + 1) (fun j => atNode30 q a j u m) :=
    fun j hj => lt_of_le_of_lt (cap' j (by omega) u m) (by omega)
  have clip (s : ℕ) (hs : s ≤ 1) (u m : Bool) :
      cut w n s (aggregate30 F c u m) = packed w n (fun j => atNode30 q a (s + j) u m) := by
    rw [aggregate30_eq hm hc, cut_eq _ (fit u m) (by omega)]
  have boundsA (j : ℕ) (hj : j < n) : G.lowfun j < limit := (G.low_ok j hj) ▸ (G.entry j hj).lo_lt
  have boundsB (j : ℕ) (hj : j < n) : G.highfun j < limit := (G.high_ok j hj) ▸ (G.entry j hj).hi_lt
  change (CellPages.pageTest w n _ _ && CellPages.pageTest w n _ _) = true at ok
  rw [Bool.and_eq_true_iff] at ok
  obtain ⟨left, right⟩ := ok
  simp only [CellPages.pageTest, beq_iff_eq, Nat.one_shiftLeft] at left right
  change ((ones w n * 2 ^ (w - 1) + (ones w n * bias + cut w n 0 (aggregate30 F c false false)) -
    (G.lo + cut w n 0 (aggregate30 F c false true))) &&& _) = _ at left
  change ((ones w n * 2 ^ (w - 1) + (G.hi + cut w n 1 (aggregate30 F c true true)) -
    (ones w n * bias + cut w n 1 (aggregate30 F c true false))) &&& _) = _ at right
  rw [G.lo_eq, clip 0 (by decide), clip 0 (by decide), constant_eq w n bias pos, pack_add, pack_add] at left
  rw [G.hi_eq, clip 1 (by decide), clip 1 (by decide), constant_eq w n bias pos, pack_add, pack_add] at right
  have l := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add (boundsA j hj).le (cap' (0 + j) (by omega) false true)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add bsmall (cap' (0 + j) (by omega) false false)).trans_lt maxv) left hi
  have u := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add bsmall (cap' (1 + j) (by omega) true false)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add (boundsB j hj).le (cap' (1 + j) (by omega) true true)).trans_lt maxv) right hi
  simp only [G.low_ok i hi, G.high_ok i hi, Nat.zero_add, Nat.add_comm 1] at l u
  have transport {j k lo up : ℕ} (h : j = k) (c : Certificate30 q j lo up) : Certificate30 q k lo up := h ▸ c
  have cert := transport (Nat.zero_add i) (G.entry i hi).correct
  apply cert.valid a
  · have S := signed30 hm a i false
    simp only [Bool.false_eq_true, ite_false] at S; rw [← S]; dsimp only [a]; omega
  · have S := signed30 hm a (i + 1) true
    simp only [ite_true] at S; rw [← S]; dsimp only [a]; omega

-- CubicEnvelope30 & RangeEnvelope30 reusing refMod q for all edge/register/FastEnd steps!
def baseline30 (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  CubicEnvelope.baseline (SmallModAP.refMod q) s upper

def model2 (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (SmallModAP.rate q : ℕ)
  let f : ℤ := SmallModAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := SmallModAP.allowance q
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baseline30 q s true) + 840 * f * (s.nz * d + 13) * (j + 1)
    else f * sh + 840 * h * (x * (s.il * (j - r)) - baseline30 q s false) - 840 * f * s.nz * d * (j + 1)

theorem model2_eq {q x j : ℕ} (t : RegTable q) (s : Reg) (which : Bool) (sh : ℤ)
    (eqn : t.data (x / cap) = s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model2 q s which x j sh = (SmallModAP.fac q : ℤ) * sh +
      (if which then (staticPart2 t x j).hi else (staticPart2 t x j).lo) := by
  have pos : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0 : ℤ) ≤ (cap : ℤ) * Center.F := by decide
  cases which <;>
    simp only [model2, staticPart2, eqn, enclosure30, centerUse, baseline30, CubicEnvelope.baseline,
      SmallModAP.rate, SmallModAP.capBin, sub, add, neg, point, posProd, times,
      il, iu, cp, pos, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add] <;> ring

theorem model2_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((SmallModAP.rate q : ℕ) : ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model2 q s upper x j sh ≤ model2 q s upper y j sh := by
  have h : (0 : ℤ) ≤ 840 * Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j + 1 - ((SmallModAP.rate q : ℕ) : ℤ) by omega))
  cases upper <;> simp only [model2, Bool.false_eq_true, ite_false, ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline30 q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline30 q s true)) h]

def margin2 (q : ℕ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := SmallModAP.den q
  let h : ℤ := q.totient
  let r : ℤ := (SmallModAP.rate q : ℕ)
  let j := start + 4 * i
  let cost := 3361 * (j + 5)
  let budget := d * h * val l i * r
  if upper then budget - (h * model2 q s true (val u i) (j + 4) (val short i) - val l i * d) * cost
    else budget - (val u i * d - h * model2 q s false (val l i) j (val short i)) * cost

theorem margin2_poly (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    polynomial (coefficients (margin2 q s upper l u sh start)) i = 6 * margin2 q s upper l u sh start i := by
  cases upper <;> simp only [polynomial, coefficients, margin2, model2, val, Bool.false_eq_true, ite_false, ite_true] <;> ring

def nodeTerms2 (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := SmallModAP.fac q
  let H : ℤ := 840 * Rank.numerator
  let R : ℤ := (SmallModAP.rate q : ℕ)
  let offset : ℤ := if upper then start + 5 else start + 1
  let j := if upper then start + 5 - R else start - R
  let w := H * (if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840 * f * (s.nz * (SmallModAP.allowance q : ℤ) + 13)
    else -(840 * f * s.nz * (SmallModAP.allowance q))
  ⟨f * sh.first + w * x.first * j - H * baseline30 q s upper + correction * offset,
   f * sh.step + w * (4 * x.first + x.step * j) + 4 * correction,
   4 * w * x.step⟩

def coefficientsAt2 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := SmallModAP.den q
  let h : ℤ := q.totient
  let budget := d * h * ((SmallModAP.rate q : ℕ) : ℤ)
  let j := start + 5
  let v := nodeTerms2 q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h * v.a - l.first * d, h * v.b - l.step * d, h * v.c⟩ : Quad)
    else ⟨u.first * d - h * v.a, u.step * d - h * v.b, -(h * v.c)⟩
  ⟨6 * (budget * l.first - 3361 * j * r.a),
   6 * (budget * l.step - 3361 * (j * r.b + 4 * r.a)),
   -(6 * 3361 * (j * r.c + 4 * r.b)),
   -(6 * 3361 * 4 * r.c)⟩

theorem coefficientsAt2_eq (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (j : ℤ) :
    coefficientsAt2 q s upper l u sh j = coefficients (margin2 q s upper l u sh j) := by
  cases upper <;>
    simp only [coefficientsAt2, nodeTerms2, coefficients, margin2, model2, val, ite_true, ite_false, Bool.false_eq_true] <;>
    congr 1 <;> ring

def cubicTest2 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt2 q s upper l u sh start) n)

theorem cubicTest2_ok {q n i : ℕ} (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : cubicTest2 q s u l h sh j n = true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin2 q s u l h sh j i := by
  obtain ⟨small, big, v⟩ := of_decide_eq_true ok
  rw [coefficientsAt2_eq] at v
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [margin2_poly] at z
  exact ⟨small, big, by omega⟩

private theorem extremal2 {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d * h * l * r - (u * d - h * lo) * k) (b : 0 ≤ d * h * l * r - (h * hi - l * d) * k) :
    (y * d - h * actL) * k ≤ d * h * x * r ∧ (h * actU - x * d) * k ≤ d * h * x * r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost), riskU.trans ((sub_nonneg.mp b).trans cost)⟩

def rowsExt {q maxN : ℕ} (t : SmallModAP.RegistersExt.TableExt q maxN) (start n : ℕ) (f : Reg → Bool) :=
  (List.range n).all fun i =>
    if i = 0 ∨ maxN < start + i ∨ (start + i).Coprime LogShort.wheel then f (t.data (start + i)) else true

private theorem previousExt {q maxN d : ℕ} (t : SmallModAP.RegistersExt.TableExt q maxN)
    (within : d + 1 ≤ maxN) (inactive : ¬(d + 1).Coprime LogShort.wheel) :
    t.data (d + 1) = t.data d := by
  rw [t.correct _ within, t.correct _ (by omega), record, moeb, ite_eq_right inactive, no_change]

theorem rowsExt_eq {q maxN : ℕ} (t : SmallModAP.RegistersExt.TableExt q maxN) (start n : ℕ) (f : Reg → Bool) :
    rowsExt t start n f = (List.range n).all (fun i => f (t.data (start + i))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro ok
    have accepted (i : ℕ) (hi : i < n) := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    have go (i : ℕ) (hi : i < n) : f (t.data (start + i)) = true := by
      induction i with
      | zero => simpa using accepted 0 hi
      | succ i ih =>
        by_cases h : i + 1 = 0 ∨ maxN < start + (i + 1) ∨ (start + (i + 1)).Coprime LogShort.wheel
        · simpa only [ite_eq_left h] using accepted (i + 1) hi
        · have hcap : start + i + 1 ≤ maxN := by
            by_contra! bad
            exact h (Or.inr (Or.inl bad))
          have inactive : ¬(start + i + 1).Coprime LogShort.wheel := fun e => h (Or.inr (Or.inr e))
          exact (congrArg f (previousExt t hcap inactive)).trans (ih (by omega))
    exact List.all_eq_true.mpr (fun i hi => go i (List.mem_range.mp hi))
  · intro ok
    apply List.all_eq_true.mpr
    intro i hi
    split
    · exact List.all_eq_true.mp ok i hi
    · rfl

def rangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : RegTable q) (s n : ℕ) :=
  let rq := SmallModAP.refMod q
  let lo := RangeEnvelope.first rq s
  let up := RangeEnvelope.last rq s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ maxReg rq * cap ∧ (SmallModAP.rate q : ℕ) ≤ SmallModAP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      let v := t.data (start + i)
      cubicTest2 q v false (lowerLine rq s) (upperLine rq s n) (shortLine K s false) (SmallModAP.nodeBin q s) (n - 1) &&
      cubicTest2 q v true (lowerLine rq s) (upperLine rq s n) (shortLine K s true) (SmallModAP.nodeBin q s) (n - 1))

def fastRangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : RegTable q) (s n : ℕ) :=
  let rq := SmallModAP.refMod q
  ClassProduct.force (FastEnd.value rq (SmallModAP.nodeBin q s)) fun a =>
  ClassProduct.force (FastEnd.value rq (SmallModAP.nodeBin q (s + n))) fun b =>
  ClassProduct.force (downStep rq a) fun d =>
  ClassProduct.force (upStep rq b) fun e =>
  ClassProduct.force (K (s / 64)) fun v =>
  let lo := a - 1
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := SmallModAP.nodeBin q s
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ maxReg rq * cap ∧ (SmallModAP.rate q : ℕ) ≤ j) &&
    rowsExt t start (stop + 1 - start) (fun reg =>
      cubicTest2 q reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTest2 q reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTests2_eq (q : ℕ) (K : ℕ → ℕ) (t : RegTable q) (s n : ℕ) :
    fastRangeTests2 q K t s n = rangeTests2 q K t s n := by
  simp only [fastRangeTests2, rowsExt_eq, ClassProduct.force_eq, FastEnd.value_eq]
  rfl

def extent2 (q p : ℕ) := min 64 (SmallModAP.cellCount q - 64 * p)

def pageTest2 (q : ℕ) (K : ℕ → ℕ) (t : RegTable q) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTests2 q K t (64 * (p + j)) (extent2 q (p + j))

abbrev PageOK2 (q : ℕ) (K : ℕ → ℕ) (t : RegTable q) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTests2 q K t (64 * j) (extent2 q j) = true

theorem page_ok2 {q p n : ℕ} {K : ℕ → ℕ} {t : RegTable q}
    (ok : pageTest2 q K t p n = true) : PageOK2 q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTests2_eq, Nat.add_sub_of_le lo] using v

theorem page_join2 {q s n m : ℕ} {K : ℕ → ℕ} {t : RegTable q}
    (l : PageOK2 q K t s n) (r : PageOK2 q K t (s + n) m) : PageOK2 q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem rangeTests2_sound {q s n i : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : RegTable q)
    (facts : ∀ k ≤ n, EdgeFacts (SmallModAP.refMod q) (SmallModAP.nodeBin q (s + k)))
    (ok : rangeTests2 q K t s n = true) (hi : i < n) :
    Certificate30 q (s + i) (level K false (s + i)) (level K true (s + i)) := by
  have hrq := SmallModAP.refGood hm
  simp only [rangeTests2, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := Mesh.node (SmallModAP.refMod q) (s + i)
  let y := Mesh.node (SmallModAP.refMod q) (s + (i + 1))
  let jl := SmallModAP.nodeBin q (s + i)
  let ju := SmallModAP.nodeBin q (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := AffineEdges.bounds hrq facts k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : RangeEnvelope.first (SmallModAP.refMod q) s ≤ Mesh.node (SmallModAP.refMod q) (s + k) ∧
      Mesh.node (SmallModAP.refMod q) (s + k) ≤ RangeEnvelope.last (SmallModAP.refMod q) s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : RangeEnvelope.first (SmallModAP.refMod q) s ≤ z ∧ z ≤ RangeEnvelope.last (SmallModAP.refMod q) s n) :=
    List.all_eq_true.mp table (z / cap - RangeEnvelope.first (SmallModAP.refMod q) s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : RangeEnvelope.first (SmallModAP.refMod q) s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : RangeEnvelope.first (SmallModAP.refMod q) s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTest2_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTest2_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (SmallModAP.nodeBin q s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, SmallModAP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, SmallModAP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [margin2, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, shortLine_eq _ _ inside hi] at lo up
  have lower : val (lowerLine (SmallModAP.refMod q) s) i ≤ (x : ℤ) := by
    simpa only [lowerLine, RangeEnvelope.first, val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using
      (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ val (upperLine (SmallModAP.refMod q) s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [upperLine, val, y]; linarith only [z]
  have rl : ((SmallModAP.rate q : ℕ) : ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show SmallModAP.nodeBin q s ≤ jl by dsimp [jl, SmallModAP.nodeBin]; omega)
  have ru : ((SmallModAP.rate q : ℕ) : ℤ) ≤ ju := by omega
  have l := model2_mono (t.data (x / cap)) false _ _ _ ((level K false (s + i) : ℤ) - bias) lower rl la lb
  have u := model2_mono (t.data (y / cap)) true _ _ _ ((level K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [model2_eq t _ false _ rfl la lb] at l
  rw [model2_eq t _ true _ rfl ua ub] at u
  have finals := extremal2 (h := (q.totient : ℤ)) (d := (SmallModAP.den q : ℤ)) (r := ((SmallModAP.rate q : ℕ) : ℤ))
    (k := 3361 * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) (by positivity) lower upper l u lo up
  have pl := facts i hi.le
  have pu := facts (i + 1) hi
  have el : endAt (SmallModAP.refMod q) jl = x := posNode_eq (SmallModAP.refMod q) (s + i)
  have eu : endAt (SmallModAP.refMod q) ju = y := posNode_eq (SmallModAP.refMod q) (s + (i + 1))
  have bl : logBin (SmallModAP.rate q) x = jl := by rw [← el]; exact pl.bin
  have bu : logBin (SmallModAP.rate q) y = ju := by rw [← eu]; exact pu.bin
  have xy : x ≤ y := by
    rw [← el, ← eu, pl.edge, pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [jl, ju, SmallModAP.nodeBin]; omega)
  have htest : CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) ju x y
      ((SmallModAP.fac q : ℤ) * ((level K false (s + i) : ℤ) - bias) + (staticPart2 t x jl).lo)
      ((SmallModAP.fac q : ℤ) * ((level K true (s + i) : ℤ) - bias) + (staticPart2 t y ju).hi) = true := by
    simp only [CellCheck.test, decide_eq_true_eq]; exact finals
  constructor
  intro a hlo hhi
  have hmax : maxReg (SmallModAP.refMod q) * cap ≤ 11200000000000 := by
    unfold maxReg; split <;> decide
  have hx_le : x ≤ 11200000000000 := xy.trans (B.2.trans (top.trans hmax))
  have hy_le : y ≤ 11200000000000 := B.2.trans (top.trans hmax)
  have hx_div : x / cap ≤ maxReg (SmallModAP.refMod q) := by
    simpa [Nat.mul_div_cancel _ (by decide : 0 < cap)] using Nat.div_le_div_right (c := cap) (xy.trans (B.2.trans top))
  have hy_div : y / cap ≤ maxReg (SmallModAP.refMod q) := by
    simpa [Nat.mul_div_cancel _ (by decide : 0 < cap)] using Nat.div_le_div_right (c := cap) (B.2.trans top)
  have sbl := (splitBox2 (a := a) hm t hx_div bl).1
  have sbu := (splitBox2 (a := a) hm t hy_div bu).2
  have hok := test_mono2 (by positivity : (0 : ℤ) ≤ SmallModAP.fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) (by positivity : (0 : ℤ) ≤ 3361 * ((ju : ℤ) + 1))
    hlo hhi htest
  refine ⟨ge.trans A.1, xy, hy_le, ?_⟩
  change CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) (logBin (SmallModAP.rate q) y) x y
    (box2 q a x).lo (box2 q a y).hi = true
  rw [bu, sbl, sbu]
  simpa only [show s + i + 1 = s + (i + 1) by omega] using hok

noncomputable def knotGrid2 {q : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : RegTable q)
    (pins : Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (all : PageOK2 q K t 0 ((SmallModAP.cellCount q + 63) / 64)) :
    Grid2 q 0 (SmallModAP.cellCount q) := by
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have length : n ≤ 64 * 2 ^ 13 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let count := (n + 63) / 64
  have pages : count ≤ 2 ^ 13 := by dsimp [count]; omega
  have cells : n ≤ 64 * count := by dsimp [count]; omega
  let value := fun u => cut w n 0 (prefixWords w K u 13 0 count)
  have word (u : Bool) : value u = packed w n (level K u) := by
    dsimp only [value]
    rw [prefixWords_eq (by omega : 0 < w) K u 13 0 count pages, cut_eq]
    · simp
    · intro i _
      exact (bounded K u _).trans_le (le_trans (by decide : limit ≤ 2 ^ 96) (Nat.pow_le_pow_right (by decide) wp))
    · omega
  have idx (k : ℕ) : 4 * (KnotGrid.origin (SmallModAP.refMod q) + k) + KnotGrid.phase (SmallModAP.refMod q) = SmallModAP.nodeBin q k := by
    have d : 4 * (Mesh.startBin (SmallModAP.refMod q) / 4) + Nat.mod (Mesh.startBin (SmallModAP.refMod q)) 4 = Mesh.startBin (SmallModAP.refMod q) := Nat.div_add_mod _ _
    dsimp only [KnotGrid.origin, KnotGrid.phase, SmallModAP.nodeBin, SmallModAP.startBin]
    rw [Nat.mul_add]; omega
  have ok (i : ℕ) (hi : i < n) : Certificate30 q i (level K false i) (level K true i) := by
    let p := i / 64
    let r := Nat.mod i 64
    have hp : p < count := by dsimp [p, count]; omega
    have hrm : r < 64 := Nat.mod_lt i (by decide)
    have hdm : 64 * p + r = i := Nat.div_add_mod i 64
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr : r < extent2 q p := by dsimp [r, p, extent2]; omega
    have hfacts (k : ℕ) (hk : k ≤ extent2 q p) : EdgeFacts (SmallModAP.refMod q) (SmallModAP.nodeBin q (64 * p + k)) := by
      rw [← idx]
      have hcap : 64 * p + k ≤ n := by dsimp [p, extent2] at hk ⊢; omega
      exact pins (KnotGrid.origin (SmallModAP.refMod q) + (64 * p + k)) (by omega) (by omega)
    have hc := rangeTests2_sound hm K t hfacts gate hr
    simpa only [hdm] using hc
  let e : (i : ℕ) → i < n → Entry2 q (0 + i) := fun i h =>
    ⟨level K false i, level K true i, bounded _ _ _, bounded _ _ _, by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨value false, value true, e, level K false, level K true,
    fun _ _ => rfl, fun _ _ => rfl, word false, word true⟩

end SmallModAP.CellPages2

-- ============================================================================
-- 3. JointClassGate2
-- ============================================================================
namespace SmallModAP.JointClassGate2
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.ClassProduct
open PrimePowerAP.ScalarLayers PrimePowerAP.SignedRows PrimePowerAP.CellPages PrimePowerAP.JointMoments
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ScalarLayers30
open SmallModAP.ClassProduct30 SmallModAP.NodeMoments30 SmallModAP.SignedRows30 SmallModAP.CellPages2

def words2 {q : ℕ} (f : Family30 q) (c i : ℕ) :=
  if h : i < 7 then (f.rows ⟨i, h⟩).data c else 0

def pair2 (q k x : ℕ) {α : Type} (next : ℕ → ℕ → α) :=
  let w := SmallModAP.width q
  let n := SmallModAP.cellCount q
  let lo := cut030 q k false
  let off := offset30 q k false
  withStats w lo x fun t s =>
  force (cut w k lo x) fun extra =>
  force (ones (4 * w) (n + 1)) fun one =>
  force (atHead w (SmallModAP.gridDepth q) n lo off x (off * t + s) one) fun l =>
  force (atHead w (SmallModAP.gridDepth q) n (cut030 q k true) (offset30 q k true) x
    ((offset30 q k true) * t + s + suffix w (offset30 q k true + lo) extra k) one) (next l)

theorem pair2_eq {q k c : ℕ} (hm : SmallModAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows30 q k) (sc : Scalar30 q k) {α : Type} (next : ℕ → ℕ → α) :
    pair2 q k (rows.data c) next = next (momentWord30 rows c false) (momentWord30 rows c true) := by
  obtain ⟨wl, wu, _, cap, lim, _, big⟩ := dimensions30 hm hk false
  obtain ⟨_, _, _, _, limU, _, _⟩ := dimensions30 hm hk true
  let f := (CP30 q k c).coeff
  let w := SmallModAP.width q
  let n := cut030 q k false
  let len := SmallModAP.span q k
  let off := offset30 q k false
  let x := rows.data c
  have fit : Fits w len f := fun i hi => (class_le_scalar30 hm hc k i).trans_lt (sc.fits i hi)
  have pack : x = packed w len f := lanes30 hm rows sc hc
  have upper : n + k = cut030 q k true := by
    change SmallModAP.startBin q + 1 - (k * SmallModAP.baseBin q + k) + k =
      SmallModAP.startBin q + 1 - (k * SmallModAP.baseBin q + 0)
    omega
  have hp : n + k ≤ len := by rw [upper]; exact (Nat.le_add_right _ _).trans limU
  have caplow : n ≤ len := (Nat.le_add_right _ _).trans hp
  let C := hits w ((n + 3) / 4) (trim w n x) 4
  let M := weights w ((n + 3) / 4) (trim w n x) 4
  have eqC : C = ∑ i ∈ range n, f i := by dsimp only [C]; rw [pack]; exact hits_eq wl wu caplow cap f fit
  have eqM : M = ∑ i ∈ range n, i * f i := by
    have a := lowMoment_eq wl wu caplow cap 0 f fit
    rw [← pack, low_eq] at a
    simpa only [zero_mul, Nat.zero_add, moment] using a
  have eqL : off * C + M = lowMoment w n off x := (low_eq ..).symm
  let offU := offset30 q k true
  have eqU : offU * C + M + suffix w (offU + n) (cut w k n x) k = lowMoment w (cut030 q k true) offU x := by
    rw [eqC, eqM, pack, cut_eq f fit hp, suffix_eq _ (fun j hj => fit _ (by omega)) _ _ (le_refl _), ← upper]
    rw [lowMoment_eq wl wu hp cap offU f fit, moment, sum_range_add, mul_sum, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl (fun i _ => by ring)
    · exact sum_congr rfl (fun i _ => by ring)
  unfold pair2
  rw [withStats_eq, force_eq, force_eq, force_eq, force_eq]
  change next (atHead w (SmallModAP.gridDepth q) (SmallModAP.cellCount q) n off x (off * C + M) _)
    (atHead w (SmallModAP.gridDepth q) (SmallModAP.cellCount q) (cut030 q k true) offU x
      (offU * C + M + suffix w (offU + n) (cut w k n x) k) _) = _
  rw [eqL, eqU]; rfl

def consume30 (q : ℕ) (input : ℕ → ℕ) (next : List ℕ → List ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, ls, us => next ls us
  | j + 1, ls, us => force (input j) fun x =>
    pair2 q (j + 1) x fun l u => consume30 q input next j (l :: ls) (u :: us)

def test2 (q l h : ℕ) (ls us : List ℕ) :=
  let n := SmallModAP.cellCount q
  let w := 4 * SmallModAP.width q
  force (ones w n * Thresholds.bias) fun b =>
  pageTest w n (l + cut w n 0 (JointClassGate.value ls us false true))
    (b + cut w n 0 (JointClassGate.value ls us false false)) &&
  pageTest w n (b + cut w n 1 (JointClassGate.value ls us true false))
    (h + cut w n 1 (JointClassGate.value ls us true true))

def run2 (q l h : ℕ) (input : ℕ → ℕ) := consume30 q input (test2 q l h) 7 [] []

def bound2 {q : ℕ} (f : Family30 q) (c : ℕ) (u : Bool) (i : ℕ) :=
  if hi : i < 7 then momentWord30 (f.rows ⟨i, hi⟩) c u else 0

theorem consume2_eq {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) (f : Family30 q)
    (next : List ℕ → List ℕ → Bool) (j : ℕ) (hj : j ≤ 7) (ls us : List ℕ) :
    consume30 q (words2 f c) next j ls us =
      next ((List.range j).map (bound2 f c false) ++ ls) ((List.range j).map (bound2 f c true) ++ us) := by
  induction j generalizing ls us with
  | zero => rfl
  | succ j ih =>
    have hi : j < 7 := by omega
    rw [consume30, force_eq, words2, dite_eq_left hi]
    rw [pair2_eq hm hj hc (f.rows ⟨j, hi⟩) (f.scalar ⟨j, hi⟩), ih (by omega)]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, bound2, dite_eq_left hi]

theorem value2_eq {q : ℕ} (f : Family30 q) (c : ℕ) (u neg : Bool) :
    JointClassGate.value ((List.range 7).map (bound2 f c false)) ((List.range 7).map (bound2 f c true)) u neg =
      aggregate30 f c u neg := by
  apply congrArg (SignedRows.part neg)
  funext j
  have get (b : Bool) : ClassProduct.read ((List.range 7).map (bound2 f c b)) j.val = bound2 f c b j.val := by
    simp [ClassProduct.read, j.isLt]
  cases e : u.xor neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, get, bound2, dite_eq_left j.isLt]

theorem run2_eq {q : ℕ} (hm : SmallModAP.Good q) (g : Grid2 q 0 (SmallModAP.cellCount q))
    (f : Family30 q) (c : ℕ) (hc : c < size q) :
    run2 q g.lo g.hi (words2 f c) = check2 g f c := by
  simp only [run2, consume2_eq hm hc f _ _ (le_refl 7), List.append_nil, test2, force_eq, value2_eq]
  rfl

theorem from_cache30 {q : ℕ} (hm : SmallModAP.Good q) (g : Grid2 q 0 (SmallModAP.cellCount q))
    (f : Family30 q) (c : ℕ) (hc : c < size q)
    (l : ExactClassGate.Cache g.lo) (h : ExactClassGate.Cache g.hi)
    (certificate : {_u : PUnit // run2 q l.val h.val (words2 f c) = true}) :
    check2 g f c = true := by
  have lower : l.val = g.lo := l.property.trans (Nat.mul_one _)
  have upper : h.val = g.hi := h.property.trans (Nat.mul_one _)
  have yes := certificate.property
  rw [lower, upper, run2_eq hm _ _ _ hc] at yes
  exact yes

end SmallModAP.JointClassGate2

-- ============================================================================
-- 4. CompositeBand: SwarG2, RotateRows30, SingleGap2, SmallWindow2, FastRows30
-- ============================================================================
namespace SmallModAP.SwarG2
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.SwarG

def km4 : ℕ → ℕ
  | 12 => 255
  | 16 => 65535
  | 19 => 65535
  | 20 => 65535
  | 23 => 65535
  | 24 => 16777215
  | 28 => 16777215
  | 29 => 16777215
  | _ => 0

def mm4 : ℕ → ℕ
  | _ => 0

def km2 : ℕ → ℕ
  | 12 => 255
  | 16 => 65535
  | 19 => 65535
  | 20 => 65535
  | 23 => 65535
  | 24 => 65535
  | 28 => 65535
  | 29 => 65535
  | _ => 0

def mm2 : ℕ → ℕ
  | 24 => 16711680
  | 28 => 16711680
  | 29 => 16711680
  | _ => 0

def km1 : ℕ → ℕ
  | 12 => 255
  | 16 => 255
  | 19 => 255
  | 20 => 255
  | 23 => 255
  | 24 => 86772003564839308183160524895100893921535
  | 28 => 86772003564839308183160524895100893921535
  | 29 => 86772003564839308183160524895100893921535
  | _ => 0

def mm1 : ℕ → ℕ
  | 12 => 0
  | 16 => 65280
  | 19 => 65280
  | 20 => 65280
  | 23 => 65280
  | 24 => 65280
  | 28 => 65280
  | 29 => 65280
  | _ => 0

def step2 (s km mm x : ℕ) := (x &&& km) ||| ((x &&& mm) <<< s)

def scatter2 (q ak am bk bm ck cm x : ℕ) :=
  let z := if 4 < (q - 1) / 8 then step2 224 ak am x else x
  let y := if 2 < (q - 1) / 8 then step2 112 bk bm z else z
  if 1 < (q - 1) / 8 then step2 56 ck cm y else y

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) := if Nat.beq x 0 then f 0 else f x
private def groupWord2 (q w b hits out x r : ℕ) :=
  (repeatBits q b ((x >>> r) &&& hits) >>> (w - q)) &&& out

def emit2 (q ak am bk bm ck cm : ℕ) (load : ℕ → ℕ) (r : ℕ) :=
  scatter2 q ak am bk bm ck cm (load r) <<< (8 * (r + 1))

def residueTail30 (q w b op pat x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    project q w b op pat (8 * ((q - 1) / 8) + k) x <<< (8 * Nat.mod (8 * ((q - 1) / 8) + k + 1) q) +
      residueTail30 q w b op pat x k

def raw2 (q w b n op pat x : ℕ) :=
  forceNat (op * km4 q) fun ak => forceNat (op * mm4 q) fun am =>
  forceNat (op * km2 q) fun bk => forceNat (op * mm2 q) fun bm =>
  forceNat (op * km1 q) fun ck => forceNat (op * mm1 q) fun cm =>
  gather (emit2 q ak am bk bm ck cm (fun r => GroupCounts.collect q b n r ((q - 1) / 8) pat x)) 8 +
    residueTail30 q w b op pat x (q - 8 * ((q - 1) / 8))

def ready2 (q w b _n op pat x : ℕ) :=
  forceNat x fun x => forceNat op fun op => forceNat pat fun pat =>
  forceNat (op * km4 q) fun ak => forceNat (op * mm4 q) fun am =>
  forceNat (op * km2 q) fun bk => forceNat (op * mm2 q) fun bm =>
  forceNat (op * km1 q) fun ck => forceNat (op * mm1 q) fun cm =>
  forceNat (pat * ones 8 ((q - 1) / 8)) fun hits => forceNat (op * ((1 <<< (8 * ((q - 1) / 8))) - 1)) fun finish =>
  gather (emit2 q ak am bk bm ck cm (groupWord2 q w b hits finish x)) 8 +
    residueTail30 q w b op pat x (q - 8 * ((q - 1) / 8))

private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  unfold forceNat; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

private theorem dist_shl (x y s : ℕ) : (x ||| y) <<< s = (x <<< s) ||| (y <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem step2_or (s km mm x y : ℕ) : step2 s km mm (x ||| y) = step2 s km mm x ||| step2 s km mm y := by
  unfold step2
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, dist_shl]
  ac_rfl

private theorem scatter2_or (q ak am bk bm ck cm x y : ℕ) :
    scatter2 q ak am bk bm ck cm (x ||| y) = scatter2 q ak am bk bm ck cm x ||| scatter2 q ak am bk bm ck cm y := by
  unfold scatter2
  split_ifs <;> simp only [step2_or]

private theorem append_bits2 {s : ℕ} (lo hi : ℕ) (fit : lo < 2 ^ s) : lo + (hi <<< s) = lo ||| (hi <<< s) := by
  rw [show lo + (hi <<< s) = 2 ^ s * hi + lo by rw [Nat.shiftLeft_eq]; ring]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_two_pow_mul_add _ fit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases small : j < s
  · simp [small, show ¬s ≤ j by omega]
  · have z : lo.testBit j = false :=
      Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ j)))
    simp [small, z, show s ≤ j by omega]

private theorem append_byte30 (w k : ℕ) (v : ℕ → ℕ) (fit : Fits w k v) :
    packed w (k + 1) v = packed w k v ||| (v k <<< (w * k)) := by
  apply Eq.trans _ (append_bits2 (packed w k v) (v k) (packed_lt _ _ _ fit))
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem unit_byte30 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ j : Fin ((q - 1) / 8), ∀ a : Fin 256,
    scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (a.val <<< (8 * j.val)) = a.val <<< (64 * j.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scatter2_zero (q ak am bk bm ck cm : ℕ) : scatter2 q ak am bk bm ck cm 0 = 0 := by
  unfold scatter2 step2; split_ifs <;> simp

theorem scatter2_bytes {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (k : ℕ) (hk : k ≤ (q - 1) / 8)
    (f : ℕ → ℕ) (hf : Fits 8 k f) :
    scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (packed 8 k f) = packed 64 k f := by
  induction k with
  | zero => simp [packed, word, scatter2_zero]
  | succ k ih =>
    have smaller : Fits 8 k f := fun i hi => hf i (by omega)
    rw [append_byte30 8 k f smaller, scatter2_or, ih (by omega) smaller,
      append_byte30 64 k f (fun i hi => (smaller i hi).trans_le (by decide : 2 ^ 8 ≤ 2 ^ 64))]
    exact congrArg (fun z => packed 64 k f ||| z) (unit_byte30 hm ⟨k, by omega⟩ ⟨f k, hf k (by omega)⟩)

private theorem step2_lt {w s km mm x : ℕ} (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) :
    step2 s km mm x < 2 ^ w :=
  Nat.or_lt_two_pow (Nat.and_le_right.trans_lt hkm)
    (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm)

private theorem step2_fields {w n s km mm : ℕ} (wp : 0 < w)
    (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) (f : ℕ → ℕ) (fit : Fits w n f) :
    step2 s (ones w n * km) (ones w n * mm) (packed w n f) =
      packed w n (fun i => step2 s km mm (f i)) := by
  have hmml : mm < 2 ^ w := (Nat.le_mul_of_pos_right mm (Nat.two_pow_pos s)).trans_lt hmm
  have fk : Fits w n (fun i => f i &&& km) := fun _ _ => Nat.and_le_right.trans_lt hkm
  have fs : Fits w n (fun i => (f i &&& mm) <<< s) := fun _ _ => by
    dsimp only; rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm
  have ek : packed w n f &&& (ones w n * km) = packed w n (fun i => f i &&& km) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hkm)]
  have em : (packed w n f &&& (ones w n * mm)) <<< s = packed w n (fun i => (f i &&& mm) <<< s) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hmml), Nat.shiftLeft_eq, pack_scale]
    exact pack_congr _ _ (fun _ _ => (Nat.shiftLeft_eq ..).symm)
  rw [step2, ek, em, packed_or wp fk fs]
  rfl

theorem scatter2_fields {q w n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (shape : 8 * q ≤ w)
    (f : ℕ → ℕ) (fit : Fits (8 * ((q - 1) / 8)) n f) :
    scatter2 q (ones w n * km4 q) (ones w n * mm4 q) (ones w n * km2 q) (ones w n * mm2 q)
      (ones w n * km1 q) (ones w n * mm1 q) (packed w n f) =
      packed w n (fun i => scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (f i)) := by
  have bounds : km4 q < 2 ^ (8 * q) ∧ mm4 q * 2 ^ 224 < 2 ^ (8 * q) ∧
      km2 q < 2 ^ (8 * q) ∧ mm2 q * 2 ^ 112 < 2 ^ (8 * q) ∧
      km1 q < 2 ^ (8 * q) ∧ mm1 q * 2 ^ 56 < 2 ^ (8 * q) ∧
      8 * ((q - 1) / 8) ≤ 8 * q ∧ 0 < q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hk4, hm4, hk2, hm2, hk1, hm1, hle, qp⟩ := bounds
  have wp : 0 < w := by omega
  have hw : 2 ^ (8 * q) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) shape
  have hk4w := hk4.trans_le hw; have hm4w := hm4.trans_le hw
  have hk2w := hk2.trans_le hw; have hm2w := hm2.trans_le hw
  have hk1w := hk1.trans_le hw; have hm1w := hm1.trans_le hw
  have fit0 : Fits w n f := fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) (hle.trans shape))
  let f1 := fun i => if 4 < (q - 1) / 8 then step2 224 (km4 q) (mm4 q) (f i) else f i
  have fit1 : Fits w n f1 := fun i hi => by
    dsimp only [f1]; split_ifs
    · exact step2_lt hk4w hm4w
    · exact fit0 i hi
  have e1 : (if 4 < (q - 1) / 8 then step2 224 (ones w n * km4 q) (ones w n * mm4 q) (packed w n f) else packed w n f) =
      packed w n f1 := by
    by_cases a : 4 < (q - 1) / 8
    · simp only [a, ite_true, f1]; exact step2_fields wp hk4w hm4w _ fit0
    · simp only [a, ite_false, f1]
  let f2 := fun i => if 2 < (q - 1) / 8 then step2 112 (km2 q) (mm2 q) (f1 i) else f1 i
  have fit2 : Fits w n f2 := fun i hi => by
    dsimp only [f2]; split_ifs
    · exact step2_lt hk2w hm2w
    · exact fit1 i hi
  have e2 : (if 2 < (q - 1) / 8 then step2 112 (ones w n * km2 q) (ones w n * mm2 q) (packed w n f1) else packed w n f1) =
      packed w n f2 := by
    by_cases a : 2 < (q - 1) / 8
    · simp only [a, ite_true, f2]; exact step2_fields wp hk2w hm2w _ fit1
    · simp only [a, ite_false, f2]
  have e3 : (if 1 < (q - 1) / 8 then step2 56 (ones w n * km1 q) (ones w n * mm1 q) (packed w n f2) else packed w n f2) =
      packed w n (fun i => if 1 < (q - 1) / 8 then step2 56 (km1 q) (mm1 q) (f2 i) else f2 i) := by
    by_cases a : 1 < (q - 1) / 8
    · simp only [a, ite_true]; exact step2_fields wp hk1w hm1w _ fit2
    · simp only [a, ite_false]
  unfold scatter2
  dsimp only
  rw [e1, e2, e3]

private theorem gather_sum2 (f : ℕ → ℕ) (k : ℕ) : gather f k = ∑ r ∈ range k, f r := by
  induction k with
  | zero => simp [gather]
  | succ k ih => rw [gather, ih, sum_range_succ, Nat.add_comm (f k)]

private theorem sum_rows2 (w n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ range k, packed w n (f r)) = packed w n (fun i => ∑ r ∈ range k, f r i) := by
  unfold packed word; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_mul]

private theorem blocks2 (K : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, ∑ j ∈ range K, f (r + 8 * j)) = ∑ r ∈ range (8 * K), f r := by
  rw [sum_comm]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    exact congrArg (fun t => (∑ r ∈ range (8 * k), f r) + t) (sum_congr rfl (fun r _ => by rw [Nat.add_comm r]))

private theorem inverses2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) :
    (∀ r : Fin q, residue q (Nat.mod (r.val + 1) q) = r.val) ∧
    (∀ c : Fin q, Nat.mod (residue q c.val + 1) q = c.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem arranged2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, (packed 64 ((q - 1) / 8) (fun j => f (r + 8 * j))) <<< (8 * (r + 1))) +
    (∑ j ∈ range (q - 8 * ((q - 1) / 8)), f (8 * ((q - 1) / 8) + j) <<< (8 * Nat.mod (8 * ((q - 1) / 8) + j + 1) q)) =
      packed 8 q (fun c => f (residue q c)) := by
  let K := (q - 1) / 8
  let F := fun r => f r * 2 ^ (8 * Nat.mod (r + 1) q)
  have rest : 8 * K < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have loop (r : ℕ) (hr : r < 8) :
      packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1)) = ∑ j ∈ range K, F (r + 8 * j) := by
    rw [Nat.shiftLeft_eq, packed, word, sum_mul]
    apply sum_congr rfl; intro j hj
    have lt := mem_range.mp hj
    have reduced : Nat.mod (r + 8 * j + 1) q = r + 8 * j + 1 := Nat.mod_eq_of_lt (by omega)
    change f (r + 8 * j) * (2 ^ 64) ^ j * 2 ^ (8 * (r + 1)) = f (r + 8 * j) * 2 ^ (8 * Nat.mod (r + 8 * j + 1) q)
    rw [reduced, Nat.mul_assoc, ← pow_mul, ← pow_add]; congr 2; ring
  have first : (∑ r ∈ range 8, packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1))) = ∑ v ∈ range (8 * K), F v :=
    (sum_congr rfl (fun r hr => loop r (mem_range.mp hr))).trans (blocks2 K F)
  rw [first]; simp only [Nat.shiftLeft_eq]
  change (∑ r ∈ range (8 * K), F r) + (∑ j ∈ range (q - 8 * K), F (8 * K + j)) = _
  rw [← sum_range_add, Nat.add_sub_of_le rest.le]
  unfold packed word
  apply sum_bij (fun r _ => Nat.mod (r + 1) q)
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ qp)
  · intro i hi j hj equ
    have h := congrArg (residue q) equ
    exact ((inverses2 hm).1 ⟨i, mem_range.mp hi⟩).symm.trans (h.trans ((inverses2 hm).1 ⟨j, mem_range.mp hj⟩))
  · intro c hc; exact ⟨residue q c, mem_range.mpr (Nat.mod_lt _ qp), (inverses2 hm).2 ⟨c, mem_range.mp hc⟩⟩
  · intro r hr
    rw [← pow_mul]
    exact congrArg (fun a => f a * 2 ^ (8 * Nat.mod (r + 1) q)) ((inverses2 hm).1 ⟨r, mem_range.mp hr⟩).symm

theorem ready2_eq {q b n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (bp : 0 < b) (bc : b ≤ 256)
    (shape : 8 * q ≤ q * b) (f : ℕ → ℕ) (fit : Fits (q * b) n f)
    (ok : ∀ c < q, ∀ i < n, window q b (residue q c) (f i) < 256) :
    ready2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      packed (q * b) n (fun i => packed 8 q (fun c => window q b (residue q c) (f i))) := by
  have he : ready2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      raw2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) := by
    simp only [ready2, raw2, force_eq]; rfl
  rw [he]
  let K := (q - 1) / 8; let w := q * b; let x := packed w n f
  let op := ones w n; let pat := ones q (n * b)
  let win := fun i r => window q b r (f i)
  let col := fun r => GroupCounts.collect q b n r K pat x
  have qbig : 9 ≤ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have sz : 8 * K ≤ q := by omega
  have num : 256 * ones 8 K < 2 ^ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have carry := (Nat.mul_le_mul_right (ones 8 K) bc).trans_lt num
  have cap (r : ℕ) (hr : r < q) (i : ℕ) (hi : i < n) : win i r < 256 := by
    have h := ok (Nat.mod (r + 1) q) (Nat.mod_lt _ qp) i hi
    have same : residue q (Nat.mod (r + 1) q) = r := (inverses2 hm).1 ⟨r, hr⟩
    rwa [same] at h
  have plane (r : ℕ) (hr : r < 8) :
      emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col r =
        packed w n (fun i => (packed 64 K (fun j => win i (r + 8 * j))) <<< (8 * (r + 1))) := by
    have key (j : ℕ) (hj : j < K) : r + 8 * j < q := by omega
    have bounded (j : ℕ) (hj : j < K) (i : ℕ) (hi : i < n) : win i (r + 8 * j) < 256 := cap _ (key j hj) i hi
    have eqn : col r = packed w n (fun i => packed 8 K (fun j => win i (r + 8 * j))) :=
      GroupCounts.collect_eq qp bp sz key carry f fit bounded
    have sc : scatter2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) (col r) =
        packed w n (fun i => packed 64 K (fun j => win i (r + 8 * j))) := by
      rw [eqn, scatter2_fields hm shape _ (fun i hi => packed_lt _ _ _ (fun j hj => bounded j hj i hi))]
      exact pack_congr _ _ (fun i hi => scatter2_bytes hm _ le_rfl _ (fun j hj => bounded j hj i hi))
    rw [emit2, sc]; simp only [Nat.shiftLeft_eq]; exact pack_scale w n _ _
  have first : gather (emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 =
      packed w n (fun i => ∑ r ∈ range 8, packed 64 K (fun j => win i (r + 8 * j)) <<< (8 * (r + 1))) := by
    rw [gather_sum2]
    exact (sum_congr rfl (fun r hr => plane r (mem_range.mp hr))).trans (sum_rows2 w n 8 _)
  have tail (k : ℕ) (hk : k ≤ q - 8 * K) :
      residueTail30 q w b op pat x k = packed w n (fun i => ∑ j ∈ range k,
        win i (8 * K + j) <<< (8 * Nat.mod (8 * K + j + 1) q)) := by
    induction k with
    | zero => simp [residueTail30, packed, word]
    | succ j ih =>
      have hr : 8 * K + j < q := by omega
      have proj : project q w b op pat (8 * K + j) x = packed w n (fun i => win i (8 * K + j)) :=
        project_eq qbig bp bc hr f fit (cap _ hr)
      rw [residueTail30, proj, ih (by omega), Nat.shiftLeft_eq, pack_scale, pack_add]
      apply pack_congr; intro i _; rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
  simp only [raw2, force_eq]
  change gather (emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 +
    residueTail30 q w b op pat x (q - 8 * K) = _
  rw [first, tail _ le_rfl, pack_add]
  exact pack_congr _ _ (fun i _ => arranged2 hm (win i))

end SmallModAP.SwarG2

namespace SmallModAP.CompositeBand
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.HistSieve PrimePowerAP.SharedBand
open PrimePowerAP.RotateRows PrimePowerAP.SwapCore PrimePowerAP.Transpose PrimePowerAP.FastRows
open PrimePowerAP.SingleGap PrimePowerAP.SmallWindow
open SmallModAP.HistBank30 SmallModAP.SwarG2

-- 4a. RotateRows30 (general late block projector for all 7 moduli)
def projected2 {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let b := tightCycles q a.width
  let w := q * b
  let p := 8 * q
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let addr := RotateRows.resize g 96 p r
  let v := RotateRows.resize g a.width w a.data
  let counts := ready2 q w b n (ones w n) (ones q (n * b)) v
  let rows := RotateRows.resize g w p counts
  load addr fun o => load (ones p n) fun op => orbitReady p op o (Nat.log2 q + 1) rows

theorem projected2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (cap : ncycles q a.width ≤ 256) (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 250 * q) :
    projected2 q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let b := tightCycles q a.width; let w := q * b; let p := 8 * q
  let delta := fun i => f (i + 1) - f i
  let rem := fun i => Nat.mod (f i) q
  let pay := fun i => payload a.width (f i) 0 (delta i)
  let rel := fun i c => window q b (residue q c) (pay i)
  let row := fun i => packed 8 q (rel i)
  have limits : 9 ≤ q ∧ q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  obtain ⟨ww, pw, bound⟩ := tight_shape qp a.width
  change a.width ≤ w at ww; change p ≤ w at pw
  have bc : b ≤ 256 := bound.trans cap
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 8) (le_max_left ..)
  have pp : 0 < p := by dsimp [p]; omega
  have wp : 0 < w := by omega
  have iw := a.minWidth
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (limits.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (rl i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q ≤ p)))
  have ff : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [delta]; omega)
  have wf : Fits w n pay := fun i hi => (ff i hi).trans_le (Nat.pow_le_pow_right (by decide) ww)
  have absolute (i c : ℕ) (hi : i < n) : rel i c = countCell q (f i) (delta i) (Nat.mod (f i + c) q) :=
    window_at qp (by have := a.span i hi; change _ ≤ w; dsimp [delta]; omega) (a.span i hi)
  have ok (i : ℕ) (hi : i < n) : Fits 8 q (rel i) := by
    intro c hc; rw [absolute i c hi]; exact (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have rp0 : Fits p n row := fun i hi => packed_lt 8 q _ (ok i hi)
  have rw0 : Fits w n row := fun i hi => (rp0 i hi).trans_le (Nat.pow_le_pow_right (by decide) pw)
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000000 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n := n) (fun i hi => a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 n) (packed 96 n f) = packed 96 n rem at rword
  have collected := ready2_eq hm bp bc pw pay wf (fun c hc i hi => ok i hi c hc)
  have turned := orbit_eq qp rem (fun i _ => rl i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans (Nat.log2_self_le qp.ne')) rel ok
  have cfinal (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (rel i) c = countCell q (f i) (delta i) c := by
    rw [small_mod ((rl i).trans Nat.lt_log2_self), cycle, absolute i _ hi, absolute_class qp hc]
  simp only [projected2, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [a.edges_eq, rword, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay ff wf, collected, RotateRows.resize_eq wp g row rw0 rp0, turned]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => cfinal i c hi hc))

-- 4b. SingleGap2 (for early blocks with max gap <= 1)
private theorem sg_cell {q s n c : ℕ} (hn : n ≤ 1) :
    countCell q s n c = if (n = 1 ∧ (s + 1).Coprime LogShort.wheel) ∧ Nat.mod (s + 1) q = c then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [countCell, active]
  · simp only [countCell, active, Finset.filter_filter, Finset.range_one, Finset.card_filter,
      Finset.sum_singleton, Nat.add_zero]; simp

private theorem sg_row {q w s n : ℕ} (qp : 0 < q) (hn : n ≤ 1) (cap : n + 49 ≤ w) :
    payload w s 0 n * 2 ^ (Nat.mod (s + 1) q * 8) = packed 8 q (countCell q s n) := by
  let z := Nat.mod (s + 1) q
  have hz : z < q := Nat.mod_lt _ qp
  rw [SingleGap.flag hn cap]
  by_cases keep : n = 1 ∧ (s + 1).Coprime LogShort.wheel
  · rw [ite_eq_left keep, one_mul]; unfold packed word
    rw [sum_eq_single z]
    · rw [sg_cell hn, ite_eq_left ⟨keep, rfl⟩, one_mul, ← pow_mul, Nat.mul_comm 8]
    · intro b _ ne; rw [sg_cell hn, ite_eq_right (fun v => ne v.2.symm), zero_mul]
    · intro bad; exact (bad (mem_range.mpr hz)).elim
  · rw [ite_eq_right keep, zero_mul]; symm; apply sum_eq_zero; intro b _
    rw [sg_cell hn, ite_eq_right (fun h => keep h.1), zero_mul]

theorem singleGap2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 1) :
    SingleGap.project q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let w := 8 * q; let p := max 96 w
  let rem := fun i => Nat.mod (f i + 1) q
  let addr := fun i => rem i * 8
  let pay := fun i => payload a.width (f i) 0 (f (i + 1) - f i)
  let out := fun i => pay i * 2 ^ (addr i)
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have wp : 0 < w := Nat.mul_pos (by decide) qp
  have wp' : w ≤ p := le_max_right ..
  have p96 : 96 ≤ p := le_max_left ..
  have pp : 0 < p := wp.trans_le wp'
  have qmax : q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have input : a.edges + pattern 96 1 g = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, pattern_eq, pack_add]
  have residue : remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g) = packed 96 n rem := by
    rw [input, pat_eq 96 g (by decide)]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i (by omega); omega
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qmax.trans (by decide))
  have rf' : Fits p n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) p96)
  have al (i : ℕ) : addr i < w := by
    change rem i * 8 < 8 * q; rw [Nat.mul_comm 8 q]; exact Nat.mul_lt_mul_of_pos_right (rl i) (by decide)
  have af : Fits p n addr := fun i _ => (al i).trans_le (wp'.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have sized (i : ℕ) (hi : i < n) : pay i ≤ 1 := by
    have e := SingleGap.flag (s := f i) (gap i hi) (a.span i hi)
    change payload a.width (f i) 0 (f (i + 1) - f i) ≤ 1; rw [e]; split <;> decide
  have fit (u : ℕ) (pos : 0 < u) : Fits u n pay := fun i hi =>
    (sized i hi).trans_lt (Nat.one_lt_two_pow_iff.mpr pos.ne')
  have ofit : Fits w n out := fun i hi =>
    ((Nat.mul_le_mul_right (2 ^ (addr i)) (sized i hi)).trans_eq (Nat.one_mul _)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (al i))
  have cnt (i : ℕ) : Nat.mod (addr i) (2 ^ (Nat.log2 w + 1)) = addr i :=
    Nat.mod_eq_of_lt ((al i).trans Nat.lt_log2_self)
  have steps : Nat.log2 w + 1 ≤ p := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have first : SingleGap.resize g 96 p (packed 96 n rem) <<< 3 = packed p n addr := by
    rw [SingleGap.resize_eq (by decide) g rem rf rf', Nat.shiftLeft_eq, pack_scale]
  have validMove : ∀ i < n, pay i * 2 ^ (Nat.mod (addr i) (2 ^ (Nat.log2 w + 1))) < 2 ^ p := by
    intro i hi; rw [cnt]; exact (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')
  have moved := (reach_eq pp addr af (Nat.log2 w + 1) steps pay validMove).trans
    (pack_congr p n (fun i _ => by rw [cnt i]))
  rw [SingleGap.project]
  change SingleGap.resize g p w (reach p (pattern p 1 g)
    (SingleGap.resize g 96 p (remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g)) <<< 3)
    (Nat.log2 w + 1) (SingleGap.resize g a.width p a.data)) = _
  rw [residue, first, a.data_eq, SingleGap.resize_eq (by have := a.minWidth; omega) g pay
    (fit _ (by have := a.minWidth; omega)) (fit _ pp), pat_eq p g pp, moved]
  change SingleGap.resize g p w (packed p n out) = _
  rw [SingleGap.resize_eq pp g out (fun i hi => (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')) ofit]
  exact pack_congr w n (fun i hi => sg_row qp (gap i hi) (a.span i hi))

noncomputable def restoreSingleGap2 {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : SmallModAP.HistBank30.DirectMod q)
    (a : SharedBand.Block g f) (ok : atMostOne a = true) (cap : ncycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (SingleGap.project q a))) : SharedBand.Cache (F (projected2 q a)) := by
  have h := gaps_le_one a ok
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have same : SingleGap.project q a = projected2 q a :=
    (singleGap2_eq hm a h).trans (projected2_eq hm a cap (fun i hi => by have := h i hi; omega)).symm
  exact ⟨v.val, v.property.trans (congrArg (fun z => Nat.mul (F z) 1) same)⟩

-- 4c. SmallWindow2 (disjoint keepMask + moveMask, zero cross-lane overflow for all 8 moduli!)
def km32 : ℕ → ℕ
  | _ => 0
def mm32 : ℕ → ℕ
  | _ => 0
def km16 : ℕ → ℕ
  | 19 => 0xffff
  | 20 => 0xffff
  | 23 => 0xffff
  | 24 => 0xffff
  | 28 => 0xffff
  | 29 => 0xffff
  | _ => 0
def mm16 : ℕ → ℕ
  | 19 => 0x70000
  | 20 => 0xf0000
  | 23 => 0x7f0000
  | 24 => 0xff0000
  | 28 => 0xfff0000
  | 29 => 0x1fff0000
  | _ => 0
def km8 : ℕ → ℕ
  | 12 => 0xff
  | 16 => 0xff
  | 19 => 0x7000000000000000000000000000000ff
  | 20 => 0xf000000000000000000000000000000ff
  | 23 => 0x7f000000000000000000000000000000ff
  | 24 => 0xff000000000000000000000000000000ff
  | 28 => 0xff000000000000000000000000000000ff
  | 29 => 0xff000000000000000000000000000000ff
  | _ => 0
def mm8 : ℕ → ℕ
  | 12 => 0xf00
  | 16 => 0xff00
  | 19 => 0xff00
  | 20 => 0xff00
  | 23 => 0xff00
  | 24 => 0xff00
  | 28 => 0xf000000000000000000000000000000ff00
  | 29 => 0x1f000000000000000000000000000000ff00
  | _ => 0
def km4 : ℕ → ℕ
  | 12 => 0xf000000000000000f
  | 16 => 0xf000000000000000f
  | 19 => 0x7000000000000000f000000000000000f
  | 20 => 0xf000000000000000f000000000000000f
  | 23 => 0xf000000000000000f000000000000000f
  | 24 => 0xf000000000000000f000000000000000f
  | 28 => 0xf000000000000000f000000000000000f000000000000000f
  | 29 => 0xf000000000000000f000000000000000f000000000000000f
  | _ => 0
def mm4 : ℕ → ℕ
  | 12 => 0xf0
  | 16 => 0xf000000000000000f0
  | 19 => 0xf000000000000000f0
  | 20 => 0xf000000000000000f0
  | 23 => 0x7000000000000000f000000000000000f0
  | 24 => 0xf000000000000000f000000000000000f0
  | 28 => 0xf000000000000000f000000000000000f0
  | 29 => 0x1000000000000000f000000000000000f000000000000000f0
  | _ => 0
def km2 : ℕ → ℕ
  | 12 => 0x30000000300000003
  | 16 => 0x3000000030000000300000003
  | 19 => 0x300000003000000030000000300000003
  | 20 => 0x300000003000000030000000300000003
  | 23 => 0x30000000300000003000000030000000300000003
  | 24 => 0x30000000300000003000000030000000300000003
  | 28 => 0x3000000030000000300000003000000030000000300000003
  | 29 => 0x100000003000000030000000300000003000000030000000300000003
  | _ => 0
def mm2 : ℕ → ℕ
  | 12 => 0xc0000000c0000000c
  | 16 => 0xc0000000c0000000c0000000c
  | 19 => 0x40000000c0000000c0000000c0000000c
  | 20 => 0xc0000000c0000000c0000000c0000000c
  | 23 => 0x40000000c0000000c0000000c0000000c0000000c
  | 24 => 0xc0000000c0000000c0000000c0000000c0000000c
  | 28 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c
  | 29 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c
  | _ => 0
def km1 : ℕ → ℕ
  | 12 => 0x100010001000100010001
  | 16 => 0x10001000100010001000100010001
  | 19 => 0x1000100010001000100010001000100010001
  | 20 => 0x1000100010001000100010001000100010001
  | 23 => 0x100010001000100010001000100010001000100010001
  | 24 => 0x100010001000100010001000100010001000100010001
  | 28 => 0x10001000100010001000100010001000100010001000100010001
  | 29 => 0x100010001000100010001000100010001000100010001000100010001
  | _ => 0
def mm1 : ℕ → ℕ
  | 12 => 0x200020002000200020002
  | 16 => 0x20002000200020002000200020002
  | 19 => 0x200020002000200020002000200020002
  | 20 => 0x2000200020002000200020002000200020002
  | 23 => 0x20002000200020002000200020002000200020002
  | 24 => 0x200020002000200020002000200020002000200020002
  | 28 => 0x20002000200020002000200020002000200020002000200020002
  | 29 => 0x20002000200020002000200020002000200020002000200020002
  | _ => 0

def applyStep2 (q op j value km mm : ℕ) :=
  if j < q then (value &&& (op * km)) ||| (((value &&& (op * mm)) <<< (7 * j))) else value

def swBits2 (q op value : ℕ) :=
  let u := applyStep2 q op 32 value (km32 q) (mm32 q)
  let v := applyStep2 q op 16 u (km16 q) (mm16 q)
  let w := applyStep2 q op 8 v (km8 q) (mm8 q)
  let x := applyStep2 q op 4 w (km4 q) (mm4 q)
  let y := applyStep2 q op 2 x (km2 q) (mm2 q)
  applyStep2 q op 1 y (km1 q) (mm1 q)

def swProject2 {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let p := 8 * q
  let op0 := ones 96 n
  let r := remainder q (SieveBank.mu q) op0 (a.edges + op0)
  let o := RotateRows.resize g 96 p r
  let flags := RotateRows.resize g a.width p a.data
  load o fun org => load (ones p n) fun op =>
    let row := swBits2 q op flags
    orbitReady p op org (Nat.log2 q + 1) row

abbrev Route30 (q k km mm j : ℕ) : Prop :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  a < p ∧ b < p ∧ km < 2 ^ p ∧ mm < 2 ^ p ∧
    (k < q →
      ((b = a ∧ km.testBit a = true ∧ mm.testBit a = false) ∨
       (b = a + 7 * k ∧ km.testBit a = false ∧ mm.testBit a = true))) ∧
    (¬k < q → b = a)

def route2Bool (q k km mm j : ℕ) : Bool :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  decide (a < p) && decide (b < p) && decide (km < 2 ^ p) && decide (mm < 2 ^ p) &&
    (if k < q then
      ((decide (b = a) && km.testBit a && !(mm.testBit a)) ||
       (decide (b = a + 7 * k) && !(km.testBit a) && mm.testBit a))
     else decide (b = a))

private theorem route2_of_bool {q k km mm j : ℕ} (h : route2Bool q k km mm j = true) :
    Route30 q k km mm j := by
  unfold route2Bool at h; unfold Route30
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_, ?_⟩
  · intro hk; have h2 := h.2; rw [ite_eq_left hk] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hba, hk1⟩, hm0⟩ | ⟨⟨hba, hk0⟩, hm1⟩
    · exact Or.inl ⟨hba, hk1, hm0⟩
    · exact Or.inr ⟨hba, hk0, hm1⟩
  · intro hk; have h2 := h.2; rw [ite_eq_right hk, decide_eq_true_eq] at h2; exact h2

set_option maxHeartbeats 0 in
private theorem routes2_bool {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) :
    (List.range q).all (fun j =>
      route2Bool q 32 (km32 q) (mm32 q) j && route2Bool q 16 (km16 q) (mm16 q) j &&
      route2Bool q 8 (km8 q) (mm8 q) j && route2Bool q 4 (km4 q) (mm4 q) j &&
      route2Bool q 2 (km2 q) (mm2 q) j && route2Bool q 1 (km1 q) (mm1 q) j) = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem routes2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ j : Fin q,
    Route30 q 32 (km32 q) (mm32 q) j.val ∧ Route30 q 16 (km16 q) (mm16 q) j.val ∧
    Route30 q 8 (km8 q) (mm8 q) j.val ∧ Route30 q 4 (km4 q) (mm4 q) j.val ∧
    Route30 q 2 (km2 q) (mm2 q) j.val ∧ Route30 q 1 (km1 q) (mm1 q) j.val := by
  intro j
  have h := List.all_eq_true.mp (routes2_bool hm) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at h
  exact ⟨route2_of_bool h.1.1.1.1.1, route2_of_bool h.1.1.1.1.2, route2_of_bool h.1.1.1.2,
    route2_of_bool h.1.1.2, route2_of_bool h.1.2, route2_of_bool h.2⟩

private theorem pick_pow2 (m j : ℕ) : 2 ^ j &&& m = if m.testBit j then 2 ^ j else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases eqn : j = t
  · subst t; cases m.testBit j <;> simp
  · cases m.testBit j <;> simp [eqn]

private theorem fullbit2 {p n m i j : ℕ} (pp : 0 < p) (mm : m < 2 ^ p) (hi : i < n) (hj : j < p) :
    (ones p n * m).testBit (p * i + j) = m.testBit j := by
  rw [constant_eq _ _ _ pp, word_testBit _ (fun _ _ => mm) hi hj]

private theorem stage_power2 {q k km mm j n i : ℕ} (qp : 0 < q) (hi : i < n) (h : Route30 q k km mm j) :
    applyStep2 q (ones (8 * q) n) k (2 ^ (8 * q * i + position (2 * k) j)) km mm =
      2 ^ (8 * q * i + position k j) := by
  let p := 8 * q; let a := position (2 * k) j; let b := position k j
  have pp : 0 < p := by dsimp [p]; omega
  obtain ⟨ha, hb, hkm, hmm, hact, hno⟩ := h
  change applyStep2 q (ones p n) k (2 ^ (p * i + a)) km mm = 2 ^ (p * i + b)
  by_cases act : k < q
  · rw [applyStep2, ite_eq_left act, pick_pow2, pick_pow2, fullbit2 pp hkm hi ha, fullbit2 pp hmm hi ha]
    rcases hact act with ⟨same, hk1, hm0⟩ | ⟨same, hk0, hm1⟩
    · simp only [hk1, hm0, Bool.false_eq_true, ite_true, ite_false, Nat.zero_shiftLeft, Nat.or_zero]
      exact congrArg (fun t => 2 ^ (p * i + t)) same.symm
    · simp only [hk0, hm1, Bool.false_eq_true, ite_false, ite_true, Nat.zero_or, Nat.shiftLeft_eq, ← pow_add, Nat.add_assoc]
      exact congrArg (fun t => 2 ^ (p * i + t)) same.symm
  · rw [applyStep2, ite_eq_right act]
    exact congrArg (fun t => 2 ^ (p * i + t)) (hno act).symm

private theorem sw_basis2 {q n i j : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hi : i < n) (hj : j < q) :
    swBits2 q (ones (8 * q) n) (2 ^ (8 * q * i + j)) = 2 ^ (8 * q * i + 8 * j) := by
  have qp : 0 < q := by omega
  have small : j < 64 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, b, c, d, e, f⟩ := routes2 hm ⟨j, hj⟩
  have first : position 64 j = j := by rw [position, Nat.div_eq_of_lt small, small_mod small]; omega
  have last : position 1 j = 8 * j := by have z : Nat.mod j 1 = 0 := Nat.mod_one _; simp [position, z]
  rw [swBits2, ← first, stage_power2 qp hi a, stage_power2 qp hi b, stage_power2 qp hi c,
    stage_power2 qp hi d, stage_power2 qp hi e, stage_power2 qp hi f, last, first]

private theorem sw_shl_or (u v s : ℕ) : (u ||| v) <<< s = (u <<< s) ||| (v <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem applyStep2_or (q op k km mm u v : ℕ) :
    applyStep2 q op k (u ||| v) km mm = applyStep2 q op k u km mm ||| applyStep2 q op k v km mm := by
  by_cases h : k < q
  · simp only [applyStep2, ite_eq_left h, Nat.and_or_distrib_right, sw_shl_or]
    ac_rfl
  · simp [applyStep2, h]

private theorem swBits2_or (q op u v : ℕ) : swBits2 q op (u ||| v) = swBits2 q op u ||| swBits2 q op v := by
  simp only [swBits2, applyStep2_or]

private theorem swBits2_zero (q op : ℕ) : swBits2 q op 0 = 0 := by
  have az (k km mm : ℕ) : applyStep2 q op k 0 km mm = 0 := by by_cases h : k < q <;> simp [applyStep2, h]
  simp only [swBits2, az]

private theorem append_or2 {w k : ℕ} (f : ℕ → ℕ) (fit : Fits w k f) :
    packed w (k + 1) f = packed w k f ||| (f k <<< (w * k)) := by
  have low := packed_lt _ _ _ fit
  have plus : packed w k f + (f k <<< (w * k)) = packed w k f ||| (f k <<< (w * k)) := by
    rw [show packed w k f + (f k <<< (w * k)) = 2 ^ (w * k) * f k + packed w k f by rw [Nat.shiftLeft_eq]; ring]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_mul_add _ low, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < w * k
    · simp [h, show ¬w * k ≤ j by omega]
    · have z := Nat.testBit_lt_two_pow (low.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w * k ≤ j)))
      simp [h, z, show w * k ≤ j by omega]
  apply Eq.trans _ plus
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

private theorem sw_matrix2 {q n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (f : ℕ → ℕ → ℕ) (fit : ∀ i < n, Fits 1 q (f i)) :
    swBits2 q (ones (8 * q) n) (packed (8 * q) n (fun i => packed 1 q (f i))) =
      packed (8 * q) n (fun i => packed 8 q (f i)) := by
  let p := 8 * q; let op := ones p n
  have wide (i : ℕ) (hi : i < n) : Fits 8 q (f i) := fun c hc => (fit i hi c hc).trans_le (by decide)
  have row (i t : ℕ) (hi : i < n) (ht : t ≤ q) :
      swBits2 q op ((packed 1 t (f i)) <<< (p * i)) = (packed 8 t (f i)) <<< (p * i) := by
    induction t with
    | zero => simp [packed, word, swBits2_zero]
    | succ t ih =>
      rw [append_or2 _ (fun c hc => fit i hi c (by omega)), append_or2 _ (fun c hc => wide i hi c (by omega)),
        sw_shl_or, sw_shl_or, swBits2_or, ih (by omega)]
      apply congrArg (fun x => (packed 8 t (f i) <<< (p * i)) ||| x)
      have bound : f i t < 2 := fit i hi t (by omega)
      rcases (show f i t = 0 ∨ f i t = 1 by omega) with hu | hu
      · simp [hu, swBits2_zero]
      · simpa only [hu, Nat.one_mul, Nat.one_shiftLeft, Nat.shiftLeft_eq, ← pow_add, Nat.add_comm t (p * i),
          Nat.add_comm (8 * t) (p * i)] using sw_basis2 (n := n) (i := i) (j := t) hm hi (by omega)
  have low (i : ℕ) (hi : i < n) : packed 1 q (f i) < 2 ^ p :=
    (packed_lt 1 q _ (fit i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have out (i : ℕ) (hi : i < n) : packed 8 q (f i) < 2 ^ p := packed_lt 8 q _ (wide i hi)
  have all (t : ℕ) (cap : t ≤ n) :
      swBits2 q op (packed p t (fun i => packed 1 q (f i))) = packed p t (fun i => packed 8 q (f i)) := by
    induction t with
    | zero => simp [packed, word, swBits2_zero]
    | succ t ih =>
      rw [append_or2 _ (fun i hi => low i (by omega)), append_or2 _ (fun i hi => out i (by omega)),
        swBits2_or, ih (by omega), row t q (by omega) le_rfl]
  exact all n le_rfl

private theorem sw_cap_le {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (ok : SmallWindow.cap q a = true) : ∀ i < 2 ^ g, f (i + 1) - f i ≤ q := by
  let n := 2 ^ g; let gap := fun i => f (i + 1) - f i
  have delta := SingleGap.gap_word a
  have ql : q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change SieveBank.fitsBand g (q + 49) (SieveBank.nextCuts g a.edges a.last - a.edges) = true at ok
  rw [delta] at ok
  simp only [SieveBank.fitsBand, Nat.one_shiftLeft, beq_iff_eq, Nat.add_sub_cancel] at ok
  change (ones 96 n * 2 ^ 95 + ones 96 n * q - packed 96 n gap) &&& _ = _ at ok
  rw [constant_eq 96 n q (by decide)] at ok
  intro i hi
  exact tagged_le (by decide : 0 < 96) gap (fun _ => q)
    (fun j hj => (Nat.sub_le ..).trans_lt ((a.bound (j + 1) (by omega)).trans_lt (by decide)))
    (fun _ _ => ql.trans_lt (by decide)) ok hi

private theorem sw_binary {q v : ℕ} (fit : v < 2 ^ q) : packed 1 q (SmallWindow.digit v) = v := by
  have df : Fits 1 q (SmallWindow.digit v) := fun j _ => by unfold SmallWindow.digit indicator; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < q
  · have eqn := word_testBit (SmallWindow.digit v) df hj (by decide : 0 < 1)
    simp only [Nat.one_mul, Nat.add_zero] at eqn; rw [eqn]
    cases e : v.testBit j <;> simp [SmallWindow.digit, indicator, e]
  · have bound := packed_lt 1 q _ df; rw [Nat.one_mul] at bound
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ j)
    rw [Nat.testBit_lt_two_pow (bound.trans_le pow), Nat.testBit_lt_two_pow (fit.trans_le pow)]

private theorem sw_assign {q w s d j : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (qp : 0 < q) (hj : j < q)
    (len : d ≤ q) (wide : d + 49 ≤ w) :
    SmallWindow.digit (payload w s 0 d) j = countCell q s d (Nat.mod ((s + 1) + j) q) := by
  have res_idx : residue q (Nat.mod (j + 1) q) = j := by
    have h : ∀ t : Fin q, residue q (Nat.mod (t.val + 1) q) = t.val := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact h ⟨j, hj⟩
  have actual := RotateRows.window_at (s := s) (b := 1) (a := Nat.mod (j + 1) q) qp (by omega) wide
  have ow : window q 1 j (payload w s 0 d) = SmallWindow.digit (payload w s 0 d) j := by
    rw [window, card_filter, sum_range_one]
    cases h : (payload w s 0 d).testBit j <;> simp [window, SmallWindow.digit, indicator, h]
  rw [res_idx, ow] at actual
  have e : Nat.mod (s + Nat.mod (j + 1) q) q = Nat.mod (s + (j + 1)) q := Nat.add_mod_mod ..
  simpa only [e, show s + (j + 1) = s + 1 + j by omega] using actual

theorem swProject2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (checked : SmallWindow.cap q a = true) :
    swProject2 q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let p := 8 * q
  let gap := fun i => f (i + 1) - f i
  let pay := fun i => payload a.width (f i) 0 (gap i)
  let rem := fun i => Nat.mod (f i + 1) q
  let flags := fun i => SmallWindow.digit (pay i)
  have ql : 0 < q ∧ q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp := ql.1; have pp : 0 < p := by dsimp [p]; omega
  have l := sw_cap_le hm a checked
  have width := a.minWidth
  have small (i : ℕ) (hi : i < n) : pay i < 2 ^ q :=
    (payload_lt (Nat.zero_le _) (a.span i hi)).trans_le (Nat.pow_le_pow_right (by decide) (l i hi))
  have input_fit : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [gap]; omega)
  have out_fit : Fits p n pay := fun i hi => (small i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have ro (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (ro i).trans_le (ql.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (ro i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q ≤ p)))
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have inc : a.edges + ones 96 n = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, ones_eq _ _ (by decide), pack_add]
  have addr : remainder q (SieveBank.mu q) (ones 96 n) (a.edges + ones 96 n) = packed 96 n rem := by
    rw [inc]; apply SingleGap.next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i hi.le; omega
  have lift : packed p n pay = packed p n (fun i => packed 1 q (flags i)) :=
    pack_congr _ _ (fun i hi => (sw_binary (small i hi)).symm)
  have vf : ∀ i < n, Fits 1 q (flags i) := fun i _ j _ => by unfold flags SmallWindow.digit indicator; split <;> decide
  have wide : ∀ i < n, Fits 8 q (flags i) := fun i hi c hc => (vf i hi c hc).trans_le (by decide)
  have rot := orbit_eq qp rem (fun i _ => ro i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans
      (Nat.log2_self_le qp.ne')) flags wide
  have answer (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (flags i) c = countCell q (f i) (gap i) c := by
    rw [small_mod ((ro i).trans Nat.lt_log2_self), cycle]
    exact (sw_assign hm qp (Nat.mod_lt _ qp) (l i hi) (a.span i hi)).trans
      (congrArg (countCell q (f i) (gap i)) (absolute_class qp hc (f i + 1)))
  simp only [swProject2, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [addr, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay input_fit out_fit, lift, sw_matrix2 hm flags vf, rot]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => answer i c hi hc))

noncomputable def restoreSmallWindow2 {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : SmallModAP.HistBank30.DirectMod q)
    (a : SharedBand.Block g f) (checked : SmallWindow.cap q a = true) (hc : ncycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (swProject2 q a))) : SharedBand.Cache (F (projected2 q a)) := by
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ok := sw_cap_le hm a checked
  have same := (swProject2_eq hm a checked).trans
    (projected2_eq hm a hc (fun i hi => by have := ok i hi; omega)).symm
  exact ⟨v.val, v.property.trans (congrArg (fun x => Nat.mul (F x) 1) same)⟩

-- 4d. FastRows30 (reusing PrimePowerAP.FastRows.swaps and Transpose!)
def degree30 (q : ℕ) := if q = 15 then 4 else if q = 21 then 5 else 6

set_option maxHeartbeats 0 in
private theorem swaps_table30 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ k < 8,
    ValidL (3 + degree30 q + (8 + k)) (swaps (degree30 q) (8 + k)) ∧
    ∀ i < 3 + degree30 q + (8 + k), rho (swaps (degree30 q) (8 + k)) i = target (8 + k) (degree30 q) i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ValidL <;> decide +kernel

def permute30 (q k x : ℕ) := Transpose.matrix (8 + k) (degree30 q) q (swaps (degree30 q) (8 + k)) x
def classWord2 (q k w a x : ℕ) := spread (8 + k) 8 w (Transpose.row (8 + k) a x) (8 + k)

private theorem class2_eq {q k c w : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hk : k < 8) (hc : c < q) (lw : 8 ≤ w)
    (f : ℕ → ℕ → ℕ) (fit : ∀ i < 2 ^ (8 + k), Fits 8 q (f i)) :
    classWord2 q k w c (permute30 q k (packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (f i)))) =
      packed w (2 ^ (8 + k)) (fun i => f i c) := by
  have cap : q ≤ 2 ^ (degree30 q) := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨valid, perm⟩ := swaps_table30 hm k hk
  rw [classWord2, permute30, Transpose.column (by omega : 0 < q) cap hc _ valid perm f fit,
    spread_eq (by decide : 0 < 8) lw _ _ (fun i hi => fit i hi c hc)]

noncomputable def fromBand2 {q k t : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hk : k < 8)
    (a : SharedBand.Block (8 + k) f) (h : ∀ i, f i = e30 q (startBinAt30 q t + i))
    (mat : SharedBand.Cache (permute30 q k (projected2 q a)))
    (cap : ncycles q a.width ≤ 256) : Block30 q k t where
  data w r := classWord2 q k w r mat.val
  correct w lo _ c hc := by
    let j := startBinAt30 q t
    have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have first : SmallModAP.baseBin q ≤ j := by dsimp [j, startBinAt30]; omega
    have small (i : ℕ) : f (i + 1) - f i ≤ 250 * q := by
      rw [h, h]; simpa only [Nat.add_assoc] using gap30_direct hm (j + i)
    let entries := fun i => countCell q (f i) (f (i + 1) - f i)
    have rawEq : projected2 q a = packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (entries i)) :=
      projected2_eq hm a cap (fun i _ => small i)
    have fit (i : ℕ) (_ : i < 2 ^ (8 + k)) : Fits 8 q (entries i) := fun c _ =>
      (count_cap qp (small i) (f i) c).trans_lt (by decide)
    have size : 2 ^ (8 + k) = 256 * 2 ^ k := by rw [pow_add]; rfl
    rw [SharedBand.value mat, rawEq, class2_eq hm hk hc lo entries fit, ← size]
    apply pack_congr; intro i _
    dsimp only [entries]
    rw [h, h, hist30_eq hc (edge_gt_one30 (direct_good hm) (show SmallModAP.baseBin q ≤ j + i by omega))]
    simp only [j, Nat.add_assoc]

theorem e_group2 {q r : ℕ} (rpos : 0 < r) (hr : (Mesh.rate 9 : ℕ) = r * (SmallModAP.rate q : ℕ))
    (hb : Mesh.baseBin 9 = r * SmallModAP.baseBin q) (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (r * t) + r * i) = e30 q (startBinAt30 q t + i) :=
  SharedBand.e_group (p := 9) (q := SmallModAP.refMod q) (r := r) rpos hr hb t i

end SmallModAP.CompositeBand
