import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticHigh
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticWheel
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeEndpoints

-- 1. SharpPow4, NodeCert2 & CellCheck2
-- ============================================================================

namespace SmallModAP.SharpPow4
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.WheelCertificate PrimePowerAP.Density PrimePowerAP.Long PrimePowerAP.SharpLong PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.Moebius

private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  let : NeZero q := ⟨hq.ne'⟩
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

private theorem allowance_ok {q : ℕ} (hm : SmallModAP.Good q) :
    0 ≤ SmallModAP.uniform q ∧ 0 ≤ SmallModAP.endpointError q ∧
    4 * SmallModAP.uniform q + 3 * SmallModAP.endpointError q ≤ 3 * (SmallModAP.allowance q : ℝ) ∧
    0 < Rank.denominator q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 11 = 10 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 13 = 12 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 17 = 16 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 19 = 18 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 23 = 22 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 29 = 28 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 31 = 30 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 37 = 36 by decide]
  · norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
      Rank.denominator, SmallModAP.allowance, show Nat.totient 41 = 40 by decide]

theorem sound2 {q a x : ℕ} (hm : SmallModAP.Good q) (ha : a < q)
    (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 9500000000000)
    (discrepancy : Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q)) :
    Contains (box2 q a x) ((SmallModAP.den q : ℝ) * psi q a x) := by
  let R := SmallModAP.rate q
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD := allowance_ok hm
  have hlog := logBin_bounds R (n := x) (by omega)
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (9500000000000 : ℕ) ^ 2 ≤ cap ^ 3)
  have h := SmallModAP.SharpPow4.sharp_bounds_pow4 (q := q) (a := a) (B := cap) (x := x) (j := logBin R x)
    hq (SmallModAP.modulus_dvd_wheel4 hm) ha hc discrepancy (by decide) (by omega)
    hD.1 (SmallModAP.endpoint hm) hD.2.1 hD.2.2.1 power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := Center.center_ok R (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (SmallModAP.den q : ℝ) = 840 * ((R : ℕ) : ℝ) * (SmallModAP.fac q : ℝ) := by
    simp [SmallModAP.den, R]
  have hfac : SmallModAP.fac q = Center.F * Rank.denominator q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [SmallModAP.fac, SmallModAP.denFactor]; rw [Nat.mul_div_cancel _ (Nat.totient_pos.mpr (by decide))])
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast hD.2.2.2
  have rc : (SmallModAP.den q : ℝ) * Rank.rho q = 840 * (Rank.numerator : ℝ) * ((Center.F : ℝ) * (R : ℕ)) := by
    rw [rden, hfac]
    unfold Rank.rho
    push_cast
    field_simp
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
  let l := PrimePowerAP.Mesh.node (SmallModAP.refMod q) i
  let u := PrimePowerAP.Mesh.node (SmallModAP.refMod q) (i + 1)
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
    (pins : PrimePowerAP.RangeEnvelope.Pins (SmallModAP.refMod q)
      (PrimePowerAP.KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (hn : 10 ^ 12 ≤ n) (ht : n ≤ SmallModAP.threshold q)
    (cert : ∀ i < SmallModAP.cellCount q, CellBound2 q a i) :
    |psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have h0 := SmallModAP.node_zero_le hm
  have htop := SmallModAP.threshold_le_node_top hm pins
  have hk : 0 < SmallModAP.cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h0' : PrimePowerAP.Mesh.node (SmallModAP.refMod q) 0 ≤ 1000000000000 :=
    (PrimePowerAP.Mesh.endpoints (SmallModAP.refGood hm)).1
  have htop' : SmallModAP.threshold q ≤ PrimePowerAP.Mesh.node (SmallModAP.refMod q) (SmallModAP.cellCount q) := by
    rw [← SmallModAP.node_top_eq hm]; exact htop
  obtain ⟨i, hi, lo, up⟩ := bracket2 (PrimePowerAP.Mesh.node (SmallModAP.refMod q)) n (SmallModAP.cellCount q) hk (h0'.trans hn) (ht.trans htop')
  obtain ⟨h2, l, u⟩ := cert i hi
  exact FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h2 lo up l u

private theorem compare_bounds2 {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D * v) (wu : D * w ≤ hi)
    (t1 : (u * D - h * lo) * C ≤ D * h * l * r) (t2 : (h * hi - l * D) * C ≤ D * h * l * r) :
    u / h - (l * r) / C ≤ v ∧ w ≤ l / h + (l * r) / C := by
  have pos : 0 < h * C * D := by positivity
  have l1 := mul_le_mul_of_nonneg_left vl (show 0 ≤ h * C by positivity)
  have l2 := mul_le_mul_of_nonneg_left wu (show 0 ≤ h * C by positivity)
  have eq1 : (u / h - (l * r) / C) * (h * C * D) = (u * C - l * r * h) * D := by field_simp
  have eq2 : (l / h + (l * r) / C) * (h * C * D) = (l * C + l * r * h) * D := by field_simp
  constructor
  · apply (le_of_mul_le_mul_right · pos); rw [eq1]; linarith only [l1, t1]
  · apply (le_of_mul_le_mul_right · pos); rw [eq2]; linarith only [l2, t2]

noncomputable def checked2 (q a i : ℕ) : Prop :=
  let l := PrimePowerAP.Mesh.node (SmallModAP.refMod q) i
  let u := PrimePowerAP.Mesh.node (SmallModAP.refMod q) (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 9500000000000 ∧
    CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) (logBin (SmallModAP.rate q) u) l u
      (box2 q a l).lo (box2 q a u).hi = true

theorem cell2 {q a i : ℕ} (hm : SmallModAP.Good q)
    (ha : a < q) (hc : a.Coprime q)
    (err : Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q))
    (ok : checked2 q a i) : CellBound2 q a i := by
  let l := PrimePowerAP.Mesh.node (SmallModAP.refMod q) i
  let u := PrimePowerAP.Mesh.node (SmallModAP.refMod q) (i + 1)
  let j := logBin (SmallModAP.rate q) u
  obtain ⟨hl, hgap, hu, chk⟩ := ok
  change 3 ≤ l at hl; change l ≤ u at hgap; change u ≤ 9500000000000 at hu
  have lp := (sound2 hm ha hc hl (hgap.trans hu) err).1
  have up := (sound2 hm ha hc (hl.trans hgap) hu err).2
  have hiD : 0 < SmallModAP.den q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

theorem of_checks_single (hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp)
    {q a n : ℕ} (hm : SmallModAP.Good q)
    (pins : PrimePowerAP.RangeEnvelope.Pins (SmallModAP.refMod q)
      (PrimePowerAP.KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n)
    (finite_checks : ∀ i < SmallModAP.cellCount q, checked2 q a i) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  by_cases ht : SmallModAP.threshold q ≤ n
  · rw [← SmallModAP.thr_eq_threshold hm] at ht
    exact SmallModAP.AnalyticHigh.high3361 hGRH (SmallModAP.good_mem_slabs hm) hc ht
  · exact low_of_cells2 hm pins hn (by omega) (fun i hi =>
      cell2 hm ha hc (SmallModAP.uniform_bounds q hm) (finite_checks i hi))

theorem of_checks2 (hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp)
    (pins : ∀ q : ℕ, SmallModAP.Good q → PrimePowerAP.RangeEnvelope.Pins (SmallModAP.refMod q)
      (PrimePowerAP.KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (finite_checks : ∀ q a : ℕ, SmallModAP.Good q → a < q →
      a.Coprime q → ∀ i < SmallModAP.cellCount q, checked2 q a i)
    (q a n : ℕ) (hm : SmallModAP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) :=
  of_checks_single hGRH hm (pins q hm) ha hc hn (finite_checks q a hm ha hc)

end SmallModAP.CellCheck2
