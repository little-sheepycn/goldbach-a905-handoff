import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Parameters
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticHigh
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticWheel

namespace SmallModAP

private theorem node_eq_ref11 (i : ℕ) : node 11 i = PrimePowerAP.Mesh.node 9 i := by simp [node]
private theorem node_eq_ref13 (i : ℕ) : node 13 i = PrimePowerAP.Mesh.node 9 i := by simp [node]
private theorem node_eq_ref17 (i : ℕ) : node 17 i = PrimePowerAP.Mesh.node 9 i := by simp [node]
private theorem node_eq_ref19 (i : ℕ) : node 19 i = PrimePowerAP.Mesh.node 25 i := by simp [node]
private theorem node_eq_ref23 (i : ℕ) : node 23 i = PrimePowerAP.Mesh.node 25 i := by simp [node]
private theorem node_eq_ref29 (i : ℕ) : node 29 i = PrimePowerAP.Mesh.node 25 i := by simp [node]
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

theorem endpoints {q : ℕ} (hm : Good q) :
    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧
    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by
  simp only [node_eq_ref hm, PrimePowerAP.Mesh.node, ← PrimePowerAP.TileEdges.quick_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem good_mem_slabs {q : ℕ} (hm : Good q) : q ∈ SmallModAP.Slabs.Mods := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem thr_eq_threshold {q : ℕ} (hm : Good q) : SmallModAP.Slabs.thr q = threshold q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end SmallModAP

-- ============================================================================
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

theorem sound2 {q a x : ℕ} (hm : SmallModAP.Good q) (ha : a < q)
    (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 9500000000000)
    (discrepancy : Density.ErrorBound q LogShort.wheel (Rank.rho q) (SmallModAP.uniform q)) :
    Contains (box2 q a x) ((SmallModAP.den q : ℝ) * psi q a x) := by
  let R := SmallModAP.rate q
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD : 0 ≤ SmallModAP.uniform q ∧ 0 ≤ SmallModAP.endpointError q ∧
      4 * SmallModAP.uniform q + 3 * SmallModAP.endpointError q ≤ 3 * (SmallModAP.allowance q : ℝ) ∧
      0 < Rank.denominator q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
        Rank.denominator, SmallModAP.allowance,
        show Nat.totient 11 = 10 by decide, show Nat.totient 13 = 12 by decide,
        show Nat.totient 17 = 16 by decide, show Nat.totient 19 = 18 by decide,
        show Nat.totient 23 = 22 by decide, show Nat.totient 29 = 28 by decide,
        show Nat.totient 31 = 30 by decide, show Nat.totient 37 = 36 by decide,
        show Nat.totient 41 = 40 by decide]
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
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have ends := SmallModAP.endpoints hm
  have hk : 0 < SmallModAP.cellCount q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, lo, up⟩ := bracket2 (SmallModAP.node q) n (SmallModAP.cellCount q) hk (ends.1.trans hn) (ht.trans ends.2.1)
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
  let l := SmallModAP.node q i
  let u := SmallModAP.node q (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 9500000000000 ∧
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
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n)
    (finite_checks : ∀ i < SmallModAP.cellCount q, checked2 q a i) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  by_cases ht : SmallModAP.threshold q ≤ n
  · rw [← SmallModAP.thr_eq_threshold hm] at ht
    exact SmallModAP.AnalyticHigh.high3361 hGRH (SmallModAP.good_mem_slabs hm) hc ht
  · exact low_of_cells2 hm hn (by omega) (fun i hi =>
      cell2 hm ha hc (SmallModAP.uniform_bounds q hm) (finite_checks i hi))

theorem of_checks2 (hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp)
    (finite_checks : ∀ q a : ℕ, SmallModAP.Good q → a < q →
      a.Coprime q → ∀ i < SmallModAP.cellCount q, checked2 q a i)
    (q a n : ℕ) (hm : SmallModAP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) :=
  of_checks_single hGRH hm ha hc hn (finite_checks q a hm ha hc)

end SmallModAP.CellCheck2

-- ============================================================================
-- 2. CellPages2, CubicEnvelope2, RangeEnvelope2, KnotGrid2
-- ============================================================================
namespace SmallModAP.CellPages2
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.Thresholds PrimePowerAP.CellPages
open PrimePowerAP.KnotGrid PrimePowerAP.CubicEnvelope PrimePowerAP.GridTree PrimePowerAP.AffineEdges
open PrimePowerAP.RangeEnvelope PrimePowerAP.DistinctRegisters PrimePowerAP.FastEnd
open SmallModAP.Group30 SmallModAP.SignedRows30 SmallModAP.NodeCert2 SmallModAP.CellCheck2

def staticPart2 {q : ℕ} (t : Table (SmallModAP.refMod q)) (x j : ℕ) :=
  let s := t.data (x / cap)
  enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)

private theorem splitBox2 {q a x j : ℕ} (hm : SmallModAP.Good q)
    (t : Table (SmallModAP.refMod q)) (hx : x ≤ 9500000000000) (hj : logBin (SmallModAP.rate q) x = j) :
    (box2 q a x).lo = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).lo + (staticPart2 t x j).lo ∧
    (box2 q a x).hi = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).hi + (staticPart2 t x j).hi := by
  have hb : x / cap ≤ 9500 := Nat.div_le_div_right hx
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
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

def baseline30 (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  CubicEnvelope.baseline (SmallModAP.refMod q) s upper

def model2 (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (SmallModAP.rate q : ℕ)
  let f : ℤ := SmallModAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := SmallModAP.allowance q
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baseline30 q s true) + 840 * f * (s.nz * d + 13) * (j + 1)
    else f * sh + 840 * h * (x * (s.il * (j - r)) - baseline30 q s false) - 840 * f * s.nz * d * (j + 1)

theorem model2_eq {q x j : ℕ} (t : Table (SmallModAP.refMod q)) (s : Reg) (which : Bool) (sh : ℤ)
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

def rangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :=
  let rq := SmallModAP.refMod q
  let lo := RangeEnvelope.first rq s
  let up := RangeEnvelope.last rq s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 9500000000000 ∧ (SmallModAP.rate q : ℕ) ≤ SmallModAP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      let v := t.data (start + i)
      cubicTest2 q v false (lowerLine rq s) (upperLine rq s n) (shortLine K s false) (SmallModAP.nodeBin q s) (n - 1) &&
      cubicTest2 q v true (lowerLine rq s) (upperLine rq s n) (shortLine K s true) (SmallModAP.nodeBin q s) (n - 1))

def fastRangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :=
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
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ 9500000000000 ∧ (SmallModAP.rate q : ℕ) ≤ j) &&
    DistinctRegisters.rows t start (stop + 1 - start) (fun reg =>
      cubicTest2 q reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTest2 q reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTests2_eq (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :
    fastRangeTests2 q K t s n = rangeTests2 q K t s n := by
  simp only [fastRangeTests2, DistinctRegisters.rows_eq, ClassProduct.force_eq, FastEnd.value_eq]
  rfl

def extent2 (q p : ℕ) := min 64 (SmallModAP.cellCount q - 64 * p)

def pageTest2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTests2 q K t (64 * (p + j)) (extent2 q (p + j))

abbrev PageOK2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTests2 q K t (64 * j) (extent2 q j) = true

theorem page_ok2 {q p n : ℕ} {K : ℕ → ℕ} {t : Table (SmallModAP.refMod q)}
    (ok : pageTest2 q K t p n = true) : PageOK2 q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTests2_eq, Nat.add_sub_of_le lo] using v

theorem page_join2 {q s n m : ℕ} {K : ℕ → ℕ} {t : Table (SmallModAP.refMod q)}
    (l : PageOK2 q K t s n) (r : PageOK2 q K t (s + n) m) : PageOK2 q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem rangeTests2_sound {q s n i : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : Table (SmallModAP.refMod q))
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
  have hx_le : x ≤ 9500000000000 := xy.trans (B.2.trans top)
  have hy_le : y ≤ 9500000000000 := B.2.trans top
  have sbl := (splitBox2 (a := a) hm t hx_le bl).1
  have sbu := (splitBox2 (a := a) hm t hy_le bu).2
  have hok := test_mono2 (by positivity : (0 : ℤ) ≤ SmallModAP.fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) (by positivity : (0 : ℤ) ≤ 3361 * ((ju : ℤ) + 1))
    hlo hhi htest
  unfold checked2
  rw [SmallModAP.node_eq_ref hm, SmallModAP.node_eq_ref hm]
  have hsi : s + i + 1 = s + (i + 1) := by omega
  rw [hsi]
  refine ⟨ge.trans A.1, xy, hy_le, ?_⟩
  change CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) (logBin (SmallModAP.rate q) y) x y
    (box2 q a x).lo (box2 q a y).hi = true
  rw [bu, sbl, sbu]
  exact hok

noncomputable def knotGrid2 {q : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : Table (SmallModAP.refMod q))
    (pins : Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (all : PageOK2 q K t 0 ((SmallModAP.cellCount q + 63) / 64)) :
    Grid2 q 0 (SmallModAP.cellCount q) := by
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have length : n ≤ 64 * 2 ^ 13 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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
-- 4. SharedPins (covering max cellCount for rate 2^19, 2^18, 2^17)
-- ============================================================================
namespace SmallModAP.SharedPins
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.Registers PrimePowerAP.GridTree PrimePowerAP.Thresholds PrimePowerAP.RangeEnvelope

private theorem separated2 {r j : ℕ} (hm : PrimePowerAP.HistBank.Good r) (hj : Mesh.startBin r ≤ j) :
    ideal (Mesh.rate r) j < ideal (Mesh.rate r) (j + 1) := by
  let R := Mesh.rate r
  let Y := Real.exp ((j : ℝ) / (R : ℕ))
  have rp : (0 : ℝ) < (R : ℕ) := Nat.cast_pos.mpr R.2
  have base : scale * (R : ℕ) ≤ (atIndex (Mesh.seed r) (Mesh.startBin r)).1 := by
    rw [← quick_eq]
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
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

private abbrev T := Tiles
private theorem tb {r s n : ℕ} (h : testTiles r s n = true := by decide +kernel) : T r s n := tileBatch h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b0 : T 9 56588 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b1 : T 9 56684 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b2 : T 9 56780 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b3 : T 9 56876 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b4 : T 9 56972 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b5 : T 9 57068 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b6 : T 9 57164 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b7 : T 9 57260 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b8 : T 9 57356 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b9 : T 9 57452 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b10 : T 9 57548 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b11 : T 9 57644 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b12 : T 9 57740 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b13 : T 9 57836 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b14 : T 9 57932 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b15 : T 9 58028 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b16 : T 9 58124 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b17 : T 9 58220 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b18 : T 9 58316 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b19 : T 9 58412 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b20 : T 9 58508 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b21 : T 9 58604 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b22 : T 9 58700 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b23 : T 9 58796 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b24 : T 9 58892 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b25 : T 9 58988 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b26 : T 9 59084 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b27 : T 9 59180 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b28 : T 9 59276 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b29 : T 9 59372 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b30 : T 9 59468 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b31 : T 9 59564 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b32 : T 9 59660 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b33 : T 9 59756 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b34 : T 9 59852 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b35 : T 9 59948 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b36 : T 9 60044 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b37 : T 9 60140 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b38 : T 9 60236 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b39 : T 9 60332 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b40 : T 9 60428 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b41 : T 9 60524 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b42 : T 9 60620 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b43 : T 9 60716 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b44 : T 9 60812 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b45 : T 9 60908 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b46 : T 9 61004 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b47 : T 9 61100 59 := tb
private theorem u19b0 : T 9 56588 192 := tileJoin t19b0 t19b1
private theorem u19b1 : T 9 56780 192 := tileJoin t19b2 t19b3
private theorem u19b2 : T 9 56972 192 := tileJoin t19b4 t19b5
private theorem u19b3 : T 9 57164 192 := tileJoin t19b6 t19b7
private theorem u19b4 : T 9 57356 192 := tileJoin t19b8 t19b9
private theorem u19b5 : T 9 57548 192 := tileJoin t19b10 t19b11
private theorem u19b6 : T 9 57740 192 := tileJoin t19b12 t19b13
private theorem u19b7 : T 9 57932 192 := tileJoin t19b14 t19b15
private theorem u19b8 : T 9 58124 192 := tileJoin t19b16 t19b17
private theorem u19b9 : T 9 58316 192 := tileJoin t19b18 t19b19
private theorem u19b10 : T 9 58508 192 := tileJoin t19b20 t19b21
private theorem u19b11 : T 9 58700 192 := tileJoin t19b22 t19b23
private theorem u19b12 : T 9 58892 192 := tileJoin t19b24 t19b25
private theorem u19b13 : T 9 59084 192 := tileJoin t19b26 t19b27
private theorem u19b14 : T 9 59276 192 := tileJoin t19b28 t19b29
private theorem u19b15 : T 9 59468 192 := tileJoin t19b30 t19b31
private theorem u19b16 : T 9 59660 192 := tileJoin t19b32 t19b33
private theorem u19b17 : T 9 59852 192 := tileJoin t19b34 t19b35
private theorem u19b18 : T 9 60044 192 := tileJoin t19b36 t19b37
private theorem u19b19 : T 9 60236 192 := tileJoin t19b38 t19b39
private theorem u19b20 : T 9 60428 192 := tileJoin t19b40 t19b41
private theorem u19b21 : T 9 60620 192 := tileJoin t19b42 t19b43
private theorem u19b22 : T 9 60812 192 := tileJoin t19b44 t19b45
private theorem u19b23 : T 9 61004 155 := tileJoin t19b46 t19b47
private theorem u19b24 : T 9 56588 384 := tileJoin u19b0 u19b1
private theorem u19b25 : T 9 56972 384 := tileJoin u19b2 u19b3
private theorem u19b26 : T 9 57356 384 := tileJoin u19b4 u19b5
private theorem u19b27 : T 9 57740 384 := tileJoin u19b6 u19b7
private theorem u19b28 : T 9 58124 384 := tileJoin u19b8 u19b9
private theorem u19b29 : T 9 58508 384 := tileJoin u19b10 u19b11
private theorem u19b30 : T 9 58892 384 := tileJoin u19b12 u19b13
private theorem u19b31 : T 9 59276 384 := tileJoin u19b14 u19b15
private theorem u19b32 : T 9 59660 384 := tileJoin u19b16 u19b17
private theorem u19b33 : T 9 60044 384 := tileJoin u19b18 u19b19
private theorem u19b34 : T 9 60428 384 := tileJoin u19b20 u19b21
private theorem u19b35 : T 9 60812 347 := tileJoin u19b22 u19b23
private theorem u19b36 : T 9 56588 768 := tileJoin u19b24 u19b25
private theorem u19b37 : T 9 57356 768 := tileJoin u19b26 u19b27
private theorem u19b38 : T 9 58124 768 := tileJoin u19b28 u19b29
private theorem u19b39 : T 9 58892 768 := tileJoin u19b30 u19b31
private theorem u19b40 : T 9 59660 768 := tileJoin u19b32 u19b33
private theorem u19b41 : T 9 60428 731 := tileJoin u19b34 u19b35
private theorem u19b42 : T 9 56588 1536 := tileJoin u19b36 u19b37
private theorem u19b43 : T 9 58124 1536 := tileJoin u19b38 u19b39
private theorem u19b44 : T 9 59660 1499 := tileJoin u19b40 u19b41
private theorem u19b45 : T 9 56588 3072 := tileJoin u19b42 u19b43
private theorem u19b46 : T 9 56588 4571 := tileJoin u19b45 u19b44
theorem pins19 : Pins 9 (KnotGrid.origin 9) (292480 + 1) :=
  pins_of_tiles (r := 9) (N := 292480) (by decide) (by decide) u19b46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b0 : T 25 28294 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b1 : T 25 28390 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b2 : T 25 28486 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b3 : T 25 28582 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b4 : T 25 28678 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b5 : T 25 28774 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b6 : T 25 28870 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b7 : T 25 28966 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b8 : T 25 29062 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b9 : T 25 29158 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b10 : T 25 29254 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b11 : T 25 29350 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b12 : T 25 29446 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b13 : T 25 29542 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b14 : T 25 29638 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b15 : T 25 29734 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b16 : T 25 29830 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b17 : T 25 29926 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b18 : T 25 30022 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b19 : T 25 30118 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b20 : T 25 30214 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b21 : T 25 30310 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b22 : T 25 30406 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b23 : T 25 30502 83 := tb
private theorem u18b0 : T 25 28294 192 := tileJoin t18b0 t18b1
private theorem u18b1 : T 25 28486 192 := tileJoin t18b2 t18b3
private theorem u18b2 : T 25 28678 192 := tileJoin t18b4 t18b5
private theorem u18b3 : T 25 28870 192 := tileJoin t18b6 t18b7
private theorem u18b4 : T 25 29062 192 := tileJoin t18b8 t18b9
private theorem u18b5 : T 25 29254 192 := tileJoin t18b10 t18b11
private theorem u18b6 : T 25 29446 192 := tileJoin t18b12 t18b13
private theorem u18b7 : T 25 29638 192 := tileJoin t18b14 t18b15
private theorem u18b8 : T 25 29830 192 := tileJoin t18b16 t18b17
private theorem u18b9 : T 25 30022 192 := tileJoin t18b18 t18b19
private theorem u18b10 : T 25 30214 192 := tileJoin t18b20 t18b21
private theorem u18b11 : T 25 30406 179 := tileJoin t18b22 t18b23
private theorem u18b12 : T 25 28294 384 := tileJoin u18b0 u18b1
private theorem u18b13 : T 25 28678 384 := tileJoin u18b2 u18b3
private theorem u18b14 : T 25 29062 384 := tileJoin u18b4 u18b5
private theorem u18b15 : T 25 29446 384 := tileJoin u18b6 u18b7
private theorem u18b16 : T 25 29830 384 := tileJoin u18b8 u18b9
private theorem u18b17 : T 25 30214 371 := tileJoin u18b10 u18b11
private theorem u18b18 : T 25 28294 768 := tileJoin u18b12 u18b13
private theorem u18b19 : T 25 29062 768 := tileJoin u18b14 u18b15
private theorem u18b20 : T 25 29830 755 := tileJoin u18b16 u18b17
private theorem u18b21 : T 25 28294 1536 := tileJoin u18b18 u18b19
private theorem u18b22 : T 25 28294 2291 := tileJoin u18b21 u18b20
theorem pins18 : Pins 25 (KnotGrid.origin 25) (146560 + 1) :=
  pins_of_tiles (r := 25) (N := 146560) (by decide) (by decide) u18b22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b0 : T 49 14147 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b1 : T 49 14243 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b2 : T 49 14339 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b3 : T 49 14435 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b4 : T 49 14531 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b5 : T 49 14627 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b6 : T 49 14723 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b7 : T 49 14819 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b8 : T 49 14915 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b9 : T 49 15011 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b10 : T 49 15107 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b11 : T 49 15203 91 := tb
private theorem u17b0 : T 49 14147 192 := tileJoin t17b0 t17b1
private theorem u17b1 : T 49 14339 192 := tileJoin t17b2 t17b3
private theorem u17b2 : T 49 14531 192 := tileJoin t17b4 t17b5
private theorem u17b3 : T 49 14723 192 := tileJoin t17b6 t17b7
private theorem u17b4 : T 49 14915 192 := tileJoin t17b8 t17b9
private theorem u17b5 : T 49 15107 187 := tileJoin t17b10 t17b11
private theorem u17b6 : T 49 14147 384 := tileJoin u17b0 u17b1
private theorem u17b7 : T 49 14531 384 := tileJoin u17b2 u17b3
private theorem u17b8 : T 49 14915 379 := tileJoin u17b4 u17b5
private theorem u17b9 : T 49 14147 768 := tileJoin u17b6 u17b7
private theorem u17b10 : T 49 14147 1147 := tileJoin u17b9 u17b8
theorem pins17 : Pins 49 (KnotGrid.origin 49) (73344 + 1) :=
  pins_of_tiles (r := 49) (N := 73344) (by decide) (by decide) u17b10

private theorem pins_mono {r orig N M : ℕ} (h : Pins r orig (M + 1)) (hle : N ≤ M) :
    Pins r orig (N + 1) :=
  fun v lo hi => h v lo (by omega)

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
