import json, re

params = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"))
qs = [int(k) for k in params.keys()]
cases = " | ".join(["rfl"] * len(qs))
direct_qs = [12, 16, 19, 20, 23, 24, 28, 29]
direct_cases = " | ".join(["rfl"] * len(direct_qs))

src = open("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task1e6f865cb896baafce502f88/BridgeAndCheck.lean").read()

# 1. Replace imports
old_imports = """import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Analytic
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.R17Registers
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.GroupC2Cm"""

new_imports = """import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.AnalyticWheel
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.RegistersExt
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll"""

assert old_imports in src
src = src.replace(old_imports, new_imports, 1)

# 2. Add sharp_bounds_pow4 helper right before NodeCert2
sharp_helper = """
namespace SmallModAP.SharpPow4
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Density PrimePowerAP.Long PrimePowerAP.SharpLong PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.Moebius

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
    simpa only [hmod, Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w := wheel) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB) (ratio_small hB hdp xp power)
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
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := total_pow4 hq hdiv ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f; rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end SmallModAP.SharpPow4
"""

src = src.replace("namespace CompositeAP.NodeCert2", sharp_helper + "\nnamespace SmallModAP.NodeCert2", 1)

# 3. Global namespace and identifier renames
replacements = [
    ("CompositeAP.Group2", "SmallModAP.Group30"),
    ("CompositeAP.HistBank2", "SmallModAP.HistBank30"),
    ("CompositeAP.PackedPower2", "SmallModAP.PackedPower30"),
    ("CompositeAP.ScalarLayers2", "SmallModAP.ScalarLayers30"),
    ("CompositeAP.ClassProduct2", "SmallModAP.ClassProduct30"),
    ("CompositeAP.NodeMoments2", "SmallModAP.NodeMoments30"),
    ("CompositeAP.SignedRows2", "SmallModAP.SignedRows30"),
    ("CompositeAP.", "SmallModAP."),
    ("Family2", "Family30"),
    ("Rows2", "Rows30"),
    ("Scalar2", "Scalar30"),
    ("Block2", "Block30"),
    ("aggregate2_eq", "aggregate30_eq"),
    ("aggregate2", "aggregate30"),
    ("atNode2_le", "atNode30_le"),
    ("atNode2", "atNode30"),
    ("signed2", "signed30"),
    ("startBinAt2", "startBinAt30"),
    ("e2 ", "e30 "),
    ("hist2 ", "hist30 "),
    ("hist2_eq", "hist30_eq"),
    ("gap2 ", "gap30_direct "),
    ("edge_gt_one2", "edge_gt_one30"),
    ("fits_bytes2", "fits_bytes30_direct"),
    ("9500000000000", "11200000000000"),
    ("9500", "11200"),
]
for old, new in replacements:
    src = src.replace(old, new)

# 4. Fix Table -> TableExt with maxN parameter!
# In CellPages2, replace `t : Table (SmallModAP.refMod q)` with `{maxN : ℕ} (t : RegistersExt.TableExt (SmallModAP.refMod q) maxN)`
# Actually even simpler: define `maxReg : ℕ → ℕ | 9 => 11200 | 25 => 10300 | _ => 9500`!
# Wait: then `Table30 q := RegistersExt.TableExt (SmallModAP.refMod q) (maxReg (SmallModAP.refMod q))`!
# Let's check: for q=3,4,5,12 (refMod=9): threshold <= 11.13e12, node(cellCount) <= 11.14e12 <= 11200 * 10^9!
# For q=7,8,11,16,19,20,23,24,28,29 (refMod=25): threshold <= 10.21e12, node(cellCount) <= 10.22e12 <= 10300 * 10^9!
# For q=13,17 (refMod=49): threshold <= 9.33e12, node(cellCount) <= 9.34e12 <= 9500 * 10^9!
src = src.replace(
    "namespace SmallModAP.CellPages2\n",
    """namespace SmallModAP.CellPages2
def maxReg : ℕ → ℕ
  | 9 => 11200
  | 25 => 10300
  | _ => 9500

abbrev RegTable (q : ℕ) := SmallModAP.RegistersExt.TableExt (SmallModAP.refMod q) (maxReg (SmallModAP.refMod q))

def regTable (q : ℕ) : RegTable q :=
  match h : SmallModAP.refMod q with
  | 9 => SmallModAP.RegistersExt.table9
  | 25 => SmallModAP.RegistersExt.table25
  | 49 => SmallModAP.RegistersExt.table49
  | _ => SmallModAP.RegistersExt.table49
""",
    1
)
src = src.replace("Table (SmallModAP.refMod q)", "RegTable q")

# 5. Fix sound2: sharp_bounds -> SharpPow4.sharp_bounds_pow4, modulus_dvd_wheel -> modulus_dvd_wheel4, totient list
totient_shows = ", ".join(f"show Nat.totient {q} = {params[str(q)]['phi']} by decide" for q in qs)
old_hD = """    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
        Rank.denominator, SmallModAP.allowance,
        show Nat.totient 15 = 8 by decide, show Nat.totient 21 = 12 by decide,
        show Nat.totient 33 = 20 by decide, show Nat.totient 35 = 24 by decide,
        show Nat.totient 39 = 24 by decide, show Nat.totient 45 = 24 by decide,
        show Nat.totient 51 = 32 by decide]"""
new_hD = f"""    rcases hm with {cases} <;>
      norm_num [SmallModAP.uniform, SmallModAP.endpointError, SmallModAP.errNum,
        Rank.denominator, SmallModAP.allowance, {totient_shows}]"""
assert old_hD in src, "old_hD not found"
src = src.replace(old_hD, new_hD, 1)

src = src.replace("have h := sharp_bounds (q := q)", "have h := SmallModAP.SharpPow4.sharp_bounds_pow4 (q := q)")
src = src.replace("SmallModAP.modulus_dvd_wheel hm", "SmallModAP.modulus_dvd_wheel4 hm")

# Fix splitBox2: hx : x ≤ maxReg (SmallModAP.refMod q) * 1000000000
src = src.replace(
    "(t : RegTable q) (hx : x ≤ 11200000000000)",
    "(t : RegTable q) (hx : x / cap ≤ maxReg (SmallModAP.refMod q))"
)
src = src.replace("have hb : x / cap ≤ 11200 := Nat.div_le_div_right hx", "have hb := hx")
# Also fix any remaining 7-way rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
# In SwarG2 and CompositeBand, replace SmallModAP.Good q with DirectMod q!
swar_idx = src.index("namespace SmallModAP.SwarG2")
part1 = src[:swar_idx]
part2 = src[swar_idx:]

part1 = part1.replace("rfl | rfl | rfl | rfl | rfl | rfl | rfl", cases)
# In part1, fix `have xu : x ≤ 11200000000000` and `x / cap ≤ maxReg (SmallModAP.refMod q)`
part1 = part1.replace(
    "have hb : SmallModAP.node q i ≤ 11200000000000",
    "have hb : SmallModAP.node q i ≤ maxReg (SmallModAP.refMod q) * 1000000000"
)
# Check how rangeTests2_sound calls splitBox2!

# 6. Replace SwarG2 tables (km4, mm4, km2, mm2, km1, mm1) for direct_qs = [12, 16, 19, 20, 23, 24, 28, 29]
old_masks = part2[part2.index("def km4 : ℕ → ℕ"):part2.index("def step2 (s km mm x : ℕ)")]
new_masks = """def km4 : ℕ → ℕ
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

"""
# Note: 255 + (255 << 128) = 86772003564839308183160524895100893921535? Let's verify in Python!
assert 255 + (255 << 128) == 86772003564839308183160524895100893921535
part2 = part2.replace(old_masks, new_masks, 1)

# In part2, replace SmallModAP.Good q with DirectMod q (since SwarG2 / CompositeBand only run on direct_qs!)
part2 = part2.replace("SmallModAP.Good q", "SmallModAP.HistBank30.DirectMod q")
part2 = part2.replace("rfl | rfl | rfl | rfl | rfl | rfl | rfl", direct_cases)
part2 = part2.replace("edge_gt_one30 hm", "edge_gt_one30 (direct_good hm)")

out_path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task4965c3c4fedf336e1b44af7d/BridgeAndCheck.lean"
full = part1 + part2
with open(out_path, "w") as f:
    f.write(full)
print(f"Wrote {out_path}: {len(full)} bytes")
