import json, math

gc = json.load(open("data/group_cyclo_a905.json"))
plans1128 = json.load(open("data/plans_a905.json"))

groups = {int(k): v for k, v in gc["groups"].items()}
GOOD = [11, 13, 17, 19, 23, 29, 31, 37, 41]
groups = {q: groups[q] for q in GOOD}
coord_words = {int(k): v for k, v in gc["coord_words"].items()}
qs = sorted(groups.keys())
cases = " | ".join(["rfl"] * len(qs))
def _divisors(n):
    return sorted({d for d in range(1, n + 1) if n % d == 0})
all_d = sorted({d for q in qs for d in _divisors(groups[q][2])})
d_cases = " | ".join(["rfl"] * len(all_d))
all_m = sorted({groups[q][2] for q in qs})
m_cases = " | ".join(["rfl"] * len(all_m))
shapes = sorted({(groups[q][0], groups[q][1], groups[q][2]) for q in qs})
shape_cases = " | ".join(["rfl"] * len(shapes))

def totient(n):
    r, d, t = n, 2, n
    while d*d <= t:
        if t % d == 0:
            while t % d == 0: t //= d
            r -= r // d
        d += 1
    if t > 1: r -= r // t
    return r

def mu(n):
    c, d, t = 0, 2, n
    while d*d <= t:
        if t % d == 0:
            t //= d
            if t % d == 0: return 0
            c += 1
        d += 1
    if t > 1: c += 1
    return -1 if c % 2 else 1

def ramanujan_coeff(d, x):
    g = math.gcd(d, x)
    return mu(d // g) * (totient(d) // totient(d // g))

def ramanujan_entry(m, d, c, b):
    diff = (c + m - b) % m
    return ramanujan_coeff(d, diff)

def sign_bit(p, s):
    return -1 if (p and (s % 2 == 1)) else 1

def tag_of(p1, p2, d):
    return 4 * d + (2 if p1 else 0) + (1 if p2 else 0)

# Extract plan8, plan12, plan16 directly from Task1e6f86/AlgebraC2Cm.lean
alg_src = open("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task1e6f865cb896baafce502f88/AlgebraC2Cm.lean").read()
# Get lines 293..458 of AlgebraC2Cm.lean
alg_lines = alg_src.splitlines()
plans_8_12_16 = "\n".join(alg_lines[292:458])

out = []
out.append("""import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.CycloAlg
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll

namespace SmallModAP.Cyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.ComponentCyclo PrimePowerAP.RamanujanWeights
open SmallModAP.Group30 SmallModAP.PackedPower30
""")

out.append("abbrev Supported30 (d : ℕ) := " + " ∨ ".join(f"d = {d}" for d in all_d))
out.append("abbrev CycAllowed (m : ℕ) := " + " ∨ ".join(f"m = {m}" for m in all_m))
out.append("abbrev ShapeAllowed (s1 s2 s3 : ℕ) := " +
           " ∨ ".join(f"(s1 = {a} ∧ s2 = {b} ∧ s3 = {c})" for (a, b, c) in shapes))
out.append("")
out.append("def coordinateWord30 : ℕ → ℕ")
for d in all_d:
    out.append(f"  | {d} => {coord_words[d]}")
out.append("  | _ => 0")
out.append("")
out.append(f"""def baseCoord (d r e : ℕ) : ℤ := digit (coordinateWord30 d) (r * d + Nat.mod e d)
def signBit (p : Bool) (s : ℕ) : ℤ := if p && decide (Nat.mod s 2 = 1) then -1 else 1
def coord30 (q : ℕ) (p1 p2 : Bool) (d r c : ℕ) : ℤ :=
  signBit p1 (c1 q c) * signBit p2 (c2 q c) * baseCoord d r (c3 q c)

def entry30 (s2 s3 : ℕ) (p1 p2 : Bool) (d c b : ℕ) : ℤ :=
  signBit p1 (c / (s2 * s3) + b / (s2 * s3)) *
  signBit p2 (Nat.mod (c / s3) s2 + Nat.mod (b / s3) s2) *
  RamanujanWeights.entry s3 d (Nat.mod c s3) (Nat.mod b s3)

theorem supported_cyc_dvd {{m d : ℕ}} (hm : CycAllowed m) (hd : d ∣ m) : Supported30 d := by
  have hmem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd, by rcases hm with {m_cases} <;> decide⟩
  have hall : ∀ e ∈ m.divisors, Supported30 e := by
    rcases hm with {m_cases} <;> unfold Supported30 <;> decide +kernel
  exact hall d hmem

theorem good_cyc {{q : ℕ}} (hq : SmallModAP.Good q) : CycAllowed (s3 q) := by
  rcases hq with {cases} <;> unfold CycAllowed <;> decide

theorem good_shape {{q : ℕ}} (hq : SmallModAP.Good q) : ShapeAllowed (s1 q) (s2 q) (s3 q) := by
  rcases hq with {cases} <;> unfold ShapeAllowed <;> decide

private theorem nmod_mod (a n : ℕ) : Nat.mod (Nat.mod a n) n = Nat.mod a n := Nat.mod_mod a n
private theorem nmod_dvd {{m d : ℕ}} (a : ℕ) (hd : d ∣ m) : Nat.mod (Nat.mod a m) d = Nat.mod a d := Nat.mod_mod_of_dvd a hd
private theorem nadd_mod (a b n : ℕ) : Nat.mod (a + b) n = Nat.mod (Nat.mod a n + Nat.mod b n) n := Nat.add_mod a b n
private theorem nadd_mod_left (a b n : ℕ) : Nat.mod (Nat.mod a n + b) n = Nat.mod (a + b) n := Nat.mod_add_mod a n b
private theorem nadd_self_mod (a n : ℕ) : Nat.mod (a + n) n = Nat.mod a n := Nat.add_mod_right a n
private theorem nadd_mul_mod_self_left (a b c : ℕ) : Nat.mod (a + b * c) b = Nat.mod a b := Nat.add_mul_mod_self_left a b c
private theorem nmul_add_mod (a b c : ℕ) : Nat.mod (a * b + c) b = Nat.mod c b := by
  rw [Nat.add_comm]; exact Nat.add_mul_mod_self_right c a b
private theorem nmod_lt_eq {{a n : ℕ}} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h
private theorem nmod_lt (a : ℕ) {{n : ℕ}} (hn : 0 < n) : Nat.mod a n < n := Nat.mod_lt a hn

private theorem baseCoord_mod {{m d : ℕ}} (hd : d ∣ m) (r e : ℕ) :
    baseCoord d r (Nat.mod e m) = baseCoord d r e := by
  unfold baseCoord; rw [nmod_dvd _ hd]

private theorem signBit_add (p : Bool) (a b : ℕ) :
    signBit p (Nat.mod (a + b) 2) = signBit p a * signBit p b := by
  have ha : Nat.mod a 2 < 2 := nmod_lt a (by decide)
  have hb : Nat.mod b 2 < 2 := nmod_lt b (by decide)
  have hab : Nat.mod (Nat.mod (a + b) 2) 2 = Nat.mod (Nat.mod a 2 + Nat.mod b 2) 2 := by
    rw [nmod_mod, nadd_mod]
  unfold signBit; rw [hab]
  cases p <;> interval_cases (Nat.mod a 2) <;> interval_cases (Nat.mod b 2) <;> decide

private theorem signBit_plain (p : Bool) (a b : ℕ) :
    signBit p (a + b) = signBit p a * signBit p b := by
  have h : signBit p (a + b) = signBit p (Nat.mod (a + b) 2) := by unfold signBit; rw [nmod_mod]
  exact h.trans (signBit_add p a b)

private theorem signBit_false (a : ℕ) : signBit false a = 1 := rfl

theorem baseCoord_eq_coord (d r e : ℕ) : baseCoord d r e = CycloAlg.coord d r e := by
  unfold baseCoord CycloAlg.coord coordinateWord30 CycloAlg.coordinateWord
    PrimePowerAP.ComponentCyclo.digit SmallModAP.CycloAlg.digit
  rfl

set_option maxHeartbeats 0 in
private theorem baseMult_table {{d : ℕ}} (hd : Supported30 d) :
    0 < d ∧
    (∀ r : Fin d.totient, ∀ a b : Fin d,
      baseCoord d r.val (a.val + b.val) =
        ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
          baseCoord d r.val (i + j) * baseCoord d i a.val * baseCoord d j b.val) ∧
    (∀ c b : Fin d,
      RamanujanWeights.coefficient d (Nat.mod (c.val + d - b.val) d) =
        ∑ j ∈ range d.totient,
          RamanujanWeights.coefficient d (Nat.mod (c.val + d - j) d) * baseCoord d j b.val) := by
  have hd' : CycloAlg.Supported d := by rcases hd with {d_cases} <;> decide
  refine ⟨by rcases hd with {d_cases} <;> decide, ?_, ?_⟩
  · intro r a b
    simp only [baseCoord_eq_coord]
    rw [show CycloAlg.coord d r.val (a.val + b.val) =
        CycloAlg.coord d r.val (Nat.mod (a.val + b.val) d) from by
      unfold CycloAlg.coord
      exact (congrArg (fun x => CycloAlg.digit (CycloAlg.coordinateWord d) (r.val * d + x))
        (Nat.mod_mod (a.val + b.val) d)).symm]
    exact CycloAlg.coordinate_mul (d := d) hd' (dvd_refl d) r.isLt a.val b.val
  · rcases hd with {d_cases} <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cycDiag {{m : ℕ}} (hm : CycAllowed m) :
    ∀ c b : Fin m, (∑ d ∈ m.divisors, RamanujanWeights.entry m d c.val b.val) = if c.val = b.val then (m : ℤ) else 0 := by
  rcases hm with {m_cases} <;> decide +kernel

private theorem ramanujan_mod_dvd (d x : ℕ) :
    RamanujanWeights.coefficient d x = RamanujanWeights.coefficient d (Nat.mod x d) := by
  unfold RamanujanWeights.coefficient
  have hg : Nat.gcd d x = Nat.gcd d (Nat.mod x d) := (Nat.gcd_rec d x).trans (Nat.gcd_comm _ d)
  rw [hg]

private theorem entry_mod_dvd {{m d c b : ℕ}} (hd : d ∣ m) (hc : c < m) (hb : b < m) :
    RamanujanWeights.entry m d c b = RamanujanWeights.coefficient d (Nat.mod (Nat.mod c d + d - Nat.mod b d) d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  unfold RamanujanWeights.entry RamanujanWeights.diff
  rw [ramanujan_mod_dvd, nmod_dvd _ hd]
  apply congrArg (RamanujanWeights.coefficient d)
  obtain ⟨k, rfl⟩ := hd
  have hb_le : b ≤ c + d * k := by omega
  have hmod_b : Nat.mod b d < d := nmod_lt b hd0
  have hadd : (c + d * k - b) + b = c + d * k := Nat.sub_add_cancel hb_le
  have hadd2 : (Nat.mod c d + d - Nat.mod b d) + Nat.mod b d = Nat.mod c d + d := by omega
  have eq1 : Nat.mod ((c + d * k - b) + b) d = Nat.mod c d := by
    rw [hadd, nadd_mul_mod_self_left]
  have eq2 : Nat.mod ((Nat.mod c d + d - Nat.mod b d) + Nat.mod b d) d = Nat.mod c d := by
    rw [hadd2, nadd_self_mod, nmod_mod]
  have l1 := nmod_lt (c + d * k - b) hd0
  have l2 := nmod_lt (Nat.mod c d + d - Nat.mod b d) hd0
  set u := Nat.mod (c + d * k - b) d
  set v := Nat.mod (Nat.mod c d + d - Nat.mod b d) d
  set r := Nat.mod b d
  have h_ur : Nat.mod (u + r) d = Nat.mod c d := by dsimp [u, r]; rw [← nadd_mod, eq1]
  have h_vr : Nat.mod (v + r) d = Nat.mod c d := by dsimp [v, r]; rw [nadd_mod_left, eq2]
  have fold (x : ℕ) (hx : x < d + d) : Nat.mod x d = if x < d then x else x - d := by
    split_ifs with h
    · exact nmod_lt_eq h
    · have e : x = (x - d) + d := by omega
      rw [show Nat.mod x d = Nat.mod ((x - d) + d) d by rw [← e], nadd_self_mod, nmod_lt_eq (by omega)]
  have hu' := fold (u + r) (by omega)
  have hv' := fold (v + r) (by omega)
  rw [h_ur] at hu'; rw [h_vr] at hv'
  split_ifs at hu' hv' <;> omega

structure Table30 (q : ℕ) (p1 p2 : Bool) (d : ℕ) where
  coord : ℕ → ℕ → ℤ
  mult : ∀ r < d.totient, ∀ a < size q, ∀ b < size q,
    coord r (op q a b) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        baseCoord d r (i + j) * coord i a * coord j b
  trace : ∀ c < size q, ∀ b < size q,
    entry30 (s2 q) (s3 q) p1 p2 d c b =
      ∑ j ∈ range d.totient, entry30 (s2 q) (s3 q) p1 p2 d c j * coord j b

private theorem coord_op_decomp {{q a b : ℕ}} (hm : SmallModAP.Good q) :
    c1 q (op q a b) = Nat.mod (c1 q a + c1 q b) (s1 q) ∧
    c2 q (op q a b) = Nat.mod (c2 q a + c2 q b) (s2 q) ∧
    c3 q (op q a b) = Nat.mod (c3 q a + c3 q b) (s3 q) := by
  have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hm with {cases} <;> decide
  set x1 := Nat.mod (c1 q a + c1 q b) (s1 q)
  set x2 := Nat.mod (c2 q a + c2 q b) (s2 q)
  set x3 := Nat.mod (c3 q a + c3 q b) (s3 q)
  have hx2 : x2 < s2 q := Nat.mod_lt _ hs.2.1
  have hx3 : x3 < s3 q := Nat.mod_lt _ hs.2.2
  have h23 : x2 * s3 q + x3 < s2 q * s3 q := by
    have : (x2 + 1) * s3 q ≤ s2 q * s3 q := Nat.mul_le_mul_right _ hx2
    linarith
  have hop : op q a b = x1 * (s2 q * s3 q) + (x2 * s3 q + x3) := by unfold op; ring
  have hdiv23 : op q a b / (s2 q * s3 q) = x1 := by
    rw [hop, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hs.2.1 hs.2.2), Nat.div_eq_of_lt h23, Nat.zero_add]
  have hdiv3 : op q a b / s3 q = x1 * s2 q + x2 := by
    have hop2 : op q a b = (x1 * s2 q + x2) * s3 q + x3 := by rw [hop]; ring
    rw [hop2, Nat.add_comm, Nat.add_mul_div_right _ _ hs.2.2, Nat.div_eq_of_lt hx3, Nat.zero_add]
  have hmod3 : Nat.mod (op q a b) (s3 q) = x3 := by
    have hop2 : op q a b = (x1 * s2 q + x2) * s3 q + x3 := by rw [hop]; ring
    rw [hop2, nmul_add_mod, nmod_lt_eq hx3]
  refine ⟨hdiv23, ?_, hmod3⟩
  unfold c2; rw [hdiv3, nmul_add_mod, nmod_lt_eq hx2]

def ValidParity (s : ℕ) (p : Bool) : Prop := p = false ∨ s = 2

def table30 {{q d : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
    (hd : d ∣ s3 q) : Table30 q p1 p2 d where
  coord := coord30 q p1 p2 d
  mult := by
    have hsup := supported_cyc_dvd (good_cyc hq) hd
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with {cases} <;> decide
    obtain ⟨hd0, hbm, _⟩ := baseMult_table hsup
    intro r hr a ha b hb
    obtain ⟨hc1, hc2, hc3⟩ := coord_op_decomp (a := a) (b := b) hq
    have hs1 : signBit p1 (c1 q (op q a b)) = signBit p1 (c1 q a) * signBit p1 (c1 q b) := by
      rw [hc1]
      rcases hp1 with rfl | h2
      · simp [signBit_false]
      · rw [h2]; exact signBit_add p1 _ _
    have hs2 : signBit p2 (c2 q (op q a b)) = signBit p2 (c2 q a) * signBit p2 (c2 q b) := by
      rw [hc2]
      rcases hp2 with rfl | h2
      · simp [signBit_false]
      · rw [h2]; exact signBit_add p2 _ _
    have hbc : baseCoord d r (c3 q a + c3 q b) = baseCoord d r (Nat.mod (c3 q a) d + Nat.mod (c3 q b) d) := by
      unfold baseCoord; rw [nadd_mod]
    have hbm_ab := hbm ⟨r, hr⟩ ⟨Nat.mod (c3 q a) d, nmod_lt _ hd0⟩ ⟨Nat.mod (c3 q b) d, nmod_lt _ hd0⟩
    dsimp only at hbm_ab
    have hbc_a (i : ℕ) : baseCoord d i (Nat.mod (c3 q a) d) = baseCoord d i (c3 q a) := by
      unfold baseCoord; rw [nmod_mod]
    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (c3 q b) d) = baseCoord d j (c3 q b) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_a, hbc_b] at hbm_ab
    unfold coord30
    rw [hs1, hs2, hc3, baseCoord_mod hd, hbc, hbm_ab]
    simp only [Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  trace := by
    have hsup := supported_cyc_dvd (good_cyc hq) hd
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with {cases} <;> decide
    obtain ⟨hd0, _, hbt⟩ := baseMult_table hsup
    intro c hc b hb
    let m := s3 q
    have hdm : d ≤ m := Nat.le_of_dvd hs.2.2 hd
    have hphim : d.totient ≤ m := (Nat.totient_le d).trans hdm
    have hbt_cb := hbt ⟨Nat.mod (Nat.mod c (s3 q)) d, nmod_lt _ hd0⟩ ⟨Nat.mod (Nat.mod b (s3 q)) d, nmod_lt _ hd0⟩
    dsimp only at hbt_cb
    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (Nat.mod b (s3 q)) d) = baseCoord d j (Nat.mod b (s3 q)) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_b] at hbt_cb
    unfold entry30 coord30 c1 c2 c3
    dsimp only
    rw [signBit_plain p1, signBit_plain p2,
      entry_mod_dvd (c := Nat.mod c (s3 q)) (b := Nat.mod b (s3 q)) hd (nmod_lt _ hs.2.2) (nmod_lt _ hs.2.2), hbt_cb]
    simp only [Finset.mul_sum]
    apply sum_congr rfl; intro j hj
    have hj_lt : j < s3 q := (mem_range.mp hj).trans_le hphim
    have hj_d : j < d := (mem_range.mp hj).trans_le (Nat.totient_le d)
    have hj_div3 : j / s3 q = 0 := Nat.div_eq_of_lt hj_lt
    have hj_div23 : j / (s2 q * s3 q) = 0 := Nat.div_eq_of_lt (hj_lt.trans_le (Nat.le_mul_of_pos_left _ hs.2.1))
    have hj_mod3 : Nat.mod j (s3 q) = j := nmod_lt_eq hj_lt
    have hj_mod_d : Nat.mod j d = j := nmod_lt_eq hj_d
    rw [hj_div23, hj_div3, hj_mod3,
      entry_mod_dvd hd (nmod_lt c hs.2.2) hj_lt, hj_mod_d]
    have h0 : Nat.mod 0 (s2 q) = 0 := rfl
    rw [h0, Nat.add_zero]
    ring

noncomputable def signedPoly30 {{q d : ℕ}} {{p1 p2 : Bool}} (A : Table30 q p1 p2 d) (j k : ℕ) : ℤ[X] :=
  ∑ v : Tuple HistTile.bound k, C (A.coord j (cls q (product v))) * X ^ index (bin30 q) v

private theorem interchange30 {{α β γ δ : Type*}} {{R : Type*}} [AddCommMonoid R]
    (I : Finset α) (J : Finset β) (U : Finset γ) (V : Finset δ) (f : α → β → γ → δ → R) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, f i j u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ I, ∑ j ∈ J, f i j u v := by
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, ∑ v ∈ V, ∑ j ∈ J, f i j u v := by
      apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro u _; exact sum_comm
    _ = ∑ u ∈ U, ∑ i ∈ I, ∑ v ∈ V, ∑ j ∈ J, f i j u v := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

theorem signedPoly30_add {{q d r : ℕ}} {{p1 p2 : Bool}} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d)
    (hr : r < d.totient) (a b : ℕ) :
    signedPoly30 A r (a + b) = ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
      C (baseCoord d r (i + j)) * (signedPoly30 A i a * signedPoly30 A j b) := by
  classical
  unfold signedPoly30
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom HistTile.bound) a b)
    (fun t : Tuple HistTile.bound (a + b) => (C (A.coord r (cls q (product t))) * X ^ index (bin30 q) t : ℤ[X])),
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [interchange30 (range d.totient) (range d.totient) (univ : Finset (Tuple HistTile.bound a))
    (univ : Finset (Tuple HistTile.bound b)) (fun i j u v =>
      C (baseCoord d r (i + j)) * ((C (A.coord i (cls q (product u))) * X ^ index (bin30 q) u) *
        (C (A.coord j (cls q (product v))) * X ^ index (bin30 q) v) : ℤ[X]))]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  have hp : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hl : index (bin30 q) (Fin.append u v) = index (bin30 q) u + index (bin30 q) v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  change C (A.coord r (cls q (product (Fin.append u v)))) * X ^ index (bin30 q) (Fin.append u v) = _
  rw [hp, hl, cls_mul hm (product_unit hm u) (product_unit hm v), A.mult r hr _ hu _ hv, pow_add]
  simp only [map_sum, map_mul, Finset.sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem signedPoly30_forward {{q d : ℕ}} {{p1 p2 : Bool}} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d) (j k : ℕ) :
    signedPoly30 A j k = ∑ c ∈ range (size q), C (A.coord j c) * (CP30 q k c).map (Nat.castRingHom ℤ) := by
  classical
  unfold signedPoly30 CP30 tuplePoly30
  simp only [Polynomial.map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_eq_single (cls q (product v))]
  · simp
  · intro c _ unequal; simp [Ne.symm unequal]
  · intro h; exact (h (mem_range.mpr (cls_spec hm (product_unit hm v)).1)).elim

theorem trace_poly30 {{q d c : ℕ}} {{p1 p2 : Bool}} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d) (hc : c < size q) (k : ℕ) :
    (∑ j ∈ range d.totient, C (entry30 (s2 q) (s3 q) p1 p2 d c j) * signedPoly30 A j k) =
      ∑ b ∈ range (size q), C (entry30 (s2 q) (s3 q) p1 p2 d c b) * (CP30 q k b).map (Nat.castRingHom ℤ) := by
  simp only [signedPoly30_forward hm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, A.trace c hc b (mem_range.mp hb)]

def paritySum (s : ℕ) (f : Bool → ℤ) : ℤ :=
  if s = 2 then f false + f true else f false

theorem diagonal30 {{s1 s2 s3 c b : ℕ}} (hs : ShapeAllowed s1 s2 s3)
    (hc : c < s1 * s2 * s3) (hb : b < s1 * s2 * s3) :
    (∑ d ∈ s3.divisors, paritySum s1 (fun p1 => paritySum s2 (fun p2 => entry30 s2 s3 p1 p2 d c b))) =
      if c = b then ((s1 * s2 * s3 : ℕ) : ℤ) else 0 := by
  have hm : CycAllowed s3 := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      unfold CycAllowed <;> decide
  have hpos : 0 < s1 ∧ 0 < s2 ∧ 0 < s3 := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have h12 : (s1 = 1 ∨ s1 = 2) ∧ (s2 = 1 ∨ s2 = 2) := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  set c1v := c / (s2 * s3); set b1v := b / (s2 * s3)
  set c2v := Nat.mod (c / s3) s2; set b2v := Nat.mod (b / s3) s2
  set c3v := Nat.mod c s3; set b3v := Nat.mod b s3
  have hc1 : c1v < s1 := Nat.div_lt_of_lt_mul (by linarith : c < s2 * s3 * s1)
  have hb1 : b1v < s1 := Nat.div_lt_of_lt_mul (by linarith : b < s2 * s3 * s1)
  have hc2 : c2v < s2 := Nat.mod_lt _ hpos.2.1
  have hb2 : b2v < s2 := Nat.mod_lt _ hpos.2.1
  have hps1 : paritySum s1 (fun p1 => signBit p1 (c1v + b1v)) = if c1v = b1v then (s1 : ℤ) else 0 := by
    rcases h12.1 with h | h <;> subst h
    · simp only [paritySum, signBit, Bool.false_and, ↓reduceIte]; have : c1v = 0 := by omega
      have : b1v = 0 := by omega; simp [this, ‹c1v = 0›]
    · simp only [paritySum, ↓reduceIte, signBit]
      interval_cases c1v <;> interval_cases b1v <;> decide
  have hps2 : paritySum s2 (fun p2 => signBit p2 (c2v + b2v)) = if c2v = b2v then (s2 : ℤ) else 0 := by
    rcases h12.2 with h | h <;> subst h
    · simp only [paritySum, signBit, Bool.false_and, ↓reduceIte]; have : c2v = 0 := by omega
      have : b2v = 0 := by omega; simp [this, ‹c2v = 0›]
    · simp only [paritySum, ↓reduceIte, signBit]
      interval_cases c2v <;> interval_cases b2v <;> decide
  have hfact : ∀ d ∈ s3.divisors,
      paritySum s1 (fun p1 => paritySum s2 (fun p2 => entry30 s2 s3 p1 p2 d c b)) =
      (paritySum s1 (fun p1 => signBit p1 (c1v + b1v))) *
      (paritySum s2 (fun p2 => signBit p2 (c2v + b2v))) *
      RamanujanWeights.entry s3 d c3v b3v := by
    intro d _
    unfold paritySum entry30
    split_ifs <;> ring
  rw [sum_congr rfl hfact, ← Finset.mul_sum, hps1, hps2,
    cycDiag hm ⟨c3v, nmod_lt c hpos.2.2⟩ ⟨b3v, nmod_lt b hpos.2.2⟩]
  have ec : c = c1v * (s2 * s3) + c2v * s3 + c3v := by
    have h1 := Nat.div_add_mod c s3
    have h2 := Nat.div_add_mod (c / s3) s2
    have h3 : c / (s2 * s3) = (c / s3) / s2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    dsimp [c1v, c2v, c3v]; rw [h3]; nlinarith
  have eb : b = b1v * (s2 * s3) + b2v * s3 + b3v := by
    have h1 := Nat.div_add_mod b s3
    have h2 := Nat.div_add_mod (b / s3) s2
    have h3 : b / (s2 * s3) = (b / s3) / s2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    dsimp [b1v, b2v, b3v]; rw [h3]; nlinarith
  by_cases h1 : c1v = b1v
  · by_cases h2 : c2v = b2v
    · by_cases h3 : c3v = b3v
      · have heq : c = b := by rw [ec, eb, h1, h2, h3]
        simp only [h1, h2, h3, heq, ite_true, Nat.cast_mul]
      · have hne : c ≠ b := fun h => h3 (by simp [c3v, b3v, h])
        simp only [h1, h2, h3, hne, ite_true, ite_false, mul_zero]
    · have hne : c ≠ b := fun h => h2 (by simp [c2v, b2v, h])
      simp only [h1, h2, hne, ite_true, ite_false, mul_zero, zero_mul]
  · have hne : c ≠ b := fun h => h1 (by simp [c1v, b1v, h])
    simp only [h1, hne, ite_false, zero_mul]

end SmallModAP.Cyclo30

namespace SmallModAP.Plans30
open Finset PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.IntegerMixer PrimePowerAP.IntegerPlans
open SmallModAP.Cyclo30

private def readWeight (width data i : ℕ) := Nat.land (Nat.shiftRight data (width * i)) ((1 <<< width) - 1)
""")

out.append(plans_8_12_16)
out.append("")

# Emit plan11 and plan28
for d_str in ["11", "15", "18", "20", "28", "36", "40"]:
    pl = plans1128[d_str]
    d = pl["d"]
    phi = pl["phi"]
    N = pl["samples"]
    den = pl["den"]
    bw = pl["bit_w"]
    out.append(f"private def positive{d} : ℕ → ℕ")
    for r, hx in enumerate(pl["pos"]):
        out.append(f"  | {r} => {hx}")
    out.append("  | _ => 0")
    out.append(f"private def negative{d} : ℕ → ℕ")
    for r, hx in enumerate(pl["neg"]):
        out.append(f"  | {r} => {hx}")
    out.append("  | _ => 0")
    out.append(f"private def up{d} (r t : ℕ) := readWeight {bw} (positive{d} r) t")
    out.append(f"private def down{d} (r t : ℕ) := readWeight {bw} (negative{d} r) t")
    for r in range(phi):
        out.append("set_option maxHeartbeats 0 in")
        out.append(f"private theorem basis{d}r{r} : ∀ e : Fin {N},")
        out.append(f"    (weighted {N} (up{d} {r}) (fun t => t ^ e.val) : ℤ) - (weighted {N} (down{d} {r}) (fun t => t ^ e.val) : ℤ) =")
        out.append(f"      ({den} : ℤ) * baseCoord {d} {r} e.val := by decide +kernel")
    out.append(f"def plan{d} : IntegerMixer.Mixer (Nat.totient {d}) where")
    out.append(f"  samples := {N}")
    out.append(f"  den := {den}")
    out.append("  positive := by decide")
    out.append(f"  H := baseCoord {d}")
    out.append(f"  up := up{d}")
    out.append(f"  down := down{d}")
    out.append("  basis r hr e he := by")
    out.append(f"    change r < {phi} at hr")
    out.append(f"    change e < {N} at he")
    out.append("    interval_cases r")
    for r in range(phi):
        out.append(f"    · exact basis{d}r{r} ⟨e, he⟩")
    out.append("")

out.append("""def choosePlan30 (d : ℕ) (hd : Supported30 d) : {M : IntegerMixer.Mixer d.totient // M.H = baseCoord d} := by
  by_cases h1 : d = 1
  · subst h1; exact ⟨plan1, by funext r e; rfl⟩
  by_cases h2 : d = 2
  · subst h2; exact ⟨plan2, by funext r e; rfl⟩
  by_cases h3 : d = 3
  · subst h3; exact ⟨plan3, by funext r e; rfl⟩
  by_cases h4 : d = 4
  · subst h4; exact ⟨plan4, by funext r e; rfl⟩
  by_cases h5 : d = 5
  · subst h5; exact ⟨plan5, by funext r e; rfl⟩
  by_cases h6 : d = 6
  · subst h6; exact ⟨plan6, by funext r e; rfl⟩
  by_cases h7 : d = 7
  · subst h7; exact ⟨plan7, by funext r e; rfl⟩
  by_cases h8 : d = 8
  · subst h8; exact ⟨plan8, rfl⟩
  by_cases h9 : d = 9
  · subst h9; exact ⟨plan9, by funext r e; rfl⟩
  by_cases h11 : d = 11
  · subst h11; exact ⟨plan11, rfl⟩
  by_cases h12 : d = 12
  · subst h12; exact ⟨plan12, rfl⟩
  by_cases h14 : d = 14
  · subst h14; exact ⟨plan14, by funext r e; rfl⟩
  by_cases h16 : d = 16
  · subst h16; exact ⟨plan16, rfl⟩
  by_cases h28 : d = 28
  · subst h28; exact ⟨plan28, rfl⟩
  exact False.elim (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction)

noncomputable def planOf {q d : ℕ} (hq : SmallModAP.Good q) (hd : d ∣ Group30.s3 q) :
    IntegerMixer.Mixer d.totient :=
  (choosePlan30 d (supported_cyc_dvd (good_cyc hq) hd)).val

theorem planOf_H {q d : ℕ} (hq : SmallModAP.Good q) (hd : d ∣ Group30.s3 q) :
    (planOf hq hd).H = baseCoord d :=
  (choosePlan30 d (supported_cyc_dvd (good_cyc hq) hd)).property

end SmallModAP.Plans30
""")

# FactorCyclo30 (adapted from FactorCyclo2 in AlgebraC2Cm.lean)
out.append(f"""namespace SmallModAP.FactorCyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.ComponentCyclo
open PrimePowerAP.FactorMixer PrimePowerAP.FactorBasis PrimePowerAP.IntegerMixer
open PrimePowerAP.FactorMachine PrimePowerAP.FactorCyclo
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ScalarLayers30 SmallModAP.ClassProduct30
open SmallModAP.Cyclo30 SmallModAP.Plans30

def bits30 (q k : ℕ) := SmallModAP.width q * SmallModAP.span q k
def period30 (q k : ℕ) := FactorMixer.modulus (Group30.size q) (bits30 q k)
noncomputable def evaluation30 {{q d : ℕ}} {{p1 p2 : Bool}} (A : Table30 q p1 p2 d) (k r : ℕ) : ℤ :=
  (signedPoly30 A r k).eval ((2 ^ (SmallModAP.width q) : ℕ) : ℤ)

structure Layer30 {{q d : ℕ}} {{p1 p2 : Bool}} (A : Table30 q p1 p2 d) (k : ℕ) where
  data : Fin d.totient → ℕ
  valid : ∀ r : Fin d.totient, (data r : ℤ) ≡ evaluation30 A k r.val [ZMOD (period30 q k : ℤ)]

theorem size_pos {{q : ℕ}} (hq : SmallModAP.Good q) : 0 < Group30.size q := by
  rcases hq with {cases} <;> decide

private theorem period30_pos {{q : ℕ}} (hq : SmallModAP.Good q) (k : ℕ) : 0 < period30 q k :=
  Nat.mul_pos (size_pos hq) (Nat.two_pow_pos _)

noncomputable def initialWord30 {{q d : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :=
  let A := table30 hq p1 p2 hp1 hp2 hd
  let up := ∑ c ∈ range (size q), if A.coord r c = 1 then first.data c else 0
  let down := ∑ c ∈ range (size q), if A.coord r c = -1 then first.data c else 0
  FactorMixer.difference (size q) (bits30 q 1) up down

theorem initialWord30_eq {{q d : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :
    initialWord30 hq p1 p2 hp1 hp2 hd first r =
      FactorMixer.normalized (period30 q 1) (evaluation30 (table30 hq p1 p2 hp1 hp2 hd) 1 r) := by
  let A := table30 hq p1 p2 hp1 hp2 hd
  have hcoord : ∀ c, A.coord r c = -1 ∨ A.coord r c = 0 ∨ A.coord r c = 1 := by
    intro c
    change signBit p1 (c1 q c) * signBit p2 (c2 q c) * baseCoord d r (c3 q c) = _
    have hs1 : signBit p1 (c1 q c) = -1 ∨ signBit p1 (c1 q c) = 1 := by unfold signBit; split_ifs <;> simp
    have hs2 : signBit p2 (c2 q c) = -1 ∨ signBit p2 (c2 q c) = 1 := by unfold signBit; split_ifs <;> simp
    have hb : baseCoord d r (c3 q c) = -1 ∨ baseCoord d r (c3 q c) = 0 ∨ baseCoord d r (c3 q c) = 1 := by
      unfold baseCoord digit
      have hlt : Nat.land (Nat.shiftRight (coordinateWord30 d) (2 * (r * d + Nat.mod (c3 q c) d))) 3 < 4 := by
        rw [Nat.land_eq_mod]; exact Nat.mod_lt _ (by decide)
      interval_cases (Nat.land (Nat.shiftRight (coordinateWord30 d) (2 * (r * d + Nat.mod (c3 q c) d))) 3) <;> simp
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hb with h3 | h3 | h3 <;> rw [h1, h2, h3] <;> simp
  have hev : evaluation30 A 1 r =
      ((∑ c ∈ range (size q), if A.coord r c = 1 then first.data c else 0 : ℕ) : ℤ) -
      ((∑ c ∈ range (size q), if A.coord r c = -1 then first.data c else 0 : ℕ) : ℤ) := by
    unfold evaluation30
    rw [signedPoly30_forward hq A r 1, eval_finsetSum]
    simp only [Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro c hc
    have hlt := mem_range.mp hc
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply, ← first_exact30 hq first hlt]
    rcases hcoord c with h | h | h <;> rw [h] <;> simp
  unfold initialWord30
  rw [FactorMixer.difference_eq (size_pos hq), ← hev]; rfl

private theorem reduced_valid30 {{q d a k : ℕ}} {{p1 p2 : Bool}} {{A : Table30 q p1 p2 d}} (x : Layer30 A a) (ha : a ≤ k)
    (j : ℕ) (hj : j < d.totient) :
    (FactorBasis.extend x.data j : ℤ) ≡ evaluation30 A a j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q a := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le ha)
  have div : period30 q k ∣ period30 q a := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  unfold FactorBasis.extend
  rw [dite_eq_left hj]
  exact (x.valid ⟨j, hj⟩).of_dvd (by exact_mod_cast div)

theorem eval30_add {{q d r : ℕ}} {{p1 p2 : Bool}} (hq : SmallModAP.Good q) (A : Table30 q p1 p2 d) (hr : r < d.totient) (a b : ℕ) :
    evaluation30 A (a + b) r =
      IntegerMixer.coordinate d.totient (baseCoord d) r (evaluation30 A a) (evaluation30 A b) := by
  unfold evaluation30 IntegerMixer.coordinate
  rw [signedPoly30_add hq A hr a b]
  simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

private def packFin (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (packFin w xs <<< w)

private def unpackFin (w i x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (w * i)) ((1 <<< w) - 1)

private theorem unpackFin_packFin_list (w : ℕ) (xs : List ℕ) (hfit : ∀ x ∈ xs, x < 2 ^ w) :
    ∀ i (hi : i < xs.length), unpackFin w i (packFin w xs) = xs[i] := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    have hx : x < 2 ^ w := hfit x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < 2 ^ w := fun y hy => hfit y (List.mem_cons_of_mem x hy)
    cases i with
    | zero =>
      unfold unpackFin packFin
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.one_shiftLeft, Nat.land_eq_mod, Nat.shiftLeft_eq,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]; rfl
    | succ k =>
      have hk : k < xs.length := by simpa using hi
      unfold unpackFin packFin
      rw [Nat.mul_succ, Nat.add_comm (w * k) w, ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih hxs k hk

private theorem unpackFin_packFin {{n : ℕ}} (w : ℕ) {{f : Fin n → ℕ}} (hfit : ∀ r, f r < 2 ^ w) (r : Fin n) :
    unpackFin w r.val (packFin w (List.ofFn f)) = f r := by
  have h := unpackFin_packFin_list w (List.ofFn f) (by intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hfit j)
    r.val (by simp)
  simpa using h

private theorem read_reverse_ofFn {{n : ℕ}} (f : ℕ → ℕ) (i : ℕ) :
    IntegerMachine.read (List.ofFn (fun k : Fin n => f (n - 1 - k.val))).reverse i = if i < n then f i else 0 := by
  unfold IntegerMachine.read
  by_cases hi : i < n
  · have hlen : (List.ofFn (fun k : Fin n => f (n - 1 - k.val))).reverse.length = n := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem_reverse]
    simp [hi]; congr 1; omega
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hi]

private theorem collect_read {{n : ℕ}} {{f : ℕ → ℕ}} {{next : (ℕ → ℕ) → ℕ}} :
    IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) n [] =
      next (fun i => if i < n then f i else 0) := by
  have hgen : ∀ k acc,
      IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) k acc =
        next (IntegerMachine.read ((List.ofFn (fun j : Fin k => f (k - 1 - j.val))).reverse ++ acc)) := by
    intro k; induction k with
    | zero => intro acc; simp [IntegerMachine.collect]
    | succ m ih =>
      intro acc
      simp only [IntegerMachine.collect, ih]
      congr 2
      have h1 : (List.ofFn (fun j : Fin (m + 1) => f (m - j.val))).reverse =
          (List.ofFn (fun j : Fin m => f (m - 1 - j.val))).reverse ++ [f m] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, List.getElem_append]
          split_ifs with hlt
          · simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]; congr 1; omega
          · simp only [List.length_reverse, List.length_ofFn] at hlt ⊢
            have : i = m := by omega
            subst this; simp
      rw [h1, List.append_assoc]; rfl
  rw [hgen n [], List.append_nil]
  congr 1; funext i; exact read_reverse_ofFn f i

private theorem init_valid30 {{q d k : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (hk : 1 ≤ k) (j : ℕ) (hj : j < d.totient) :
    ((if j < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first j else 0 : ℕ) : ℤ) ≡
      evaluation30 (table30 hq p1 p2 hp1 hp2 hd) 1 j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q 1 := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le hk)
  have div : period30 q k ∣ period30 q 1 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [ite_eq_left hj, initialWord30_eq]
  exact (FactorMixer.normalized_congr (period30_pos hq 1) _).of_dvd (by exact_mod_cast div)

noncomputable def packedOutputsFrom1 {{q d : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) : ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q 2) true
      (IntegerMachine.read xs) (IntegerMachine.read xs) (packFin (bits30 q 2 + 6))) d.totient []

noncomputable def fromPackedFrom1 {{q d : ℕ}} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (val : ℕ) (checked : val = packedOutputsFrom1 hq p1 p2 hp1 hp2 hd first) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) 2 where
  data r := unpackFin (bits30 q 2 + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with {cases} <;> decide
    have hper : period30 q 2 < 2 ^ (bits30 q 2 + 6) := by
      unfold period30 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits30 q 2)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q 2) g g (sq := true)
      (fun _ => rfl) (packFin (bits30 q 2 + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q 2))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ))) <
            2 ^ (bits30 q 2 + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq 2) _).trans hper
    rw [checked, packedOutputsFrom1,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q 2) true f f (packFin (bits30 q 2 + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period30_pos hq 2) _).trans
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← eval30_add hq A r.isLt 1 1, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid30 hq p1 p2 hp1 hp2 hd first (by decide))
      (init_valid30 hq p1 p2 hp1 hp2 hd first (by decide))

noncomputable def packedOutputs1With {{q d b : ℕ}} {{p1 p2 : Bool}}
    {{hp1 : ValidParity (s1 q) p1}} {{hp2 : ValidParity (s2 q) p2}}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b) : ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (1 + b)) false
      (IntegerMachine.read xs) (FactorBasis.extend v.data) (packFin (bits30 q (1 + b) + 6))) d.totient []

noncomputable def fromPacked1With {{q d b : ℕ}} {{p1 p2 : Bool}}
    {{hp1 : ValidParity (s1 q) p1}} {{hp2 : ValidParity (s2 q) p2}}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (val : ℕ) (checked : val = packedOutputs1With hq hd first v) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (1 + b) where
  data r := unpackFin (bits30 q (1 + b) + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with {cases} <;> decide
    have hper : period30 q (1 + b) < 2 ^ (bits30 q (1 + b) + 6) := by
      unfold period30 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits30 q (1 + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) (packFin (bits30 q (1 + b) + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q (1 + b)))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits30 q (1 + b) + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq (1 + b)) _).trans hper
    rw [checked, packedOutputs1With,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (1 + b)) false f (FactorBasis.extend v.data) (packFin (bits30 q (1 + b) + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period30_pos hq (1 + b)) _).trans
    rw [← eval30_add hq A r.isLt 1 b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid30 hq p1 p2 hp1 hp2 hd first (by omega)) (reduced_valid30 v (by omega))

noncomputable def packedOutputs2 {{q d a b : ℕ}} {{p1 p2 : Bool}}
    {{hp1 : ValidParity (s1 q) p1}} {{hp2 : ValidParity (s2 q) p2}}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) : ℕ :=
  FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (a + b)) sq
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) (packFin (bits30 q (a + b) + 6))

noncomputable def fromPacked2 {{q d a b : ℕ}} {{p1 p2 : Bool}}
    {{hp1 : ValidParity (s1 q) p1}} {{hp2 : ValidParity (s2 q) p2}}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (hsq : sq = true → FactorBasis.extend u.data = FactorBasis.extend v.data)
    (val : ℕ) (checked : val = packedOutputs2 hq hd u v sq) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (a + b) where
  data r := unpackFin (bits30 q (a + b) + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with {cases} <;> decide
    have hper : period30 q (a + b) < 2 ^ (bits30 q (a + b) + 6) := by
      unfold period30 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits30 q (a + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (a + b))
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) (sq := sq) hsq (packFin (bits30 q (a + b) + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q (a + b)))
          (IntegerMixer.coordinate d.totient M.H j.val
            (fun i => (FactorBasis.extend u.data i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits30 q (a + b) + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq (a + b)) _).trans hper
    rw [checked, packedOutputs2, hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period30_pos hq (a + b)) _).trans
    rw [← eval30_add hq A r.isLt a b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (reduced_valid30 u (by omega)) (reduced_valid30 v (by omega))

def tagOf (p1 p2 : Bool) (d : ℕ) : ℕ := 4 * d + (if p1 then 2 else 0) + (if p2 then 1 else 0)

noncomputable def combinedData30 {{q k : ℕ}} (hq : SmallModAP.Good q)
    (layers : ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
      (d : ℕ) (hd : d ∣ s3 q), Layer30 (table30 hq p1 p2 hp1 hp2 hd) k)
    (tag j : ℕ) :=
  let d := tag / 4
  let p1 := decide (Nat.mod (tag / 2) 2 = 1)
  let p2 := decide (Nat.mod tag 2 = 1)
  if h : ValidParity (s1 q) p1 ∧ ValidParity (s2 q) p2 ∧ d ∣ s3 q then
    FactorBasis.extend (layers p1 p2 h.1 h.2.1 d h.2.2).data j
  else 0

end SmallModAP.FactorCyclo30
""")

# TraceTables30
out.append("namespace SmallModAP.TraceTables30\n")
out.append("def positive30 : ℕ → ℕ → ℕ → ℕ → List ℕ")
for (a, b, m) in shapes:
    sz = a * b * m
    p1s = [False, True] if a == 2 else [False]
    p2s = [False, True] if b == 2 else [False]
    divs = [d for d in range(1, m+1) if m % d == 0]
    for c in range(sz):
        pos_list = []
        for d in divs:
            ph = totient(d)
            for p1 in p1s:
                for p2 in p2s:
                    tag = tag_of(p1, p2, d)
                    for j in range(ph):
                        c1v, b1v = c // (b * m), j // (b * m)
                        c2v, b2v = (c // m) % b, (j // m) % b
                        c3v, b3v = c % m, j % m
                        val = sign_bit(p1, c1v + b1v) * sign_bit(p2, c2v + b2v) * ramanujan_entry(m, d, c3v, b3v)
                        if val > 0:
                            assert val <= 16 and j < 16
                            for part in ([val] if val <= 15 else [15, val - 15]):
                                pos_list.append((tag << 8) | (j << 4) | part)
        out.append(f"  | {a}, {b}, {m}, {c} => [" + ",".join(map(str, pos_list)) + "]")
out.append("  | _, _, _, _ => []\n")

out.append("def negative30 : ℕ → ℕ → ℕ → ℕ → List ℕ")
for (a, b, m) in shapes:
    sz = a * b * m
    p1s = [False, True] if a == 2 else [False]
    p2s = [False, True] if b == 2 else [False]
    divs = [d for d in range(1, m+1) if m % d == 0]
    for c in range(sz):
        neg_list = []
        for d in divs:
            ph = totient(d)
            for p1 in p1s:
                for p2 in p2s:
                    tag = tag_of(p1, p2, d)
                    for j in range(ph):
                        c1v, b1v = c // (b * m), j // (b * m)
                        c2v, b2v = (c // m) % b, (j // m) % b
                        c3v, b3v = c % m, j % m
                        val = sign_bit(p1, c1v + b1v) * sign_bit(p2, c2v + b2v) * ramanujan_entry(m, d, c3v, b3v)
                        if val < 0:
                            assert -val <= 16 and j < 16
                            for part in ([-val] if -val <= 15 else [15, -val - 15]):
                                neg_list.append((tag << 8) | (j << 4) | part)
        out.append(f"  | {a}, {b}, {m}, {c} => [" + ",".join(map(str, neg_list)) + "]")
out.append("  | _, _, _, _ => []\n")
out.append("end SmallModAP.TraceTables30\n")

# TraceIdentities30
out.append(f"""namespace SmallModAP.TraceIdentities30
open Finset Polynomial PrimePowerAP PrimePowerAP.TraceIdentities PrimePowerAP.FactorBasis
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ClassProduct30
open SmallModAP.Cyclo30 SmallModAP.FactorCyclo30 SmallModAP.TraceTables30

def run30 (s1 s2 s3 bits c : ℕ) (x : ℕ → ℕ → ℕ) :=
  IntegerMachine.force (dot x (positive30 s1 s2 s3 c)) fun up =>
  IntegerMachine.force (dot x (negative30 s1 s2 s3 c)) fun down =>
  Nat.div (difference (s1 * s2 * s3) bits up down) (s1 * s2 * s3)

private def combined30 (s1 s2 s3 c : ℕ) (x : ℕ → ℕ → ℕ) : ℤ :=
  ∑ d ∈ s3.divisors, ∑ j ∈ range d.totient,
    paritySum s1 (fun p1 => paritySum s2 (fun p2 => entry30 s2 s3 p1 p2 d c j * (x (tagOf p1 p2 d) j : ℤ)))

private def coeff30 : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: ts, tag, j => (if tag = divisor t ∧ j = index t then weight t else 0) + coeff30 ts tag j

private abbrev Inside30 (s1 s2 s3 : ℕ) (ts : List ℕ) :=
  ∀ t ∈ ts, (divisor t / 4) ∈ s3.divisors ∧ index t < (divisor t / 4).totient ∧
    ValidParity s1 (decide (Nat.mod (divisor t / 2) 2 = 1)) ∧
    ValidParity s2 (decide (Nat.mod (divisor t) 2 = 1))

private def ValidTable30 (s1 s2 s3 c : ℕ) : Prop :=
  Inside30 s1 s2 s3 (positive30 s1 s2 s3 c) ∧ Inside30 s1 s2 s3 (negative30 s1 s2 s3 c) ∧
  ∀ d ∈ s3.divisors, ∀ j : Fin d.totient,
    (∀ p1 p2 : Bool, ValidParity s1 p1 → ValidParity s2 p2 →
      (coeff30 (positive30 s1 s2 s3 c) (tagOf p1 p2 d) j.val : ℤ) -
      (coeff30 (negative30 s1 s2 s3 c) (tagOf p1 p2 d) j.val : ℤ) =
        entry30 s2 s3 p1 p2 d c j.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tables30 {{s1 s2 s3 : ℕ}} (hs : ShapeAllowed s1 s2 s3) :
    ∀ c : Fin (s1 * s2 * s3), ValidTable30 s1 s2 s3 c.val := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    unfold ValidTable30 Inside30 ValidParity <;> decide +kernel

private theorem scaled_eq30 (w v : ℕ) : scaled w v = w * v := by
  unfold scaled
  split_ifs with h1 h2 h4 h8
  · rw [h1, one_mul]
  · rw [h2, Nat.shiftLeft_eq]; omega
  · rw [h4, Nat.shiftLeft_eq]; omega
  · rw [h8, Nat.shiftLeft_eq]; omega
  · rfl

private theorem nmod_lt_eq30 {{a n : ℕ}} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h

private theorem tag_decomp (tag : ℕ) :
    tag = tagOf (decide (Nat.mod (tag / 2) 2 = 1)) (decide (Nat.mod tag 2 = 1)) (tag / 4) := by
  unfold tagOf
  have h1 : Nat.mod tag 2 < 2 := Nat.mod_lt tag (by decide)
  have h2 : Nat.mod (tag / 2) 2 < 2 := Nat.mod_lt (tag / 2) (by decide)
  have h3 := Nat.div_add_mod tag 2
  have h4 := Nat.div_add_mod (tag / 2) 2
  have h5 : tag / 4 = (tag / 2) / 2 := by rw [Nat.div_div_eq_div_mul]
  rw [h5]
  split_ifs <;> omega

private theorem tagOf_inj {{p1 p2 q1 q2 : Bool}} {{d1 d2 : ℕ}}
    (h : tagOf p1 p2 d1 = tagOf q1 q2 d2) : p1 = q1 ∧ p2 = q2 ∧ d1 = d2 := by
  unfold tagOf at h
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp at h ⊢ <;> omega

private theorem indicator30 {{s1 s2 s3 t : ℕ}}
    (hd : (divisor t / 4) ∈ s3.divisors) (hj : index t < (divisor t / 4).totient)
    (hp1 : ValidParity s1 (decide (Nat.mod (divisor t / 2) 2 = 1)))
    (hp2 : ValidParity s2 (decide (Nat.mod (divisor t) 2 = 1)))
    (x : ℕ → ℕ → ℕ) :
    (∑ d ∈ s3.divisors, ∑ j ∈ range d.totient,
      paritySum s1 (fun p1 => paritySum s2 (fun p2 =>
        ((if tagOf p1 p2 d = divisor t ∧ j = index t then weight t else 0) * x (tagOf p1 p2 d) j : ℕ) : ℤ))) =
    (weight t * x (divisor t) (index t) : ℕ) := by
  rw [sum_eq_single_of_mem (divisor t / 4) hd]
  · rw [sum_eq_single_of_mem (index t) (mem_range.mpr hj)]
    · set p1t := decide (Nat.mod (divisor t / 2) 2 = 1)
      set p2t := decide (Nat.mod (divisor t) 2 = 1)
      have htag : divisor t = tagOf p1t p2t (divisor t / 4) := tag_decomp (divisor t)
      have hterm : ∀ p1 p2 : Bool,
          (if tagOf p1 p2 (divisor t / 4) = divisor t ∧ index t = index t then weight t else 0) * x (tagOf p1 p2 (divisor t / 4)) (index t) =
          if p1 = p1t ∧ p2 = p2t then weight t * x (divisor t) (index t) else 0 := by
        intro p1 p2
        by_cases h : p1 = p1t ∧ p2 = p2t
        · obtain ⟨rfl, rfl⟩ := h; rw [← htag]; simp
        · have hne : tagOf p1 p2 (divisor t / 4) ≠ divisor t := by
            intro heq; rw [htag] at heq; obtain ⟨h1, h2, _⟩ := tagOf_inj heq; exact h ⟨h1, h2⟩
          simp [h, hne]
      simp_rw [hterm]
      unfold paritySum
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · rw [h1, h2]; split_ifs <;> simp
      · rw [h1, h2]; split_ifs <;> cases p2t <;> simp
      · rw [h1, h2]; split_ifs <;> cases p1t <;> simp
      · rw [h1, h2]; cases p1t <;> cases p2t <;> simp
    · intro j _ ne
      unfold paritySum; split_ifs <;> simp [ne]
  · intro d _ ne
    apply sum_eq_zero; intro j _
    have hne : ∀ p1 p2 : Bool, tagOf p1 p2 d ≠ divisor t := by
      intro p1 p2 heq; rw [tag_decomp (divisor t)] at heq
      exact ne (tagOf_inj heq).2.2
    unfold paritySum; split_ifs <;> simp [hne]

private theorem paritySum_add (s : ℕ) (f g : Bool → ℤ) :
    paritySum s (fun p => f p + g p) = paritySum s f + paritySum s g := by
  unfold paritySum; split_ifs <;> ring

private theorem expand30 {{s1 s2 s3 : ℕ}} (ts : List ℕ) (ok : Inside30 s1 s2 s3 ts) (x : ℕ → ℕ → ℕ) :
    (dot x ts : ℤ) = ∑ d ∈ s3.divisors, ∑ j ∈ range d.totient,
      paritySum s1 (fun p1 => paritySum s2 (fun p2 =>
        ((coeff30 ts (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ))) := by
  induction ts with
  | nil => simp [dot, coeff30, paritySum]
  | cons t ts ih =>
    have ht := ok t List.mem_cons_self
    rw [dot, scaled_eq30, Nat.cast_add, ih (fun s hs => ok s (List.mem_cons_of_mem t hs))]
    have hstep : ∀ d j p1 p2,
        ((coeff30 (t :: ts) (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ) =
        (((if tagOf p1 p2 d = divisor t ∧ j = index t then weight t else 0) * x (tagOf p1 p2 d) j : ℕ) : ℤ) +
        ((coeff30 ts (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ) := by
      intro d j p1 p2; simp only [coeff30, add_mul, Nat.cast_add]
    simp_rw [hstep, paritySum_add, sum_add_distrib]
    rw [indicator30 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]

theorem combined30_eq {{s1 s2 s3 c : ℕ}} (hs : ShapeAllowed s1 s2 s3) (hc : c < s1 * s2 * s3) (x : ℕ → ℕ → ℕ) :
    (dot x (positive30 s1 s2 s3 c) : ℤ) - (dot x (negative30 s1 s2 s3 c) : ℤ) = combined30 s1 s2 s3 c x := by
  obtain ⟨hp, hn, hw⟩ := tables30 hs ⟨c, hc⟩
  rw [expand30 _ hp, expand30 _ hn, combined30, ← sum_sub_distrib]
  apply sum_congr rfl; intro d hd
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro j hj
  have h := hw d hd ⟨j, mem_range.mp hj⟩
  dsimp only at h
  unfold paritySum
  split_ifs with h1 h2
  · have h00 := h false false (Or.inl rfl) (Or.inl rfl)
    have h01 := h false true (Or.inl rfl) (Or.inr h2)
    have h10 := h true false (Or.inr h1) (Or.inl rfl)
    have h11 := h true true (Or.inr h1) (Or.inr h2)
    simp only [Nat.cast_mul]; rw [← h00, ← h01, ← h10, ← h11]; ring
  · have h00 := h false false (Or.inl rfl) (Or.inl rfl)
    have h10 := h true false (Or.inr h1) (Or.inl rfl)
    simp only [Nat.cast_mul]; rw [← h00, ← h10]; ring
  · have h00 := h false false (Or.inl rfl) (Or.inl rfl)
    have h01 := h false true (Or.inl rfl) (Or.inr h2)
    simp only [Nat.cast_mul]; rw [← h00, ← h01]; ring
  · have h00 := h false false (Or.inl rfl) (Or.inl rfl)
    simp only [Nat.cast_mul]; rw [← h00]; ring

abbrev Valid30 {{q k : ℕ}} (hq : SmallModAP.Good q) (x : ℕ → ℕ → ℕ) :=
  ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
    (d : ℕ) (hd : d ∣ s3 q), ∀ j < d.totient,
    (x (tagOf p1 p2 d) j : ℤ) ≡ evaluation30 (table30 hq p1 p2 hp1 hp2 hd) k j [ZMOD (period30 q k : ℤ)]

theorem asValid30 {{q k : ℕ}} (hq : SmallModAP.Good q)
    (layers : ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
      (d : ℕ) (hd : d ∣ s3 q), Layer30 (table30 hq p1 p2 hp1 hp2 hd) k) :
    Valid30 (k := k) hq (combinedData30 hq layers) := by
  intro p1 p2 hp1 hp2 d hd j hj
  have hd_eq : tagOf p1 p2 d / 4 = d := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega
  have hp1_eq : decide (Nat.mod (tagOf p1 p2 d / 2) 2 = 1) = p1 := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega
  have hp2_eq : decide (Nat.mod (tagOf p1 p2 d) 2 = 1) = p2 := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega
  have hval : combinedData30 hq layers (tagOf p1 p2 d) j = (layers p1 p2 hp1 hp2 d hd).data ⟨j, hj⟩ := by
    unfold combinedData30; dsimp only
    generalize h1 : tagOf p1 p2 d / 4 = d'
    generalize h2 : decide (Nat.mod (tagOf p1 p2 d / 2) 2 = 1) = p1'
    generalize h3 : decide (Nat.mod (tagOf p1 p2 d) 2 = 1) = p2'
    have ed : d' = d := h1.symm.trans hd_eq
    have ep1 : p1' = p1 := h2.symm.trans hp1_eq
    have ep2 : p2' = p2 := h3.symm.trans hp2_eq
    subst ed; subst ep1; subst ep2
    simp only [dite_eq_left ⟨hp1, hp2, hd⟩, FactorBasis.extend, dite_eq_left hj]
  rw [hval]
  exact (layers p1 p2 hp1 hp2 d hd).valid ⟨j, hj⟩

theorem output30_eq {{q k c : ℕ}} (hq : SmallModAP.Good q) (hc : c < Group30.size q) (x : ℕ → ℕ → ℕ)
    (ok : Valid30 (k := k) hq x) :
    ScalarLayers.Exact (SmallModAP.width q) (SmallModAP.span q k) (CP30 q k c)
      (run30 (s1 q) (s2 q) (s3 q) (bits30 q k) c x) := by
  have hsh := good_shape hq
  have hsz := size_pos hq
  have hrun : run30 (s1 q) (s2 q) (s3 q) (bits30 q k) c x =
      FullCyclicReconstruction.read (Group30.size q) (1 <<< bits30 q k) (combined30 (s1 q) (s2 q) (s3 q) c x) := by
    unfold run30
    rw [IntegerMachine.force_eq, IntegerMachine.force_eq]
    change Nat.div (difference (Group30.size q) (bits30 q k) _ _) (Group30.size q) = _
    rw [TraceIdentities.difference_eq hsz, combined30_eq hsh hc, Nat.one_shiftLeft]; rfl
  rw [hrun, Nat.one_shiftLeft, bits30, pow_mul]
  apply FullCyclicReconstruction.read_eq hsz
  let b : ℕ := 2 ^ (SmallModAP.width q)
  have hmod_eq : ((Group30.size q * (2 ^ SmallModAP.width q) ^ SmallModAP.span q k : ℕ) : ℤ) = (period30 q k : ℤ) := by
    unfold period30 FactorMixer.modulus bits30; rw [pow_mul]
  rw [hmod_eq]
  have hlaw : combined30 (s1 q) (s2 q) (s3 q) c x ≡
      ∑ d ∈ (s3 q).divisors, ∑ b' ∈ range (Group30.size q),
        paritySum (s1 q) (fun p1 => paritySum (s2 q) (fun p2 => entry30 (s2 q) (s3 q) p1 p2 d c b')) *
          ((CP30 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ) [ZMOD (period30 q k : ℤ)] := by
    unfold combined30
    refine Int.ModEq.sum fun d hd => ?_
    have hdvd : d ∣ s3 q := Nat.dvd_of_mem_divisors hd
    have htr : ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2),
        (∑ j ∈ range d.totient, entry30 (s2 q) (s3 q) p1 p2 d c j * (x (tagOf p1 p2 d) j : ℤ)) ≡
        (∑ b' ∈ range (Group30.size q), entry30 (s2 q) (s3 q) p1 p2 d c b' *
          ((CP30 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ)) [ZMOD (period30 q k : ℤ)] := by
      intro p1 p2 hp1 hp2
      have h1 : (∑ j ∈ range d.totient, entry30 (s2 q) (s3 q) p1 p2 d c j * (x (tagOf p1 p2 d) j : ℤ)) ≡
          (∑ j ∈ range d.totient, entry30 (s2 q) (s3 q) p1 p2 d c j * evaluation30 (table30 hq p1 p2 hp1 hp2 hdvd) k j) [ZMOD (period30 q k : ℤ)] :=
        Int.ModEq.sum fun j hj => (ok p1 p2 hp1 hp2 d hdvd j (mem_range.mp hj)).mul_left _
      have hf := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) (trace_poly30 hq (table30 hq p1 p2 hp1 hp2 hdvd) hc k)
      simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hf
      exact hf ▸ h1
    unfold paritySum
    split_ifs with h1 h2
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact ((htr false false (Or.inl rfl) (Or.inl rfl)).add (htr false true (Or.inl rfl) (Or.inr h2))).add
        ((htr true false (Or.inr h1) (Or.inl rfl)).add (htr true true (Or.inr h1) (Or.inr h2)))
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact (htr false false (Or.inl rfl) (Or.inl rfl)).add (htr true false (Or.inr h1) (Or.inl rfl))
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact (htr false false (Or.inl rfl) (Or.inl rfl)).add (htr false true (Or.inl rfl) (Or.inr h2))
    · exact htr false false (Or.inl rfl) (Or.inl rfl)
  have hdiag : (∑ d ∈ (s3 q).divisors, ∑ b' ∈ range (Group30.size q),
      paritySum (s1 q) (fun p1 => paritySum (s2 q) (fun p2 => entry30 (s2 q) (s3 q) p1 p2 d c b')) *
        ((CP30 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ)) =
      ((Group30.size q * (CP30 q k c).eval b : ℕ) : ℤ) := by
    rw [sum_comm]
    calc
      _ = ∑ b' ∈ range (Group30.size q), (if c = b' then (Group30.size q : ℤ) else 0) *
            ((CP30 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ) := by
        apply sum_congr rfl; intro b' hb'
        rw [← sum_mul, diagonal30 hsh hc (mem_range.mp hb')]; rfl
      _ = (Group30.size q : ℤ) * ((CP30 q k c).map (Nat.castRingHom ℤ)).eval (b : ℤ) := by
        rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
        · simp
        · intro b' _ hne; simp [Ne.symm hne]
      _ = ((Group30.size q * (CP30 q k c).eval b : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; congr 1
        exact Polynomial.eval_map_apply (p := CP30 q k c) (f := Nat.castRingHom ℤ) b
  exact hdiag ▸ hlaw

noncomputable def rows30 {{q k : ℕ}} (hq : SmallModAP.Good q) (x : ℕ → ℕ → ℕ) (ok : Valid30 (k := k) hq x) :
    Rows30 q k where
  data c := run30 (s1 q) (s2 q) (s3 q) (bits30 q k) (Nat.mod c (Group30.size q)) x
  correct c hc := by
    rw [nmod_lt_eq30 hc]
    exact output30_eq hq hc x ok

end SmallModAP.TraceIdentities30
""")

out_path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/AlgebraAll.lean"
text = "\n".join(out)

# --- a905: extra choosePlan30 branches for the new orders ---
text = text.replace("""  by_cases h11 : d = 11
  · subst h11; exact ⟨plan11, rfl⟩""",
"""  by_cases h10 : d = 10
  · subst h10; exact ⟨PrimePowerAP.ComponentCyclo.plan10, rfl⟩
  by_cases h11 : d = 11
  · subst h11; exact ⟨plan11, rfl⟩""")
text = text.replace("""  by_cases h28 : d = 28
  · subst h28; exact ⟨plan28, rfl⟩""",
"""  by_cases h28 : d = 28
  · subst h28; exact ⟨plan28, rfl⟩
  by_cases h15 : d = 15
  · subst h15; exact ⟨plan15, rfl⟩
  by_cases h18 : d = 18
  · subst h18; exact ⟨plan18, rfl⟩
  by_cases h20 : d = 20
  · subst h20; exact ⟨plan20, rfl⟩
  by_cases h36 : d = 36
  · subst h36; exact ⟨plan36, rfl⟩
  by_cases h40 : d = 40
  · subst h40; exact ⟨plan40, rfl⟩""")

# final Supported30 rcases: 14 -> 20 branches
old_final = "  exact False.elim (by rcases hd with " + " | ".join(["rfl"] * 14) + " <;> contradiction)"
new_final = "  exact False.elim (by rcases hd with " + " | ".join(["rfl"] * 20) + " <;> contradiction)"
assert text.count(old_final) == 1, text.count(old_final)
text = text.replace(old_final, new_final)

# ShapeAllowed rcases: 13 shapes -> 9 shapes
old_shape = " | ".join(["⟨rfl, rfl, rfl⟩"] * 13)
new_shape = " | ".join(["⟨rfl, rfl, rfl⟩"] * 9)
assert text.count(old_shape) == 4, text.count(old_shape)
text = text.replace(old_shape, new_shape)
# plan10 lives in PrimePowerAP.IntegerPlans
text = text.replace("⟨PrimePowerAP.ComponentCyclo.plan10, rfl⟩", "⟨plan10, by funext r e; rfl⟩") + "\n"
with open(out_path, "w") as f:
    f.write(text)
print(f"Wrote {out_path}: {len(text)} bytes")
