import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Cyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.ComponentCyclo PrimePowerAP.RamanujanWeights
open SmallModAP.Group30 SmallModAP.PackedPower30

abbrev Supported30 (d : ℕ) := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 28
abbrev CycAllowed (m : ℕ) := m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 9 ∨ m = 11 ∨ m = 12 ∨ m = 16 ∨ m = 28
abbrev ShapeAllowed (s1 s2 s3 : ℕ) := (s1 = 1 ∧ s2 = 1 ∧ s3 = 4) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 12) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 16) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 28) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 1) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 2) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 3) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 4) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 5) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 6) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 9) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 11) ∨ (s1 = 2 ∧ s2 = 2 ∧ s3 = 2)

def coordinateWord30 : ℕ → ℕ
  | 1 => 0x1
  | 2 => 0x9
  | 3 => 0x921
  | 4 => 0x8421
  | 5 => 0x9021081201
  | 6 => 0xa144a1
  | 7 => 0x900210081020108012001
  | 8 => 0x8040201008040201
  | 9 => 0x810008100081020010200102001
  | 11 => 0x9000021000081000201000801002001008001020001080001200001
  | 12 => 0x880440220110408804102201
  | 14 => 0xa0014004802100820104040820108021004400a001
  | 16 => 0x8000400020001000080004000200010000800040002000100008000400020001
  | 28 => 0x880000044000002200000110000040800008040000102000020100008008000400400020020001001000400080080004001000200200010080000804000040200002010000104000008800000410000022000001
  | _ => 0

def baseCoord (d r e : ℕ) : ℤ := digit (coordinateWord30 d) (r * d + Nat.mod e d)
def signBit (p : Bool) (s : ℕ) : ℤ := if p && decide (Nat.mod s 2 = 1) then -1 else 1
def coord30 (q : ℕ) (p1 p2 : Bool) (d r c : ℕ) : ℤ :=
  signBit p1 (c1 q c) * signBit p2 (c2 q c) * baseCoord d r (c3 q c)

def entry30 (s2 s3 : ℕ) (p1 p2 : Bool) (d c b : ℕ) : ℤ :=
  signBit p1 (c / (s2 * s3) + b / (s2 * s3)) *
  signBit p2 (Nat.mod (c / s3) s2 + Nat.mod (b / s3) s2) *
  RamanujanWeights.entry s3 d (Nat.mod c s3) (Nat.mod b s3)

theorem supported_cyc_dvd {m d : ℕ} (hm : CycAllowed m) (hd : d ∣ m) : Supported30 d := by
  have hmem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd, by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have hall : ∀ e ∈ m.divisors, Supported30 e := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Supported30 <;> decide +kernel
  exact hall d hmem

theorem good_cyc {q : ℕ} (hq : SmallModAP.Good q) : CycAllowed (s3 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold CycAllowed <;> decide

theorem good_shape {q : ℕ} (hq : SmallModAP.Good q) : ShapeAllowed (s1 q) (s2 q) (s3 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ShapeAllowed <;> decide

private theorem nmod_mod (a n : ℕ) : Nat.mod (Nat.mod a n) n = Nat.mod a n := Nat.mod_mod a n
private theorem nmod_dvd {m d : ℕ} (a : ℕ) (hd : d ∣ m) : Nat.mod (Nat.mod a m) d = Nat.mod a d := Nat.mod_mod_of_dvd a hd
private theorem nadd_mod (a b n : ℕ) : Nat.mod (a + b) n = Nat.mod (Nat.mod a n + Nat.mod b n) n := Nat.add_mod a b n
private theorem nadd_mod_left (a b n : ℕ) : Nat.mod (Nat.mod a n + b) n = Nat.mod (a + b) n := Nat.mod_add_mod a n b
private theorem nadd_self_mod (a n : ℕ) : Nat.mod (a + n) n = Nat.mod a n := Nat.add_mod_right a n
private theorem nadd_mul_mod_self_left (a b c : ℕ) : Nat.mod (a + b * c) b = Nat.mod a b := Nat.add_mul_mod_self_left a b c
private theorem nmul_add_mod (a b c : ℕ) : Nat.mod (a * b + c) b = Nat.mod c b := by
  rw [Nat.add_comm]; exact Nat.add_mul_mod_self_right c a b
private theorem nmod_lt_eq {a n : ℕ} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h
private theorem nmod_lt (a : ℕ) {n : ℕ} (hn : 0 < n) : Nat.mod a n < n := Nat.mod_lt a hn

private theorem baseCoord_mod {m d : ℕ} (hd : d ∣ m) (r e : ℕ) :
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

set_option maxHeartbeats 0 in
private theorem baseMult_table {d : ℕ} (hd : Supported30 d) :
    0 < d ∧
    (∀ r : Fin d.totient, ∀ a b : Fin d,
      baseCoord d r.val (a.val + b.val) =
        ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
          baseCoord d r.val (i + j) * baseCoord d i a.val * baseCoord d j b.val) ∧
    (∀ c b : Fin d,
      RamanujanWeights.coefficient d (Nat.mod (c.val + d - b.val) d) =
        ∑ j ∈ range d.totient,
          RamanujanWeights.coefficient d (Nat.mod (c.val + d - j) d) * baseCoord d j b.val) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cycDiag {m : ℕ} (hm : CycAllowed m) :
    ∀ c b : Fin m, (∑ d ∈ m.divisors, RamanujanWeights.entry m d c.val b.val) = if c.val = b.val then (m : ℤ) else 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem ramanujan_mod_dvd (d x : ℕ) :
    RamanujanWeights.coefficient d x = RamanujanWeights.coefficient d (Nat.mod x d) := by
  unfold RamanujanWeights.coefficient
  have hg : Nat.gcd d x = Nat.gcd d (Nat.mod x d) := (Nat.gcd_rec d x).trans (Nat.gcd_comm _ d)
  rw [hg]

private theorem entry_mod_dvd {m d c b : ℕ} (hd : d ∣ m) (hc : c < m) (hb : b < m) :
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

private theorem coord_op_decomp {q a b : ℕ} (hm : SmallModAP.Good q) :
    c1 q (op q a b) = Nat.mod (c1 q a + c1 q b) (s1 q) ∧
    c2 q (op q a b) = Nat.mod (c2 q a + c2 q b) (s2 q) ∧
    c3 q (op q a b) = Nat.mod (c3 q a + c3 q b) (s3 q) := by
  have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

def table30 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
    (hd : d ∣ s3 q) : Table30 q p1 p2 d where
  coord := coord30 q p1 p2 d
  mult := by
    have hsup := supported_cyc_dvd (good_cyc hq) hd
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hd0, _, hbt⟩ := baseMult_table hsup
    intro c hc b hb
    let m := s3 q
    have hdm : d ≤ m := Nat.le_of_dvd hs.2.2 hd
    have hphim : d.totient ≤ m := (Nat.totient_le d).trans hdm
    have hbt_cb := hbt ⟨Nat.mod (c3 q c) d, nmod_lt _ hd0⟩ ⟨Nat.mod (c3 q b) d, nmod_lt _ hd0⟩
    dsimp only at hbt_cb
    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (c3 q b) d) = baseCoord d j (c3 q b) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_b] at hbt_cb
    unfold entry30 coord30 c1 c2 c3
    rw [signBit_plain p1, signBit_plain p2,
      entry_mod_dvd hd (nmod_lt c hs.2.2) (nmod_lt b hs.2.2), hbt_cb]
    simp only [Finset.mul_sum]
    apply sum_congr rfl; intro j hj
    have hj_lt : j < s3 q := (mem_range.mp hj).trans_le hphim
    have hj_d : j < d := (mem_range.mp hj).trans_le (Nat.totient_le d)
    have hj_div3 : j / s3 q = 0 := Nat.div_eq_of_lt hj_lt
    have hj_div23 : j / (s2 q * s3 q) = 0 := Nat.div_eq_of_lt (hj_lt.trans_le (Nat.le_mul_of_pos_left _ hs.2.1))
    have hj_mod3 : Nat.mod j (s3 q) = j := nmod_lt_eq hj_lt
    have hj_mod_d : Nat.mod j d = j := nmod_lt_eq hj_d
    rw [hj_div23, hj_div3, Nat.zero_mod, Nat.add_zero, Nat.add_zero, hj_mod3,
      entry_mod_dvd hd (nmod_lt c hs.2.2) hj_lt, hj_mod_d]
    ring

noncomputable def signedPoly30 {q d : ℕ} {p1 p2 : Bool} (A : Table30 q p1 p2 d) (j k : ℕ) : ℤ[X] :=
  ∑ v : Tuple HistTile.bound k, C (A.coord j (cls q (product v))) * X ^ index (bin30 q) v

private theorem interchange30 {α β γ δ : Type*} {R : Type*} [AddCommMonoid R]
    (I : Finset α) (J : Finset β) (U : Finset γ) (V : Finset δ) (f : α → β → γ → δ → R) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, f i j u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ I, ∑ j ∈ J, f i j u v := by
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, ∑ v ∈ V, ∑ j ∈ J, f i j u v := by
      apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro u _; exact sum_comm
    _ = ∑ u ∈ U, ∑ i ∈ I, ∑ v ∈ V, ∑ j ∈ J, f i j u v := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

theorem signedPoly30_add {q d r : ℕ} {p1 p2 : Bool} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d)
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

theorem signedPoly30_forward {q d : ℕ} {p1 p2 : Bool} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d) (j k : ℕ) :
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

theorem trace_poly30 {q d c : ℕ} {p1 p2 : Bool} (hm : SmallModAP.Good q) (A : Table30 q p1 p2 d) (hc : c < size q) (k : ℕ) :
    (∑ j ∈ range d.totient, C (entry30 (s2 q) (s3 q) p1 p2 d c j) * signedPoly30 A j k) =
      ∑ b ∈ range (size q), C (entry30 (s2 q) (s3 q) p1 p2 d c b) * (CP30 q k b).map (Nat.castRingHom ℤ) := by
  simp only [signedPoly30_forward hm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, A.trace c hc b (mem_range.mp hb)]

def paritySum (s : ℕ) (f : Bool → ℤ) : ℤ :=
  if s = 2 then f false + f true else f false

theorem diagonal30 {s1 s2 s3 c b : ℕ} (hs : ShapeAllowed s1 s2 s3)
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
    · simp only [paritySum, signBit, Bool.false_and, ↓reduceIte]; have : c1v = 0 := Nat.lt_one_iff.mp hc1
      have : b1v = 0 := Nat.lt_one_iff.mp hb1; simp [this, ‹c1v = 0›]
    · simp only [paritySum, ↓reduceIte, signBit]
      interval_cases c1v <;> interval_cases b1v <;> decide
  have hps2 : paritySum s2 (fun p2 => signBit p2 (c2v + b2v)) = if c2v = b2v then (s2 : ℤ) else 0 := by
    rcases h12.2 with h | h <;> subst h
    · simp only [paritySum, signBit, Bool.false_and, ↓reduceIte]; have : c2v = 0 := Nat.lt_one_iff.mp hc2
      have : b2v = 0 := Nat.lt_one_iff.mp hb2; simp [this, ‹c2v = 0›]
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
    dsimp only [c1v, c2v, c3v]; rw [h3] at h2; nlinarith [h1, h2]
  have eb : b = b1v * (s2 * s3) + b2v * s3 + b3v := by
    have h1 := Nat.div_add_mod b s3
    have h2 := Nat.div_add_mod (b / s3) s2
    have h3 : b / (s2 * s3) = (b / s3) / s2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    dsimp only [b1v, b2v, b3v]; rw [h3] at h2; nlinarith [h1, h2]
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

private def positive8 : ℕ → ℕ
  | 0 => 0x8e800025d00000e88221
  | 1 => 0xc00000456000041a0000
  | 2 => 0x111000172500029130000657
  | 3 => 0x186000074400003660000
  | _ => 0
private def negative8 : ℕ → ℕ
  | 0 => 0x55000064500008070000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x1e480009e7000061c8000
  | 3 => 0xe100011fd0001b0300002df
  | _ => 0
private def up8 (r t : ℕ) := readWeight 14 (positive8 r) t
private def down8 (r t : ℕ) := readWeight 14 (negative8 r) t
set_option maxHeartbeats 0 in
private theorem basis8r0 : ∀ e : Fin 7,
    (weighted 7 (up8 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r1 : ∀ e : Fin 7,
    (weighted 7 (up8 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r2 : ∀ e : Fin 7,
    (weighted 7 (up8 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r3 : ∀ e : Fin 7,
    (weighted 7 (up8 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 3 e.val := by decide +kernel
def plan8 : IntegerMixer.Mixer (Nat.totient 8) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 8
  up := up8
  down := down8
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis8r0 ⟨e, he⟩
    · exact basis8r1 ⟨e, he⟩
    · exact basis8r2 ⟨e, he⟩
    · exact basis8r3 ⟨e, he⟩

private def positive12 : ℕ → ℕ
  | 0 => 0x90000026200000ea0220
  | 1 => 0xc00000456000041a0000
  | 2 => 0x1670001d7900031290000707
  | 3 => 0x19e000079e00003840000
  | _ => 0
private def negative12 : ℕ → ℕ
  | 0 => 0x56000065400008160000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x2748000c4900007068000
  | 3 => 0xf000012fc0001c2000002f4
  | _ => 0
private def up12 (r t : ℕ) := readWeight 14 (positive12 r) t
private def down12 (r t : ℕ) := readWeight 14 (negative12 r) t
set_option maxHeartbeats 0 in
private theorem basis12r0 : ∀ e : Fin 7,
    (weighted 7 (up12 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r1 : ∀ e : Fin 7,
    (weighted 7 (up12 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r2 : ∀ e : Fin 7,
    (weighted 7 (up12 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r3 : ∀ e : Fin 7,
    (weighted 7 (up12 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 3 e.val := by decide +kernel
def plan12 : IntegerMixer.Mixer (Nat.totient 12) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 12
  up := up12
  down := down12
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis12r0 ⟨e, he⟩
    · exact basis12r1 ⟨e, he⟩
    · exact basis12r2 ⟨e, he⟩
    · exact basis12r3 ⟨e, he⟩

private def positive16 : ℕ → ℕ
  | 0 => 0x7676976a000000000000000d657f3b5c0000000000000052fa5c65ce00000000000000a259a73968000000000000006dc522a726000000000000001789ba64fc0000000000000001167849e200143645a421
  | 1 => 0x15cd67d018000000000000029e0d2353d800000000000011994454a8e000000000000026ccd90a39b00000000000001fb2d6c009d8000000000000099c3c3febf8000000000000011c0e4743b0000000000000
  | 2 => 0x49c3f9fd700000000000001e7a2a7c9230000000000001902f77e6d2b0000000000005d0cd69ae0770000000000007a6a23957c550000000000003b8df7d0fad900000000000009ed26540be9000000000000005b4e33e64d
  | 3 => 0x5cfdc554e00000000000000b0c66b1c0b0000000000000492efc3d5df00000000000009d9a6f0ac0600000000000007b6ec39d334000000000000021eacbdcfff0000000000000027e761558f0000000000000
  | 4 => 0x4bacb377500000000000001eec760d94500000000000018fe150ce6a90000000000005ae40d87032900000000000073363508d75f00000000000034309ffdf8af000000000000073ca47b2ec30000000000000025302636a3
  | 5 => 0x2299c585f8000000000000040c241187d80000000000001a39f1a554c000000000000036a0ae6b75300000000000002873a4886bf800000000000009f46a87e278000000000000009162a199d0000000000000
  | 6 => 0xc6d92201000000000000004ffb59a34900000000000003f4581ed3150000000000000df2f06c356d00000000000010e0421622a30000000000000711fff8935b00000000000000d9696aca8700000000000000035adcd1af
  | 7 => 0x2b98ea2f0000000000000004fe498e96000000000000001f7189af69000000000000003ee3b08a54000000000000002bd0c2d4710000000000000009ca3e147600000000000000007a71c0970000000000000
  | _ => 0
private def negative16 : ℕ → ℕ
  | 0 => 0x80c7e3900000000000000032b756b89000000000000002709145b3d0000000000000084bb696c1d00000000000000989fd897ab000000000000003b7823dc3b00000000000000066f5d1f1f000000000000000000000000
  | 1 => 0x1722a702b000000000000009989d9e59b00000000000007eb1ff050070000000000001db3abcab767000000000000279d8b20d12100000000000013d0eb9ca851000000000000039add0f3b6d0000000000000041fda52ded
  | 2 => 0x4563d148d6000000000000084ac8282dec0000000000003762b3b6b8ba00000000000078d75e7c35a800000000000060dfbfcd05ea0000000000001c12ce3475ac000000000000027fd0c13f46000000000000
  | 3 => 0x631484e2d000000000000028bc37b9705000000000000213361be82310000000000007a40308675190000000000009e1b5e8982270000000000004a5db447a20f0000000000000b43d30f68bb000000000000004868655693
  | 4 => 0x46d30f2f52000000000000085ae994d97c00000000000036c90c074bf60000000000007428bb5c44e80000000000005890542d2ade000000000000170336be085c00000000000001773f75631a000000000000
  | 5 => 0x251867ff100000000000000f0c72f0c390000000000000c0ab80979450000000000002b2af8577cdd0000000000003580ef345873000000000000174e295b6aab00000000000002fdbc8d1e97000000000000000d31665bff
  | 6 => 0xb8bd5316200000000000001565f681db4000000000000088cb56d1f7e0000000000001176831e8d580000000000000c8b55fd673e00000000000002ef46564eb4000000000000002750f76e22000000000000
  | 7 => 0x2f24d5b10000000000000012c6c3132900000000000000ea9821b505000000000000032cfd7c6f4d00000000000003bf19b442330000000000000183125dd47b000000000000002bf189df5700000000000000009fd3bccf
  | _ => 0
private def up16 (r t : ℕ) := readWeight 48 (positive16 r) t
private def down16 (r t : ℕ) := readWeight 48 (negative16 r) t
set_option maxHeartbeats 0 in
private theorem basis16r0 : ∀ e : Fin 15,
    (weighted 15 (up16 0) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 0) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r1 : ∀ e : Fin 15,
    (weighted 15 (up16 1) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 1) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r2 : ∀ e : Fin 15,
    (weighted 15 (up16 2) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 2) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r3 : ∀ e : Fin 15,
    (weighted 15 (up16 3) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 3) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r4 : ∀ e : Fin 15,
    (weighted 15 (up16 4) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 4) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r5 : ∀ e : Fin 15,
    (weighted 15 (up16 5) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 5) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r6 : ∀ e : Fin 15,
    (weighted 15 (up16 6) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 6) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r7 : ∀ e : Fin 15,
    (weighted 15 (up16 7) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 7) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 7 e.val := by decide +kernel
def plan16 : IntegerMixer.Mixer (Nat.totient 16) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord 16
  up := up16
  down := down16
  basis r hr e he := by
    change r < 8 at hr
    change e < 15 at he
    interval_cases r
    · exact basis16r0 ⟨e, he⟩
    · exact basis16r1 ⟨e, he⟩
    · exact basis16r2 ⟨e, he⟩
    · exact basis16r3 ⟨e, he⟩
    · exact basis16r4 ⟨e, he⟩
    · exact basis16r5 ⟨e, he⟩
    · exact basis16r6 ⟨e, he⟩
    · exact basis16r7 ⟨e, he⟩


private def positive11 : ℕ → ℕ
  | 0 => 0xadc268fcd62000000000000000000000002167234af2170000000000000000000000017f548dee2fcb800000000000000000000006205e5e7c060100000000000000000000000a677a99e6d5fcc00000000000000000000007a66317c85421000000000000000000000002578467ab236b80000000000000000000000041d367c2a2b700000000000000000000000001b3392d8b062000016bd4791a78823
  | 1 => 0x181f34e12b87ba0000000000000000000004d73faf2bcc0070000000000000000000003aa4cc19c61d6558000000000000000000010166022769645d1000000000000000000001e0941c9220b1025c00000000000000000001945f92a338ec391000000000000000000000986327652640525800000000000000000000182e9853678e3470000000000000000000000199856f6378f33a000000000000000000
  | 2 => 0x45827aec628990000000000000000000002ea4661f57bdf4d000000000000000000004275af005879923400000000000000000001d4c341a3d49496b400000000000000000005277db290f9caef5e000000000000000000066547b73ab2f229260000000000000000000392bb6d3b39de038400000000000000000000dc85848aa376502400000000000000000000145ae2ccc0221451000000000000000000000078d472f8ca4eb5
  | 3 => 0x7b1d31caf905060000000000000000000018948ad4542a25500000000000000000000127c80fe411a317e8000000000000000000050660e497a92961b000000000000000000009420b1e6b68064d6400000000000000000007a0e7af90b9ba583000000000000000000002c4a3928b40fad3680000000000000000000066ee9cc9280975d00000000000000000000004819559cfa16d46000000000000000000
  | 4 => 0x59f7d740e203b0000000000000000000003c074e5d1aca9530000000000000000000054ea050adf6e86dc00000000000000000002512d9ce65348c6cc000000000000000000066f74017346b3acfa00000000000000000007d3edca4535d3c35a000000000000000000043bac8b037dfc8b4c00000000000000000000f55e1c19cf4584dc000000000000000000001338f8462dea20a300000000000000000000003fc491077047ab
  | 5 => 0x3d47b22c0d7eaa000000000000000000000c2477debd922c300000000000000000000090b01bcaeacc9558000000000000000000026d0528ac355cedd000000000000000000004630bb892d0ded5bc00000000000000000003838b2d14a2f194500000000000000000000137253c42e5a35bd800000000000000000000290ec96d7b9a64b000000000000000000000016a80646f61a76a000000000000000000
  | 6 => 0x14f16e4ddfec60000000000000000000000ddd847bf851a3c00000000000000000000136bcda3871e02680000000000000000000085ef8892d2948120000000000000000000016d8b7032060c2d2400000000000000000001b1a7130ed7d34d5800000000000000000000e19fe0fb5f703668000000000000000000002fd09bcc8bb7d38000000000000000000000034ab2d1defb40460000000000000000000000085aa4c0a99ecc
  | 7 => 0x76e5d3833bbc00000000000000000000001752f55c43b24e00000000000000000000011267fff6d2846a0000000000000000000004864487b4260a5e0000000000000000000007ff5b41c44e7c22000000000000000000000632f7dca4ec40ba000000000000000000000209dfb1f1a2a02e00000000000000000000003f4ae677a3409a000000000000000000000001e11d704b658a0000000000000000000
  | 8 => 0x16185e7eee9f00000000000000000000000e7c48358cf971000000000000000000000140b531e565cfbc000000000000000000000881aa650cf69b940000000000000000000016bf5b673822ea22000000000000000000001a3e75ec3bf413ce000000000000000000000d1ed5c3611d704c00000000000000000000029e3e30e7905424000000000000000000000029f7794cd8a2370000000000000000000000005ba31f904809
  | 9 => 0x53691175f5c600000000000000000000001025fe17882f300000000000000000000000bae97c0f4e2c88000000000000000000000304d3cf04ae7890000000000000000000000531d54f2c04ef840000000000000000000003e24955924dcad000000000000000000000013704cefb59f0480000000000000000000000231f0bb94ca270000000000000000000000000f0d40e29e8e6000000000000000000
  | _ => 0
private def negative11 : ℕ → ℕ
  | 0 => 0x94935e45cd000000000000000000000000601a349830550000000000000000000000082d581f1718240000000000000000000000366c79cb89c03400000000000000000000008dedd8ff63f15600000000000000000000009e912dc2e88d3600000000000000000000004c02fb02b272f400000000000000000000000e57a190b15264000000000000000000000000d53f8576f5c5000000000000000000000000000000000000
  | 1 => 0x144045c8943050000000000000000000000d9d81838b3b929000000000000000000001372f0427d34b0e40000000000000000000089a4c5012138e66400000000000000000001854b125bc38b848600000000000000000001e68d133bd08a98ae00000000000000000001132c4d1f374232740000000000000000000044058c68367f77940000000000000000000006cccfc24ec29f1d00000000000000000000004f814103190631
  | 2 => 0x52b865933cd6d60000000000000000000010905cb92ca5a6d000000000000000000000c8150e151f38d868000000000000000000036ab682cc6dd532b00000000000000000000657b2dedaa03bd5840000000000000000000549ad12d510e4a9b000000000000000000001f58fe49ed38f2a68000000000000000000004c65afc1013d01d00000000000000000000003fd75ef4170cbd6000000000000000000
  | 3 => 0x679436cd047eb0000000000000000000004552b3f804f0303000000000000000000006272df93f0ed9c3c00000000000000000002b351f9c6e85c536c000000000000000000078df25866aa0bc93a0000000000000000000949a2d5c9a11573da000000000000000000051c2f16515620b1ec0000000000000000000131ffd2105c60f13c0000000000000000000019eee0347dda70b300000000000000000000006bba87f26f747b
  | 4 => 0x6ac7fc288c443e00000000000000000000153ed8ebb096cfd000000000000000000000fe80e1565b01e308000000000000000000044c212e676013223000000000000000000007d958fffdfa6e2b340000000000000000000661ae3cb6a8d6f9b000000000000000000002433c0202df28e98800000000000000000000502289a2b793c5500000000000000000000003116d01a95c12fe000000000000000000
  | 5 => 0x33b8770e3b9c50000000000000000000002262076ae9f131300000000000000000000306949f3b2233f14000000000000000000015020cd23e2c4c5fc000000000000000000039dca6f146aeafe5600000000000000000004589af99dcb6d5aaa000000000000000000024e60f1f4ff5fddc400000000000000000000814535fe57661b2c0000000000000000000009729673278f500d00000000000000000000001ad595e5208c1b
  | 6 => 0x18c403600a561a0000000000000000000004e277d0b375f6b00000000000000000000039dcaecaf375fad800000000000000000000f66b446379096fd000000000000000000001b8d61216fc4d8b1c000000000000000000015b907ba09e34ecd000000000000000000000753f2bd50fa3bed8000000000000000000000ecf3993228c8fb000000000000000000000007868f21a0f821a000000000000000000
  | 7 => 0x64c71f944078000000000000000000000042655d2af5dd300000000000000000000005c702bfcad4d100000000000000000000002788e2b07afffae0000000000000000000006acbc0bd2bb33c30000000000000000000007ce8646f6012c6c0000000000000000000003fa8e0ac4a24f4c0000000000000000000000d110f0228a2e5200000000000000000000000da921228a94998000000000000000000000001fcf02121f010
  | 8 => 0x1a01c9edc61fe0000000000000000000000512ec2512dce700000000000000000000003b494eeef797fa8000000000000000000000f80cd3f81bfd150000000000000000000001b159ddca3dcffd40000000000000000000014a87047277f21900000000000000000000006a33cdde1a44d680000000000000000000000c71274e47e37b00000000000000000000000059bd7bcd3d81e000000000000000000
  | 9 => 0x4719e18201a000000000000000000000002e49d8f13119400000000000000000000003f823f387677d80000000000000000000001aab65bc75881a0000000000000000000000465f1f7fdc6255c0000000000000000000004fcb303e069290800000000000000000000026fba2f419ed2580000000000000000000000789e8aa8f480400000000000000000000000073bc1cda82b5a0000000000000000000000000ee3fab90884
  | _ => 0
private def up11 (r t : ℕ) := readWeight 72 (positive11 r) t
private def down11 (r t : ℕ) := readWeight 72 (negative11 r) t
set_option maxHeartbeats 0 in
private theorem basis11r0 : ∀ e : Fin 19,
    (weighted 19 (up11 0) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 0) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r1 : ∀ e : Fin 19,
    (weighted 19 (up11 1) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 1) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r2 : ∀ e : Fin 19,
    (weighted 19 (up11 2) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 2) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r3 : ∀ e : Fin 19,
    (weighted 19 (up11 3) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 3) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r4 : ∀ e : Fin 19,
    (weighted 19 (up11 4) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 4) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r5 : ∀ e : Fin 19,
    (weighted 19 (up11 5) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 5) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r6 : ∀ e : Fin 19,
    (weighted 19 (up11 6) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 6) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r7 : ∀ e : Fin 19,
    (weighted 19 (up11 7) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 7) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 7 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r8 : ∀ e : Fin 19,
    (weighted 19 (up11 8) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 8) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 8 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis11r9 : ∀ e : Fin 19,
    (weighted 19 (up11 9) (fun t => t ^ e.val) : ℤ) - (weighted 19 (down11 9) (fun t => t ^ e.val) : ℤ) =
      (6402373705728000 : ℤ) * baseCoord 11 9 e.val := by decide +kernel
def plan11 : IntegerMixer.Mixer (Nat.totient 11) where
  samples := 19
  den := 6402373705728000
  positive := by decide
  H := baseCoord 11
  up := up11
  down := down11
  basis r hr e he := by
    change r < 10 at hr
    change e < 19 at he
    interval_cases r
    · exact basis11r0 ⟨e, he⟩
    · exact basis11r1 ⟨e, he⟩
    · exact basis11r2 ⟨e, he⟩
    · exact basis11r3 ⟨e, he⟩
    · exact basis11r4 ⟨e, he⟩
    · exact basis11r5 ⟨e, he⟩
    · exact basis11r6 ⟨e, he⟩
    · exact basis11r7 ⟨e, he⟩
    · exact basis11r8 ⟨e, he⟩
    · exact basis11r9 ⟨e, he⟩

private def positive28 : ℕ → ℕ
  | 0 => 0x151856fddea08f800000000000000000000000000000062b680eba4f1761800000000000000000000000000000715bd5ac879785d800000000000000000000000000000318ee874c848a3346000000000000000000000000000009d0c8be72da7c68c100000000000000000000000000000f3a326ff06b776a3d00000000000000000000000000000bd657ba223e64722a00000000000000000000000000000483bd1a90cc58e8ce000000000000000000000000000000c892e45b3882f39b8000000000000000000000000000000d56e7d8cc0be04d80000000000000000000000000000000383a480da98d120000003cee789dd76b03e74c
  | 1 => 0x3fd5517af33189238000000000000000000000000000134aae54d7d4cf99f0980000000000000000000000000170b2f012796cdf5a8ae80000000000000000000000000a9222677a2a3d19ac6b6000000000000000000000000023932fd279f209f2308e200000000000000000000000003b9ff41d95456b062cfcd00000000000000000000000003362d6e491e429ba1b88b000000000000000000000000016a6df3f94cfb148dc3be000000000000000000000000004e594adbbcbd460bed120000000000000000000000000007a2e7656ab242c13235800000000000000000000000000053c81e135040ceeb1a800000000000000000000000
  | 2 => 0xa18b93f5bec0b658b000000000000000000000000000a0256e8eaf21810c6ab000000000000000000000000015fa2c0d13d2472451c850000000000000000000000000fbb4f0a3c717a872e50ad0000000000000000000000004cdd0889d1df40ca39bf8e000000000000000000000000b4be7964922110fe973b6e000000000000000000000000d7e3f6cd322e27c855e44a0000000000000000000000008484fafb2a3f0f7054487a00000000000000000000000028bf160bffe05eec4989f700000000000000000000000005d9b4b1bad82fc68dffb70000000000000000000000000057b8058e13492cd3842100000000000000000000000000016e408aa03220523109
  | 3 => 0x1749e43ff1282374fb0000000000000000000000000007043ff11db9657b13ff800000000000000000000000008596c1694b6d92f21b3980000000000000000000000003cfc539d64d423bb23b9e0000000000000000000000000cbf2247904bc752e9c228000000000000000000000000152e1d21a3a584dc4f53310000000000000000000000001206f4ba56a01c39cdb9b900000000000000000000000007cacde14aa4d2bbe4b56600000000000000000000000001a03d961de44a631266e900000000000000000000000000255ab76bedbd574afd4b8000000000000000000000000001162799b1877f903781800000000000000000000000
  | 4 => 0xf668772d4d9c8e23f000000000000000000000000000f372591e8d54241c0f900000000000000000000000002145514a852c5da3b132d00000000000000000000000017b176d1f519b88a9f481b00000000000000000000000072fffe11b11eee9f6ec9e60000000000000000000000010c0f4e8706882b9bbfbb0a0000000000000000000000013c4d3f752649e10d2ff50a000000000000000000000000beab03b48b34086da43dc600000000000000000000000038e9376da878fc57f6e74b00000000000000000000000007b7810911e36e177ca30d000000000000000000000000006379e2c189ed242a2c590000000000000000000000000000e80ecac1acfe0a930f
  | 5 => 0xe23e4b6466f98bdba80000000000000000000000000043de19c714d8c0361c480000000000000000000000000505387b3323f3e6002ff0000000000000000000000000246c8e832640b993a365a000000000000000000000000078bfed696a958d724d32f0000000000000000000000000c64cce49e2184a570146f0000000000000000000000000a5ffa446ab023af5e0858000000000000000000000000045f5bbac14dc97a6030a200000000000000000000000000dfbe540041ddc1f7ad4280000000000000000000000000126725cc2aaf313fab5080000000000000000000000000006d1a68ddfc85cf2dfd000000000000000000000000
  | 6 => 0x488c26e50f0e4575c0000000000000000000000000004759cc27c7597b1a72c000000000000000000000000009b29d4d8eb40c968d64400000000000000000000000006dbfb16cc3663c7a6dbf40000000000000000000000002101febdfea2482086f7980000000000000000000000004c1455945667acf16519b800000000000000000000000058687089cbac0723cbac08000000000000000000000000342218132f714f1cca3f680000000000000000000000000f09d4bf9a696fe9eb574c00000000000000000000000001ebf53f4b05e809259c5c0000000000000000000000000015f7968be7bb60d957740000000000000000000000000000270c74c69f088e0764
  | 7 => 0x23f41a75de6bf51620000000000000000000000000000ab9936abe02366f6a4000000000000000000000000000c9b8388410536450792000000000000000000000000005ab2edac84bf42e789600000000000000000000000000129737ec113259cd2c5b400000000000000000000000001e1998fbebba8f7177948000000000000000000000000018b5eb591dde3415b8ae400000000000000000000000000a1faedbfa384553641c0000000000000000000000000001ef993711977afdb90ea00000000000000000000000000025c301c95ec9da414f400000000000000000000000000000c1994e73df021758a000000000000000000000000
  | 8 => 0x6b6bc7459a1632e20000000000000000000000000000690c8912ae6e0518cc000000000000000000000000000e2e4126ef0338f080ba000000000000000000000000009f26b48b2a99f0c0ba3000000000000000000000000002f5f20f053f49d927136400000000000000000000000006bbef79d0633b8e196cc800000000000000000000000007b06fd4ad51ce314ec964000000000000000000000000046d074273f469f5f53750000000000000000000000000013b8d10b5b29ba26fbbba00000000000000000000000000262f4a05433e2974ea4c00000000000000000000000000018eb7a60a5276dc97e20000000000000000000000000000025e7c382239ddbaa0
  | 9 => 0x2064e06ba68aa30500000000000000000000000000000998d2ca8a685b7c758000000000000000000000000000b305bde624439038f18000000000000000000000000004fafcf3f68de63a64060000000000000000000000000010212459b1a16517bcc40000000000000000000000000019b2b6eee210f0aba9550000000000000000000000000014a73535926b53359711000000000000000000000000000837db8d33608f21848e000000000000000000000000000181d07fed724213a3d300000000000000000000000000001b99be346b91135121800000000000000000000000000000803f0cc9f149cce1800000000000000000000000
  | 10 => 0x3e360b52f53b94f000000000000000000000000000003c68c1b50472e115100000000000000000000000000008163efadf99bb6394d00000000000000000000000000059db0420d88cddfecd3000000000000000000000000001a6bb9236a57893853c6000000000000000000000000003b2fc3ce567d0fa3203a0000000000000000000000000042489112c3404062650a0000000000000000000000000025321e362d8e02da4576000000000000000000000000000a02633ba33e92c8d5db00000000000000000000000000012789d5fd420ea2578500000000000000000000000000000b40376e79b6b1a6b90000000000000000000000000000000f7b62c416631ca7
  | 11 => 0xbff16ae0a5c29180000000000000000000000000000038650da75dd26f8d80000000000000000000000000000411bd961d3712897300000000000000000000000000001ca4ca55742158395e00000000000000000000000000005b73e017669a38ee1100000000000000000000000000008f28bb2e45dcbe6cdd00000000000000000000000000007084fc380781023c6400000000000000000000000000002b809888fa4f02dcd6000000000000000000000000000007adf850ca1d93aac180000000000000000000000000000085990f34cd8d8ae18000000000000000000000000000000242b645a63f6145000000000000000000000000
  | _ => 0
private def negative28 : ℕ → ℕ
  | 0 => 0xedb84a7523f360000000000000000000000000000000e4f3a668b21e608000000000000000000000000000001e5bdf23af6167556000000000000000000000000000014d911764d6c4a8b94000000000000000000000000000060c7eff8d49ce8a7ec0000000000000000000000000000d55723ea29b296ba200000000000000000000000000000ea40567bf1f65bd0dc000000000000000000000000000080429b38d54520959800000000000000000000000000002174f744275ebc671e000000000000000000000000000003b528ad7415efa9f8000000000000000000000000000000224f4261693ee78e0000000000000000000000000000000000000000000000
  | 1 => 0x2c506286ce98f8d630000000000000000000000000002bfc30eaeca0161fafb0000000000000000000000000060ba00591e7ac4d008550000000000000000000000000455f00f19d7866c4fea55000000000000000000000000153c6e88bc0021650e481e0000000000000000000000003219f52e52c6ceab63f76e0000000000000000000000003c1f284ee8638c07a544ca0000000000000000000000002529c55e9e683a85dffbea0000000000000000000000000b8fd79795e10ac93d6acf00000000000000000000000001b345756bb7f6bd9e72a7000000000000000000000000001b7da892d7e17ce24e910000000000000000000000000000e0e3aabcecd178d8b1
  | 2 => 0xe89055d7ca1886ad5600000000000000000000000000463053986161ec473abc000000000000000000000000053b25b42abfeca5932eb6000000000000000000000000264fae85d80363ebe2b79000000000000000000000000080912d071e63b5f817daec000000000000000000000000d6a6030bc8c4403ff7c6a8000000000000000000000000b7f35e5ba1e5c8d24d235c000000000000000000000000505e822e185549aeeb3f100000000000000000000000001118144ab38d19d10ff2fe000000000000000000000000019a39ddaf1a0a105f7bfc000000000000000000000000000e17124eabd6ce0cbeae00000000000000000000000
  | 3 => 0x10305af8c3eb1a7d9d000000000000000000000000001006184f14ea0db479390000000000000000000000000231dfbf9291828175e3fb0000000000000000000000001913f720937c02bac1f5370000000000000000000000007a28134fb3ecf7648694e20000000000000000000000011e170153e42f530fd6235a00000000000000000000000153cb0ea701d114986de656000000000000000000000000ced1237d4fd2b71b28336e0000000000000000000000003eb49c813e0d8be12b59b100000000000000000000000008c1ea61d928087180491d0000000000000000000000000079621bc43cf8feab5d7f0000000000000000000000000001630145b475036f5dab
  | 4 => 0x162293d686b5c6f9e82000000000000000000000000006a7d11ee8891f3988ce400000000000000000000000007e6616e997e0a3dc052120000000000000000000000003985a492a292777dfda470000000000000000000000000bf94173b0f780f5cba27840000000000000000000000013c941b9df4a570e5d3b1980000000000000000000000010b565f1975fc2b85c10c340000000000000000000000007229dc8d4e55319a7b51f00000000000000000000000001753a75cea4befe65d5c3a0000000000000000000000000200a1e56d13cefbac8724000000000000000000000000000d1f9edec51577f5c37a00000000000000000000000
  | 5 => 0x9d91a5509d31a42380000000000000000000000000009b58291be1cffaa0c140000000000000000000000000152cec1466f132d37d5780000000000000000000000000f081686add0f1d955ffac00000000000000000000000048a9b230b3aedce9824f30000000000000000000000000a878cc7601e77a913db608000000000000000000000000c5579075cbe8cdbc8ba17000000000000000000000000075b39720df2f5f5edd5c18000000000000000000000000228c46a286f2a44c016498000000000000000000000000048bd768a28fac3c2adca40000000000000000000000000036f5bb199c960bb0431800000000000000000000000000006d9888f29825a8557c
  | 6 => 0x680bdd666be119d1f8000000000000000000000000001f20fd8eba856c1f92d0000000000000000000000000024b9793a285c858c435980000000000000000000000001095fb50e286c460cac0c000000000000000000000000036b387e81acad2f57fb2700000000000000000000000005938a947b66353adba2de000000000000000000000000049fc18c2ed898d9d4234700000000000000000000000001ebff21ec7702dd21ec6c00000000000000000000000000602d5410fa5eb0d7ef79800000000000000000000000000799de91eb851e7a087d000000000000000000000000000029978ba9dcbba1d49f800000000000000000000000
  | 7 => 0x1919f611ad287b68c000000000000000000000000000189ee6e3ca6f4d2c03400000000000000000000000000355e2bff07800962e87400000000000000000000000002599065859570493a930c0000000000000000000000000b406904c7acc1fa48557800000000000000000000000019c496593e9660832a47080000000000000000000000001db04b528c2d9dfec21368000000000000000000000000114cb49db7547296762c9800000000000000000000000004e7321d41db5412e61e3c000000000000000000000000009bf4eb5f1b165a4de4840000000000000000000000000006a25369a8e2aba7a9e400000000000000000000000000000ace295e7c7181849c
  | 8 => 0x99a4645a6631813300000000000000000000000000002dae8f129882d32def800000000000000000000000000357d5451ca34bd671628000000000000000000000000017ef3bc9c6bedda59786000000000000000000000000004e04fb2fe13aa768fc04000000000000000000000000007d55d259e3d6a150a4490000000000000000000000000065d2f4dbc0a6dcbb425f00000000000000000000000000291d0d38d16b7126d3fe0000000000000000000000000007b22461c1d07e08064d00000000000000000000000000009138f97d9b8e637743800000000000000000000000000002c1abc0651e4713ba800000000000000000000000
  | 9 => 0x16af4af2c171cbfd0000000000000000000000000000161c471435ca0d83e10000000000000000000000000002f91692b97f91e09ebb0000000000000000000000000021355ae0964d18cb970f000000000000000000000000009d3bf88888095834e4a2000000000000000000000000016305e099ed88ab39ab6a000000000000000000000000019193d13c3862238caad600000000000000000000000000e4464c81176c56c2cb9e000000000000000000000000003e7d384fcf77f9d71291000000000000000000000000000760a35cadaf5451afe500000000000000000000000000004a45384e47e01b673f0000000000000000000000000000006af2bd1e71924a23
  | 10 => 0x58ada09312f5176200000000000000000000000000001a2a3decd74253e4940000000000000000000000000001e5bcea47ec63ab58a2000000000000000000000000000d6f68648a22c86a0d30000000000000000000000000002b340e53e3bdfcdb6b0400000000000000000000000000443a0877115225476038000000000000000000000000003637668762e2b9dae094000000000000000000000000001541a358b97f79df37b00000000000000000000000000003d238c087cda938065a000000000000000000000000000044158b49b021ae5254000000000000000000000000000001306f187f888e620a00000000000000000000000
  | 11 => 0x86e8d221c68484000000000000000000000000000000827d4cfb32367078000000000000000000000000000011637bf89d7304bfec0000000000000000000000000000c02a466fb8816fe00800000000000000000000000000038233e03c7c4e8bab280000000000000000000000000007cc4228e2e555c476f00000000000000000000000000008a5d4770566153f07d80000000000000000000000000004cb0e261172ba402d50000000000000000000000000000144fd923ba30dae2e94000000000000000000000000000024b6344af268da58180000000000000000000000000000015c0f583b3e5e99fc00000000000000000000000000000001cdc63882d7f328
  | _ => 0
private def up28 (r t : ℕ) := readWeight 92 (positive28 r) t
private def down28 (r t : ℕ) := readWeight 92 (negative28 r) t
set_option maxHeartbeats 0 in
private theorem basis28r0 : ∀ e : Fin 23,
    (weighted 23 (up28 0) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 0) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r1 : ∀ e : Fin 23,
    (weighted 23 (up28 1) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 1) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r2 : ∀ e : Fin 23,
    (weighted 23 (up28 2) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 2) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r3 : ∀ e : Fin 23,
    (weighted 23 (up28 3) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 3) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r4 : ∀ e : Fin 23,
    (weighted 23 (up28 4) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 4) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r5 : ∀ e : Fin 23,
    (weighted 23 (up28 5) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 5) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r6 : ∀ e : Fin 23,
    (weighted 23 (up28 6) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 6) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r7 : ∀ e : Fin 23,
    (weighted 23 (up28 7) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 7) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 7 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r8 : ∀ e : Fin 23,
    (weighted 23 (up28 8) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 8) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 8 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r9 : ∀ e : Fin 23,
    (weighted 23 (up28 9) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 9) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 9 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r10 : ∀ e : Fin 23,
    (weighted 23 (up28 10) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 10) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 10 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis28r11 : ∀ e : Fin 23,
    (weighted 23 (up28 11) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down28 11) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 28 11 e.val := by decide +kernel
def plan28 : IntegerMixer.Mixer (Nat.totient 28) where
  samples := 23
  den := 1124000727777607680000
  positive := by decide
  H := baseCoord 28
  up := up28
  down := down28
  basis r hr e he := by
    change r < 12 at hr
    change e < 23 at he
    interval_cases r
    · exact basis28r0 ⟨e, he⟩
    · exact basis28r1 ⟨e, he⟩
    · exact basis28r2 ⟨e, he⟩
    · exact basis28r3 ⟨e, he⟩
    · exact basis28r4 ⟨e, he⟩
    · exact basis28r5 ⟨e, he⟩
    · exact basis28r6 ⟨e, he⟩
    · exact basis28r7 ⟨e, he⟩
    · exact basis28r8 ⟨e, he⟩
    · exact basis28r9 ⟨e, he⟩
    · exact basis28r10 ⟨e, he⟩
    · exact basis28r11 ⟨e, he⟩

def choosePlan30 (d : ℕ) (hd : Supported30 d) : {M : IntegerMixer.Mixer d.totient // M.H = baseCoord d} := by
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

namespace SmallModAP.FactorCyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.ComponentCyclo
open PrimePowerAP.FactorMixer PrimePowerAP.FactorBasis PrimePowerAP.IntegerMixer
open PrimePowerAP.FactorMachine PrimePowerAP.FactorCyclo
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ScalarLayers30 SmallModAP.ClassProduct30
open SmallModAP.Cyclo30 SmallModAP.Plans30

def bits30 (q k : ℕ) := SmallModAP.width q * SmallModAP.span q k
def period30 (q k : ℕ) := FactorMixer.modulus (Group30.size q) (bits30 q k)
noncomputable def evaluation30 {q d : ℕ} {p1 p2 : Bool} (A : Table30 q p1 p2 d) (k r : ℕ) : ℤ :=
  (signedPoly30 A r k).eval ((2 ^ (SmallModAP.width q) : ℕ) : ℤ)

structure Layer30 {q d : ℕ} {p1 p2 : Bool} (A : Table30 q p1 p2 d) (k : ℕ) where
  data : Fin d.totient → ℕ
  valid : ∀ r : Fin d.totient, (data r : ℤ) ≡ evaluation30 A k r.val [ZMOD (period30 q k : ℤ)]

theorem size_pos {q : ℕ} (hq : SmallModAP.Good q) : 0 < Group30.size q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem period30_pos {q : ℕ} (hq : SmallModAP.Good q) (k : ℕ) : 0 < period30 q k :=
  Nat.mul_pos (size_pos hq) (Nat.two_pow_pos _)

noncomputable def initialWord30 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :=
  let A := table30 hq p1 p2 hp1 hp2 hd
  let up := ∑ c ∈ range (size q), if A.coord r c = 1 then first.data c else 0
  let down := ∑ c ∈ range (size q), if A.coord r c = -1 then first.data c else 0
  PrimePowerAP.FactorMixer.difference (size q) (bits30 q 1) up down

theorem initialWord30_eq {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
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

private theorem reduced_valid30 {q d a k : ℕ} {p1 p2 : Bool} {A : Table30 q p1 p2 d} (x : Layer30 A a) (ha : a ≤ k)
    (j : ℕ) (hj : j < d.totient) :
    (FactorBasis.extend x.data j : ℤ) ≡ evaluation30 A a j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q a := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le ha)
  have div : period30 q k ∣ period30 q a := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  unfold FactorBasis.extend
  rw [dite_eq_left hj]
  exact (x.valid ⟨j, hj⟩).of_dvd (by exact_mod_cast div)

theorem eval30_add {q d r : ℕ} {p1 p2 : Bool} (hq : SmallModAP.Good q) (A : Table30 q p1 p2 d) (hr : r < d.totient) (a b : ℕ) :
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

private theorem unpackFin_packFin {n : ℕ} (w : ℕ) {f : Fin n → ℕ} (hfit : ∀ r, f r < 2 ^ w) (r : Fin n) :
    unpackFin w r.val (packFin w (List.ofFn f)) = f r := by
  have h := unpackFin_packFin_list w (List.ofFn f) (by intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hfit j)
    r.val (by simp)
  simpa using h

private theorem read_reverse_ofFn {n : ℕ} (f : ℕ → ℕ) (i : ℕ) :
    IntegerMachine.read (List.ofFn (fun k : Fin n => f (n - 1 - k.val))).reverse i = if i < n then f i else 0 := by
  unfold IntegerMachine.read
  by_cases hi : i < n
  · have hlen : (List.ofFn (fun k : Fin n => f (n - 1 - k.val))).reverse.length = n := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem_reverse]
    simp [hi]; congr 1; omega
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hi]

private theorem collect_read {n : ℕ} {f : ℕ → ℕ} {next : (ℕ → ℕ) → ℕ} :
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

private theorem init_valid30 {q d k : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (hk : 1 ≤ k) (j : ℕ) (hj : j < d.totient) :
    ((if j < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first j else 0 : ℕ) : ℤ) ≡
      evaluation30 (table30 hq p1 p2 hp1 hp2 hd) 1 j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q 1 := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le hk)
  have div : period30 q k ∣ period30 q 1 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [ite_eq_left hj, initialWord30_eq]
  exact (FactorMixer.normalized_congr (period30_pos hq 1) _).of_dvd (by exact_mod_cast div)

noncomputable def packedOutputsFrom1 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) : ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q 2) true
      (IntegerMachine.read xs) (IntegerMachine.read xs) (packFin (bits30 q 2 + 6))) d.totient []

noncomputable def fromPackedFrom1 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (val : ℕ) (checked : val = packedOutputsFrom1 hq p1 p2 hp1 hp2 hd first) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) 2 where
  data r := unpackFin (bits30 q 2 + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

noncomputable def packedOutputs1With {q d b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b) : ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (1 + b)) false
      (IntegerMachine.read xs) (FactorBasis.extend v.data) (packFin (bits30 q (1 + b) + 6))) d.totient []

noncomputable def fromPacked1With {q d b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (val : ℕ) (checked : val = packedOutputs1With hq hd first v) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (1 + b) where
  data r := unpackFin (bits30 q (1 + b) + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

noncomputable def packedOutputs2 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) : ℕ :=
  FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (a + b)) sq
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) (packFin (bits30 q (a + b) + 6))

noncomputable def fromPacked2 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (hsq : sq = true → FactorBasis.extend u.data = FactorBasis.extend v.data)
    (val : ℕ) (checked : val = packedOutputs2 hq hd u v sq) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (a + b) where
  data r := unpackFin (bits30 q (a + b) + 6) r.val val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

noncomputable def combinedData30 {q k : ℕ} (hq : SmallModAP.Good q)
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

namespace SmallModAP.TraceTables30

def positive30 : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 1, 1, 4, 0 => [1025,2049,4098]
  | 1, 1, 4, 1 => [1025,4114]
  | 1, 1, 4, 2 => [1025,2049]
  | 1, 1, 4, 3 => [1025]
  | 1, 1, 12, 0 => [1025,2049,3074,4098,6146,6161,12292,12322]
  | 1, 1, 12, 1 => [1025,3090,4114,6145,6162,12308,12338]
  | 1, 1, 12, 2 => [1025,2049,6161,12290,12324]
  | 1, 1, 12, 3 => [1025,3074,12306,12340]
  | 1, 1, 12, 4 => [1025,2049,3090,4098,12322]
  | 1, 1, 12, 5 => [1025,4114,6145,12338]
  | 1, 1, 12, 6 => [1025,2049,3074,6146,6161]
  | 1, 1, 12, 7 => [1025,3090,6145,6162]
  | 1, 1, 12, 8 => [1025,2049,4098,6161]
  | 1, 1, 12, 9 => [1025,3074,4114]
  | 1, 1, 12, 10 => [1025,2049,3090,12290]
  | 1, 1, 12, 11 => [1025,6145,12306]
  | 1, 1, 16, 0 => [1025,2049,4098,8196,16392]
  | 1, 1, 16, 1 => [1025,4114,8212,16408]
  | 1, 1, 16, 2 => [1025,2049,8228,16424]
  | 1, 1, 16, 3 => [1025,8244,16440]
  | 1, 1, 16, 4 => [1025,2049,4098,16456]
  | 1, 1, 16, 5 => [1025,4114,16472]
  | 1, 1, 16, 6 => [1025,2049,16488]
  | 1, 1, 16, 7 => [1025,16504]
  | 1, 1, 16, 8 => [1025,2049,4098,8196]
  | 1, 1, 16, 9 => [1025,4114,8212]
  | 1, 1, 16, 10 => [1025,2049,8228]
  | 1, 1, 16, 11 => [1025,8244]
  | 1, 1, 16, 12 => [1025,2049,4098]
  | 1, 1, 16, 13 => [1025,4114]
  | 1, 1, 16, 14 => [1025,2049]
  | 1, 1, 16, 15 => [1025]
  | 1, 1, 28, 0 => [1025,2049,4098,7174,14342,14353,14385,14417,28684,28706,28770,28834]
  | 1, 1, 28, 1 => [1025,4114,7190,14337,14358,14369,14401,28700,28722,28786,28850]
  | 1, 1, 28, 2 => [1025,2049,7206,14353,14374,14385,14417,28674,28716,28738,28802]
  | 1, 1, 28, 3 => [1025,7222,14337,14369,14390,14401,28690,28732,28754,28818]
  | 1, 1, 28, 4 => [1025,2049,4098,7238,14353,14385,14406,14417,28706,28748,28770,28834]
  | 1, 1, 28, 5 => [1025,4114,7254,14337,14369,14401,14422,28722,28764,28786,28850]
  | 1, 1, 28, 6 => [1025,2049,14353,14385,14417,28674,28738,28780,28802]
  | 1, 1, 28, 7 => [1025,7174,14369,14401,28690,28754,28796,28818]
  | 1, 1, 28, 8 => [1025,2049,4098,7190,14385,14417,28706,28770,28812,28834]
  | 1, 1, 28, 9 => [1025,4114,7206,14337,14401,28722,28786,28828,28850]
  | 1, 1, 28, 10 => [1025,2049,7222,14353,14417,28674,28738,28802,28844]
  | 1, 1, 28, 11 => [1025,7238,14337,14369,28690,28754,28818,28860]
  | 1, 1, 28, 12 => [1025,2049,4098,7254,14353,14385,28706,28770,28834]
  | 1, 1, 28, 13 => [1025,4114,14337,14369,14401,28722,28786,28850]
  | 1, 1, 28, 14 => [1025,2049,7174,14342,14353,14385,14417,28738,28802]
  | 1, 1, 28, 15 => [1025,7190,14337,14358,14369,14401,28754,28818]
  | 1, 1, 28, 16 => [1025,2049,4098,7206,14353,14374,14385,14417,28770,28834]
  | 1, 1, 28, 17 => [1025,4114,7222,14337,14369,14390,14401,28786,28850]
  | 1, 1, 28, 18 => [1025,2049,7238,14353,14385,14406,14417,28674,28802]
  | 1, 1, 28, 19 => [1025,7254,14337,14369,14401,14422,28690,28818]
  | 1, 1, 28, 20 => [1025,2049,4098,14353,14385,14417,28706,28834]
  | 1, 1, 28, 21 => [1025,4114,7174,14369,14401,28722,28850]
  | 1, 1, 28, 22 => [1025,2049,7190,14385,14417,28674,28738]
  | 1, 1, 28, 23 => [1025,7206,14337,14401,28690,28754]
  | 1, 1, 28, 24 => [1025,2049,4098,7222,14353,14417,28706,28770]
  | 1, 1, 28, 25 => [1025,4114,7238,14337,14369,28722,28786]
  | 1, 1, 28, 26 => [1025,2049,7254,14353,14385,28674,28738,28802]
  | 1, 1, 28, 27 => [1025,14337,14369,14401,28690,28754,28818]
  | 1, 2, 1, 0 => [1025,1281]
  | 1, 2, 1, 1 => [1025]
  | 1, 2, 2, 0 => [1025,1281,2049,2305]
  | 1, 2, 2, 1 => [1025,1281]
  | 1, 2, 2, 2 => [1025,2049]
  | 1, 2, 2, 3 => [1025,2305]
  | 1, 2, 3, 0 => [1025,1281,3074,3330]
  | 1, 2, 3, 1 => [1025,1281,3090,3346]
  | 1, 2, 3, 2 => [1025,1281]
  | 1, 2, 3, 3 => [1025,3074,3345]
  | 1, 2, 3, 4 => [1025,3090,3329]
  | 1, 2, 3, 5 => [1025,3329,3345]
  | 1, 2, 4, 0 => [1025,1281,2049,2305,4098,4354]
  | 1, 2, 4, 1 => [1025,1281,4114,4370]
  | 1, 2, 4, 2 => [1025,1281,2049,2305]
  | 1, 2, 4, 3 => [1025,1281]
  | 1, 2, 4, 4 => [1025,2049,4098]
  | 1, 2, 4, 5 => [1025,2305,4114]
  | 1, 2, 4, 6 => [1025,2049,4354]
  | 1, 2, 4, 7 => [1025,2305,4370]
  | 1, 2, 5, 0 => [1025,1281,5124,5380]
  | 1, 2, 5, 1 => [1025,1281,5140,5396]
  | 1, 2, 5, 2 => [1025,1281,5156,5412]
  | 1, 2, 5, 3 => [1025,1281,5172,5428]
  | 1, 2, 5, 4 => [1025,1281]
  | 1, 2, 5, 5 => [1025,5124,5393,5409,5425]
  | 1, 2, 5, 6 => [1025,5140,5377,5409,5425]
  | 1, 2, 5, 7 => [1025,5156,5377,5393,5425]
  | 1, 2, 5, 8 => [1025,5172,5377,5393,5409]
  | 1, 2, 5, 9 => [1025,5377,5393,5409,5425]
  | 1, 2, 6, 0 => [1025,1281,2049,2305,3074,3330,6146,6161,6402,6417]
  | 1, 2, 6, 1 => [1025,1281,3090,3346,6145,6162,6401,6418]
  | 1, 2, 6, 2 => [1025,1281,2049,2305,6161,6417]
  | 1, 2, 6, 3 => [1025,1281,3074,3330]
  | 1, 2, 6, 4 => [1025,1281,2049,2305,3090,3346]
  | 1, 2, 6, 5 => [1025,1281,6145,6401]
  | 1, 2, 6, 6 => [1025,2049,3074,3345,6146,6161]
  | 1, 2, 6, 7 => [1025,2305,3090,3329,6145,6162]
  | 1, 2, 6, 8 => [1025,2049,3329,3345,6161,6401]
  | 1, 2, 6, 9 => [1025,2305,3074,3345,6402,6417]
  | 1, 2, 6, 10 => [1025,2049,3090,3329,6401,6418]
  | 1, 2, 6, 11 => [1025,2305,3329,3345,6145,6417]
  | 1, 2, 9, 0 => [1025,1281,3074,3330,9222,9478]
  | 1, 2, 9, 1 => [1025,1281,3090,3346,9238,9494]
  | 1, 2, 9, 2 => [1025,1281,9254,9510]
  | 1, 2, 9, 3 => [1025,1281,3074,3330,9270,9526]
  | 1, 2, 9, 4 => [1025,1281,3090,3346,9286,9542]
  | 1, 2, 9, 5 => [1025,1281,9302,9558]
  | 1, 2, 9, 6 => [1025,1281,3074,3330]
  | 1, 2, 9, 7 => [1025,1281,3090,3346]
  | 1, 2, 9, 8 => [1025,1281]
  | 1, 2, 9, 9 => [1025,3074,3345,9222,9523]
  | 1, 2, 9, 10 => [1025,3090,3329,9238,9539]
  | 1, 2, 9, 11 => [1025,3329,3345,9254,9555]
  | 1, 2, 9, 12 => [1025,3074,3345,9270,9475]
  | 1, 2, 9, 13 => [1025,3090,3329,9286,9491]
  | 1, 2, 9, 14 => [1025,3329,3345,9302,9507]
  | 1, 2, 9, 15 => [1025,3074,3345,9475,9523]
  | 1, 2, 9, 16 => [1025,3090,3329,9491,9539]
  | 1, 2, 9, 17 => [1025,3329,3345,9507,9555]
  | 1, 2, 11, 0 => [1025,1281,11274,11530]
  | 1, 2, 11, 1 => [1025,1281,11290,11546]
  | 1, 2, 11, 2 => [1025,1281,11306,11562]
  | 1, 2, 11, 3 => [1025,1281,11322,11578]
  | 1, 2, 11, 4 => [1025,1281,11338,11594]
  | 1, 2, 11, 5 => [1025,1281,11354,11610]
  | 1, 2, 11, 6 => [1025,1281,11370,11626]
  | 1, 2, 11, 7 => [1025,1281,11386,11642]
  | 1, 2, 11, 8 => [1025,1281,11402,11658]
  | 1, 2, 11, 9 => [1025,1281,11418,11674]
  | 1, 2, 11, 10 => [1025,1281]
  | 1, 2, 11, 11 => [1025,11274,11537,11553,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 12 => [1025,11290,11521,11553,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 13 => [1025,11306,11521,11537,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 14 => [1025,11322,11521,11537,11553,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 15 => [1025,11338,11521,11537,11553,11569,11601,11617,11633,11649,11665]
  | 1, 2, 11, 16 => [1025,11354,11521,11537,11553,11569,11585,11617,11633,11649,11665]
  | 1, 2, 11, 17 => [1025,11370,11521,11537,11553,11569,11585,11601,11633,11649,11665]
  | 1, 2, 11, 18 => [1025,11386,11521,11537,11553,11569,11585,11601,11617,11649,11665]
  | 1, 2, 11, 19 => [1025,11402,11521,11537,11553,11569,11585,11601,11617,11633,11665]
  | 1, 2, 11, 20 => [1025,11418,11521,11537,11553,11569,11585,11601,11617,11633,11649]
  | 1, 2, 11, 21 => [1025,11521,11537,11553,11569,11585,11601,11617,11633,11649,11665]
  | 2, 2, 2, 0 => [1025,1281,1537,1793,2049,2305,2561,2817]
  | 2, 2, 2, 1 => [1025,1281,1537,1793]
  | 2, 2, 2, 2 => [1025,1537,2049,2561]
  | 2, 2, 2, 3 => [1025,1537,2305,2817]
  | 2, 2, 2, 4 => [1025,1281,2049,2305]
  | 2, 2, 2, 5 => [1025,1281,2561,2817]
  | 2, 2, 2, 6 => [1025,1793,2049,2817]
  | 2, 2, 2, 7 => [1025,1793,2305,2561]
  | _, _, _, _ => []

def negative30 : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 1, 1, 4, 0 => []
  | 1, 1, 4, 1 => [2049]
  | 1, 1, 4, 2 => [4098]
  | 1, 1, 4, 3 => [2049,4114]
  | 1, 1, 12, 0 => [3089]
  | 1, 1, 12, 1 => [2049,3073]
  | 1, 1, 12, 2 => [3073,3089,4098,6145]
  | 1, 1, 12, 3 => [2049,3089,4114,6146,6161]
  | 1, 1, 12, 4 => [3073,6145,6162,12290]
  | 1, 1, 12, 5 => [2049,3073,3089,6161,12306]
  | 1, 1, 12, 6 => [3089,4098,12292,12322]
  | 1, 1, 12, 7 => [2049,3073,4114,12308,12338]
  | 1, 1, 12, 8 => [3073,3089,6145,12290,12324]
  | 1, 1, 12, 9 => [2049,3089,6146,6161,12306,12340]
  | 1, 1, 12, 10 => [3073,4098,6145,6162,12322]
  | 1, 1, 12, 11 => [2049,3073,3089,4114,6161,12338]
  | 1, 1, 16, 0 => []
  | 1, 1, 16, 1 => [2049]
  | 1, 1, 16, 2 => [4098]
  | 1, 1, 16, 3 => [2049,4114]
  | 1, 1, 16, 4 => [8196]
  | 1, 1, 16, 5 => [2049,8212]
  | 1, 1, 16, 6 => [4098,8228]
  | 1, 1, 16, 7 => [2049,4114,8244]
  | 1, 1, 16, 8 => [16392]
  | 1, 1, 16, 9 => [2049,16408]
  | 1, 1, 16, 10 => [4098,16424]
  | 1, 1, 16, 11 => [2049,4114,16440]
  | 1, 1, 16, 12 => [8196,16456]
  | 1, 1, 16, 13 => [2049,8212,16472]
  | 1, 1, 16, 14 => [4098,8228,16488]
  | 1, 1, 16, 15 => [2049,4114,8244,16504]
  | 1, 1, 28, 0 => [7185,7201,7217,7233,7249,14369,14401,28738,28802]
  | 1, 1, 28, 1 => [2049,7169,7201,7217,7233,7249,14385,14417,28754,28818]
  | 1, 1, 28, 2 => [4098,7169,7185,7217,7233,7249,14337,14401,28770,28834]
  | 1, 1, 28, 3 => [2049,4114,7169,7185,7201,7233,7249,14353,14417,28786,28850]
  | 1, 1, 28, 4 => [7169,7185,7201,7217,7249,14337,14369,28674,28802]
  | 1, 1, 28, 5 => [2049,7169,7185,7201,7217,7233,14353,14385,28690,28818]
  | 1, 1, 28, 6 => [4098,7169,7185,7201,7217,7233,7249,14337,14369,14401,28706,28834]
  | 1, 1, 28, 7 => [2049,4114,7185,7201,7217,7233,7249,14342,14353,14385,14417,28722,28850]
  | 1, 1, 28, 8 => [7169,7201,7217,7233,7249,14337,14358,14369,14401,28674,28738]
  | 1, 1, 28, 9 => [2049,7169,7185,7217,7233,7249,14353,14374,14385,14417,28690,28754]
  | 1, 1, 28, 10 => [4098,7169,7185,7201,7233,7249,14337,14369,14390,14401,28706,28770]
  | 1, 1, 28, 11 => [2049,4114,7169,7185,7201,7217,7249,14353,14385,14406,14417,28722,28786]
  | 1, 1, 28, 12 => [7169,7185,7201,7217,7233,14337,14369,14401,14422,28674,28738,28802]
  | 1, 1, 28, 13 => [2049,7169,7185,7201,7217,7233,7249,14353,14385,14417,28690,28754,28818]
  | 1, 1, 28, 14 => [4098,7185,7201,7217,7233,7249,14369,14401,28684,28706,28770,28834]
  | 1, 1, 28, 15 => [2049,4114,7169,7201,7217,7233,7249,14385,14417,28700,28722,28786,28850]
  | 1, 1, 28, 16 => [7169,7185,7217,7233,7249,14337,14401,28674,28716,28738,28802]
  | 1, 1, 28, 17 => [2049,7169,7185,7201,7233,7249,14353,14417,28690,28732,28754,28818]
  | 1, 1, 28, 18 => [4098,7169,7185,7201,7217,7249,14337,14369,28706,28748,28770,28834]
  | 1, 1, 28, 19 => [2049,4114,7169,7185,7201,7217,7233,14353,14385,28722,28764,28786,28850]
  | 1, 1, 28, 20 => [7169,7185,7201,7217,7233,7249,14337,14369,14401,28674,28738,28780,28802]
  | 1, 1, 28, 21 => [2049,7185,7201,7217,7233,7249,14342,14353,14385,14417,28690,28754,28796,28818]
  | 1, 1, 28, 22 => [4098,7169,7201,7217,7233,7249,14337,14358,14369,14401,28706,28770,28812,28834]
  | 1, 1, 28, 23 => [2049,4114,7169,7185,7217,7233,7249,14353,14374,14385,14417,28722,28786,28828,28850]
  | 1, 1, 28, 24 => [7169,7185,7201,7233,7249,14337,14369,14390,14401,28674,28738,28802,28844]
  | 1, 1, 28, 25 => [2049,7169,7185,7201,7217,7249,14353,14385,14406,14417,28690,28754,28818,28860]
  | 1, 1, 28, 26 => [4098,7169,7185,7201,7217,7233,14337,14369,14401,14422,28706,28770,28834]
  | 1, 1, 28, 27 => [2049,4114,7169,7185,7201,7217,7233,7249,14353,14385,14417,28722,28786,28850]
  | 1, 2, 1, 0 => []
  | 1, 2, 1, 1 => [1281]
  | 1, 2, 2, 0 => []
  | 1, 2, 2, 1 => [2049,2305]
  | 1, 2, 2, 2 => [1281,2305]
  | 1, 2, 2, 3 => [1281,2049]
  | 1, 2, 3, 0 => [3089,3345]
  | 1, 2, 3, 1 => [3073,3329]
  | 1, 2, 3, 2 => [3073,3089,3329,3345]
  | 1, 2, 3, 3 => [1281,3089,3330]
  | 1, 2, 3, 4 => [1281,3073,3346]
  | 1, 2, 3, 5 => [1281,3073,3089]
  | 1, 2, 4, 0 => []
  | 1, 2, 4, 1 => [2049,2305]
  | 1, 2, 4, 2 => [4098,4354]
  | 1, 2, 4, 3 => [2049,2305,4114,4370]
  | 1, 2, 4, 4 => [1281,2305,4354]
  | 1, 2, 4, 5 => [1281,2049,4370]
  | 1, 2, 4, 6 => [1281,2305,4098]
  | 1, 2, 4, 7 => [1281,2049,4114]
  | 1, 2, 5, 0 => [5137,5153,5169,5393,5409,5425]
  | 1, 2, 5, 1 => [5121,5153,5169,5377,5409,5425]
  | 1, 2, 5, 2 => [5121,5137,5169,5377,5393,5425]
  | 1, 2, 5, 3 => [5121,5137,5153,5377,5393,5409]
  | 1, 2, 5, 4 => [5121,5137,5153,5169,5377,5393,5409,5425]
  | 1, 2, 5, 5 => [1281,5137,5153,5169,5380]
  | 1, 2, 5, 6 => [1281,5121,5153,5169,5396]
  | 1, 2, 5, 7 => [1281,5121,5137,5169,5412]
  | 1, 2, 5, 8 => [1281,5121,5137,5153,5428]
  | 1, 2, 5, 9 => [1281,5121,5137,5153,5169]
  | 1, 2, 6, 0 => [3089,3345]
  | 1, 2, 6, 1 => [2049,2305,3073,3329]
  | 1, 2, 6, 2 => [3073,3089,3329,3345,6145,6401]
  | 1, 2, 6, 3 => [2049,2305,3089,3345,6146,6161,6402,6417]
  | 1, 2, 6, 4 => [3073,3329,6145,6162,6401,6418]
  | 1, 2, 6, 5 => [2049,2305,3073,3089,3329,3345,6161,6417]
  | 1, 2, 6, 6 => [1281,2305,3089,3330,6402,6417]
  | 1, 2, 6, 7 => [1281,2049,3073,3346,6401,6418]
  | 1, 2, 6, 8 => [1281,2305,3073,3089,6145,6417]
  | 1, 2, 6, 9 => [1281,2049,3089,3330,6146,6161]
  | 1, 2, 6, 10 => [1281,2305,3073,3346,6145,6162]
  | 1, 2, 6, 11 => [1281,2049,3073,3089,6161,6401]
  | 1, 2, 9, 0 => [3089,3345,9267,9523]
  | 1, 2, 9, 1 => [3073,3329,9283,9539]
  | 1, 2, 9, 2 => [3073,3089,3329,3345,9299,9555]
  | 1, 2, 9, 3 => [3089,3345,9219,9475]
  | 1, 2, 9, 4 => [3073,3329,9235,9491]
  | 1, 2, 9, 5 => [3073,3089,3329,3345,9251,9507]
  | 1, 2, 9, 6 => [3089,3345,9219,9267,9475,9523]
  | 1, 2, 9, 7 => [3073,3329,9235,9283,9491,9539]
  | 1, 2, 9, 8 => [3073,3089,3329,3345,9251,9299,9507,9555]
  | 1, 2, 9, 9 => [1281,3089,3330,9267,9478]
  | 1, 2, 9, 10 => [1281,3073,3346,9283,9494]
  | 1, 2, 9, 11 => [1281,3073,3089,9299,9510]
  | 1, 2, 9, 12 => [1281,3089,3330,9219,9526]
  | 1, 2, 9, 13 => [1281,3073,3346,9235,9542]
  | 1, 2, 9, 14 => [1281,3073,3089,9251,9558]
  | 1, 2, 9, 15 => [1281,3089,3330,9219,9267]
  | 1, 2, 9, 16 => [1281,3073,3346,9235,9283]
  | 1, 2, 9, 17 => [1281,3073,3089,9251,9299]
  | 1, 2, 11, 0 => [11281,11297,11313,11329,11345,11361,11377,11393,11409,11537,11553,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 1 => [11265,11297,11313,11329,11345,11361,11377,11393,11409,11521,11553,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 2 => [11265,11281,11313,11329,11345,11361,11377,11393,11409,11521,11537,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 3 => [11265,11281,11297,11329,11345,11361,11377,11393,11409,11521,11537,11553,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 4 => [11265,11281,11297,11313,11345,11361,11377,11393,11409,11521,11537,11553,11569,11601,11617,11633,11649,11665]
  | 1, 2, 11, 5 => [11265,11281,11297,11313,11329,11361,11377,11393,11409,11521,11537,11553,11569,11585,11617,11633,11649,11665]
  | 1, 2, 11, 6 => [11265,11281,11297,11313,11329,11345,11377,11393,11409,11521,11537,11553,11569,11585,11601,11633,11649,11665]
  | 1, 2, 11, 7 => [11265,11281,11297,11313,11329,11345,11361,11393,11409,11521,11537,11553,11569,11585,11601,11617,11649,11665]
  | 1, 2, 11, 8 => [11265,11281,11297,11313,11329,11345,11361,11377,11409,11521,11537,11553,11569,11585,11601,11617,11633,11665]
  | 1, 2, 11, 9 => [11265,11281,11297,11313,11329,11345,11361,11377,11393,11521,11537,11553,11569,11585,11601,11617,11633,11649]
  | 1, 2, 11, 10 => [11265,11281,11297,11313,11329,11345,11361,11377,11393,11409,11521,11537,11553,11569,11585,11601,11617,11633,11649,11665]
  | 1, 2, 11, 11 => [1281,11281,11297,11313,11329,11345,11361,11377,11393,11409,11530]
  | 1, 2, 11, 12 => [1281,11265,11297,11313,11329,11345,11361,11377,11393,11409,11546]
  | 1, 2, 11, 13 => [1281,11265,11281,11313,11329,11345,11361,11377,11393,11409,11562]
  | 1, 2, 11, 14 => [1281,11265,11281,11297,11329,11345,11361,11377,11393,11409,11578]
  | 1, 2, 11, 15 => [1281,11265,11281,11297,11313,11345,11361,11377,11393,11409,11594]
  | 1, 2, 11, 16 => [1281,11265,11281,11297,11313,11329,11361,11377,11393,11409,11610]
  | 1, 2, 11, 17 => [1281,11265,11281,11297,11313,11329,11345,11377,11393,11409,11626]
  | 1, 2, 11, 18 => [1281,11265,11281,11297,11313,11329,11345,11361,11393,11409,11642]
  | 1, 2, 11, 19 => [1281,11265,11281,11297,11313,11329,11345,11361,11377,11409,11658]
  | 1, 2, 11, 20 => [1281,11265,11281,11297,11313,11329,11345,11361,11377,11393,11674]
  | 1, 2, 11, 21 => [1281,11265,11281,11297,11313,11329,11345,11361,11377,11393,11409]
  | 2, 2, 2, 0 => []
  | 2, 2, 2, 1 => [2049,2305,2561,2817]
  | 2, 2, 2, 2 => [1281,1793,2305,2817]
  | 2, 2, 2, 3 => [1281,1793,2049,2561]
  | 2, 2, 2, 4 => [1537,1793,2561,2817]
  | 2, 2, 2, 5 => [1537,1793,2049,2305]
  | 2, 2, 2, 6 => [1281,1537,2305,2561]
  | 2, 2, 2, 7 => [1281,1537,2049,2817]
  | _, _, _, _ => []

end SmallModAP.TraceTables30

namespace SmallModAP.TraceIdentities30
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
private theorem tables30 {s1 s2 s3 : ℕ} (hs : ShapeAllowed s1 s2 s3) :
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

private theorem nmod_lt_eq30 {a n : ℕ} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h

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

private theorem tagOf_inj {p1 p2 q1 q2 : Bool} {d1 d2 : ℕ}
    (h : tagOf p1 p2 d1 = tagOf q1 q2 d2) : p1 = q1 ∧ p2 = q2 ∧ d1 = d2 := by
  unfold tagOf at h
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp at h ⊢ <;> omega

private theorem indicator30 {s1 s2 s3 t : ℕ}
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

private theorem expand30 {s1 s2 s3 : ℕ} (ts : List ℕ) (ok : Inside30 s1 s2 s3 ts) (x : ℕ → ℕ → ℕ) :
    (IntegerMachine.dot x ts : ℤ) = ∑ d ∈ s3.divisors, ∑ j ∈ range d.totient,
      paritySum s1 (fun p1 => paritySum s2 (fun p2 =>
        ((coeff30 ts (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ))) := by
  induction ts with
  | nil => simp [IntegerMachine.dot, coeff30, paritySum]
  | cons t ts ih =>
    have ht := ok t List.mem_cons_self
    rw [IntegerMachine.dot, scaled_eq30, Nat.cast_add, ih (fun s hs => ok s (List.mem_cons_of_mem t hs))]
    have hstep : ∀ d j p1 p2,
        ((coeff30 (t :: ts) (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ) =
        (((if tagOf p1 p2 d = divisor t ∧ j = index t then weight t else 0) * x (tagOf p1 p2 d) j : ℕ) : ℤ) +
        ((coeff30 ts (tagOf p1 p2 d) j * x (tagOf p1 p2 d) j : ℕ) : ℤ) := by
      intro d j p1 p2; simp only [coeff30, add_mul, Nat.cast_add]
    simp_rw [hstep, paritySum_add, sum_add_distrib]
    rw [indicator30 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]

theorem combined30_eq {s1 s2 s3 c : ℕ} (hs : ShapeAllowed s1 s2 s3) (hc : c < s1 * s2 * s3) (x : ℕ → ℕ → ℕ) :
    (IntegerMachine.dot x (positive30 s1 s2 s3 c) : ℤ) - (IntegerMachine.dot x (negative30 s1 s2 s3 c) : ℤ) = combined30 s1 s2 s3 c x := by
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

abbrev Valid30 {q k : ℕ} (hq : SmallModAP.Good q) (x : ℕ → ℕ → ℕ) :=
  ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
    (d : ℕ) (hd : d ∣ s3 q), ∀ j < d.totient,
    (x (tagOf p1 p2 d) j : ℤ) ≡ evaluation30 (table30 hq p1 p2 hp1 hp2 hd) k j [ZMOD (period30 q k : ℤ)]

theorem asValid30 {q k : ℕ} (hq : SmallModAP.Good q)
    (layers : ∀ (p1 p2 : Bool) (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2)
      (d : ℕ) (hd : d ∣ s3 q), Layer30 (table30 hq p1 p2 hp1 hp2 hd) k) :
    Valid30 (k := k) hq (combinedData30 hq layers) := by
  intro p1 p2 hp1 hp2 d hd j hj
  have hd_eq : tagOf p1 p2 d / 4 = d := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp <;> omega
  have hp1_eq : decide (Nat.mod (tagOf p1 p2 d / 2) 2 = 1) = p1 := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_def] <;> omega
  have hp2_eq : decide (Nat.mod (tagOf p1 p2 d) 2 = 1) = p2 := by
    unfold tagOf; cases p1 <;> cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_def] <;> omega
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

theorem output30_eq {q k c : ℕ} (hq : SmallModAP.Good q) (hc : c < Group30.size q) (x : ℕ → ℕ → ℕ)
    (ok : Valid30 (k := k) hq x) :
    ScalarLayers.Exact (SmallModAP.width q) (SmallModAP.span q k) (CP30 q k c)
      (run30 (s1 q) (s2 q) (s3 q) (bits30 q k) c x) := by
  have hsh := good_shape hq
  have hsz := size_pos hq
  have hrun : run30 (s1 q) (s2 q) (s3 q) (bits30 q k) c x =
      FullCyclicReconstruction.read (Group30.size q) (1 <<< bits30 q k) (combined30 (s1 q) (s2 q) (s3 q) c x) := by
    unfold run30
    rw [IntegerMachine.force_eq, IntegerMachine.force_eq]
    change Nat.div (PrimePowerAP.FactorMixer.difference (Group30.size q) (bits30 q k) _ _) (Group30.size q) = _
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
    split_ifs with h1 h2 h2'
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact ((htr false false (Or.inl rfl) (Or.inl rfl)).add (htr false true (Or.inl rfl) (Or.inr h2))).add
        ((htr true false (Or.inr h1) (Or.inl rfl)).add (htr true true (Or.inr h1) (Or.inr h2)))
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact (htr false false (Or.inl rfl) (Or.inl rfl)).add (htr true false (Or.inr h1) (Or.inl rfl))
    · simp_rw [sum_add_distrib, add_mul, sum_add_distrib]
      exact (htr false false (Or.inl rfl) (Or.inl rfl)).add (htr false true (Or.inl rfl) (Or.inr h2'))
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

noncomputable def rows30 {q k : ℕ} (hq : SmallModAP.Good q) (x : ℕ → ℕ → ℕ) (ok : Valid30 (k := k) hq x) :
    Rows30 q k where
  data c := run30 (s1 q) (s2 q) (s3 q) (bits30 q k) (Nat.mod c (Group30.size q)) x
  correct c hc := by
    rw [nmod_lt_eq30 hc]
    exact output30_eq hq hc x ok

end SmallModAP.TraceIdentities30

