import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.CycloAlg
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll

namespace SmallModAP.Cyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.ComponentCyclo PrimePowerAP.RamanujanWeights
open SmallModAP.Group30 SmallModAP.PackedPower30

abbrev Supported30 (d : ℕ) := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 18 ∨ d = 20 ∨ d = 28 ∨ d = 36 ∨ d = 40
abbrev CycAllowed (m : ℕ) := m = 5 ∨ m = 9 ∨ m = 11 ∨ m = 12 ∨ m = 15 ∨ m = 16 ∨ m = 28 ∨ m = 36 ∨ m = 40
abbrev ShapeAllowed (s1 s2 s3 : ℕ) := (s1 = 1 ∧ s2 = 1 ∧ s3 = 12) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 16) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 28) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 36) ∨ (s1 = 1 ∧ s2 = 1 ∧ s3 = 40) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 5) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 9) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 11) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 15)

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
  | 10 => 0xa0140482108210440a01
  | 11 => 0x9000021000081000201000801002001008001020001080001200001
  | 12 => 0x880440220110408804102201
  | 14 => 0xa0014004802100820104040820108021004400a001
  | 15 => 0xa815000108810001088100280101004028010220400102204001142a0001
  | 16 => 0x8000400020001000080004000200010000800040002000100008000400020001
  | 18 => 0x820010400208004100082001040400820010100208004040082001
  | 20 => 0x88000440002200011000408008040010200201008008040040200201001040008800041000220001
  | 28 => 0x880000044000002200000110000040800008040000102000020100008008000400400020020001001000400080080004001000200200010080000804000040200002010000104000008800000410000022000001
  | 36 => 0x800800000400400000200200000100100000080080000040040000020020000010010000008008000004004000002002000001001000400000800800000400100000200200000100040000080080000040010000020020000010004000008008000004001000002002000001
  | 40 => 0x80800000004040000000202000000010100000000808000000040400000002020000000101000000400080000080004000001000200000200010000004000800000800040000010002000002000100008000008000400000400020000020001000001000080000080004000004000200000200010000010040000000808000000040100000002020000000100400000008080000000401000000020200000001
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
  have hmem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd, by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have hall : ∀ e ∈ m.divisors, Supported30 e := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Supported30 <;> decide +kernel
  exact hall d hmem

theorem good_cyc {q : ℕ} (hq : SmallModAP.Good q) : CycAllowed (s3 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold CycAllowed <;> decide

theorem good_shape {q : ℕ} (hq : SmallModAP.Good q) : ShapeAllowed (s1 q) (s2 q) (s3 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ShapeAllowed <;> decide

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

theorem baseCoord_eq_coord (d r e : ℕ) : baseCoord d r e = CycloAlg.coord d r e := by
  unfold baseCoord CycloAlg.coord coordinateWord30 CycloAlg.coordinateWord
    PrimePowerAP.ComponentCyclo.digit SmallModAP.CycloAlg.digit
  rfl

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
  have hd' : CycloAlg.Supported d := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, ?_, ?_⟩
  · intro r a b
    simp only [baseCoord_eq_coord]
    rw [show CycloAlg.coord d r.val (a.val + b.val) =
        CycloAlg.coord d r.val (Nat.mod (a.val + b.val) d) from by
      unfold CycloAlg.coord
      exact (congrArg (fun x => CycloAlg.digit (CycloAlg.coordinateWord d) (r.val * d + x))
        (Nat.mod_mod (a.val + b.val) d)).symm]
    exact CycloAlg.coordinate_mul (d := d) hd' (dvd_refl d) r.isLt a.val b.val
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cycDiag {m : ℕ} (hm : CycAllowed m) :
    ∀ c b : Fin m, (∑ d ∈ m.divisors, RamanujanWeights.entry m d c.val b.val) = if c.val = b.val then (m : ℤ) else 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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
  have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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
    have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

set_option maxHeartbeats 0 in
theorem diagonal30 {s1 s2 s3 c b : ℕ} (hs : ShapeAllowed s1 s2 s3)
    (hc : c < s1 * s2 * s3) (hb : b < s1 * s2 * s3) :
    (∑ d ∈ s3.divisors, paritySum s1 (fun p1 => paritySum s2 (fun p2 => entry30 s2 s3 p1 p2 d c b))) =
      if c = b then ((s1 * s2 * s3 : ℕ) : ℤ) else 0 := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    interval_cases c <;> interval_cases b <;> decide +kernel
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

private def positive15 : ℕ → ℕ
  | 0 => 0x693461a600000000000000000bea813984000000000000000049f430e6e20000000000000000910d6709d80000000000000000626105a34a0000000000000000152d309ee4000000000000000000fbb139ee0001438550599
  | 1 => 0x156566496e00000000000000029244596dac00000000000000115019b52c6200000000000000263d450ef928000000000000001f51675ca5120000000000000009873f80e7ec00000000000000011b14a64e5e0000000000000
  | 2 => 0x49b57b5170000000000000001e7485b48950000000000000018feaf3382ef000000000000005cfe89cba885000000000000007a5a12f35acd000000000000003b87e49310870000000000000009ec844fcaad00000000000000005b4c2470df
  | 3 => 0x5d65c6d674000000000000000b182f7b1fc800000000000000497826d9e3dc000000000000009e2a0300d1b0000000000000007bd032fd822c0000000000000021ffc89b718800000000000000027f6fb648840000000000000
  | 4 => 0x4c2d7c49b0000000000000001f1f2dbcbed0000000000000019251e60a123000000000000005b68c9b69d8d0000000000000073ced5b00bb900000000000000346c1869a28f00000000000000074313df1c09000000000000000025461bce77
  | 5 => 0x2311830c9c000000000000000419ad729498000000000000001a8dc240d95400000000000000374498ab34900000000000000028e269bdab44000000000000000a0c2782c7d80000000000000000927b47c5cc0000000000000
  | 6 => 0xc7d8e1ab0000000000000000505ec68eef0000000000000003f90d0b792f000000000000000e029f7890b30000000000000010f1d587d7d1000000000000000718a0a3d97d0000000000000000da1998db950000000000000000035d1858a1
  | 7 => 0x251a1f6c20000000000000000441e0e84340000000000000001adfb21d0de00000000000000035ebf120b5800000000000000025babbdbe5e000000000000000087aa0a2034000000000000000006ad99b2420000000000000
  | _ => 0
private def negative15 : ℕ → ℕ
  | 0 => 0x724a267000000000000000002d12e7275000000000000000022c108d4270000000000000000766f606e2d00000000000000008890051e8d000000000000000035652dc377000000000000000005cd5fac6500000000000000000000000000
  | 1 => 0x16b1ae999000000000000000096c0c4d6dd0000000000000007c8bf838afd000000000000001d3e7836b4d100000000000000271654dfd82b00000000000000139c053a66370000000000000003951c6ca87f000000000000000041e9e6d0db
  | 2 => 0x45568e3dbc0000000000000008494d139828000000000000003759ad09cb240000000000000078c61154b6b00000000000000060d45b235584000000000000001c107190052800000000000000027fb5f91d9c0000000000000
  | 3 => 0x63857d46300000000000000028e8c908459000000000000002155c229cfdb000000000000007ab56415fa19000000000000009ea294c5e611000000000000004a929aa85553000000000000000b4993b1d6b10000000000000000487c23b33b
  | 4 => 0x4749869c040000000000000008684f2aa75800000000000000371c06e5189c0000000000000074cb15eac0500000000000000058fe19dc76bc00000000000000171ac093165800000000000000017855eebea40000000000000
  | 5 => 0x259a97e890000000000000000f3fb44547d000000000000000c3227de98c5000000000000002bb1032f783900000000000000361afdc4eeeb00000000000000178a27c1eea70000000000000003043961508700000000000000000d4785d5e3
  | 6 => 0xb9a725b860000000000000001580070de040000000000000008969e7ca55200000000000000118977149a18000000000000000c97c89432ca0000000000000002f1d8edc7a40000000000000000276e09ec9e0000000000000
  | 7 => 0x2816c18600000000000000000ffe39a1bc0000000000000000c83e14ade20000000000000002b7de4374d0000000000000000337f9282eea00000000000000014e33b5e98c00000000000000002631a7a66e0000000000000000008c17a328
  | _ => 0
private def up15 (r t : ℕ) := readWeight 52 (positive15 r) t
private def down15 (r t : ℕ) := readWeight 52 (negative15 r) t
set_option maxHeartbeats 0 in
private theorem basis15r0 : ∀ e : Fin 15,
    (weighted 15 (up15 0) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 0) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r1 : ∀ e : Fin 15,
    (weighted 15 (up15 1) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 1) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r2 : ∀ e : Fin 15,
    (weighted 15 (up15 2) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 2) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r3 : ∀ e : Fin 15,
    (weighted 15 (up15 3) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 3) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r4 : ∀ e : Fin 15,
    (weighted 15 (up15 4) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 4) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r5 : ∀ e : Fin 15,
    (weighted 15 (up15 5) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 5) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r6 : ∀ e : Fin 15,
    (weighted 15 (up15 6) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 6) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis15r7 : ∀ e : Fin 15,
    (weighted 15 (up15 7) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down15 7) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 15 7 e.val := by decide +kernel
def plan15 : IntegerMixer.Mixer (Nat.totient 15) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord 15
  up := up15
  down := down15
  basis r hr e he := by
    change r < 8 at hr
    change e < 15 at he
    interval_cases r
    · exact basis15r0 ⟨e, he⟩
    · exact basis15r1 ⟨e, he⟩
    · exact basis15r2 ⟨e, he⟩
    · exact basis15r3 ⟨e, he⟩
    · exact basis15r4 ⟨e, he⟩
    · exact basis15r5 ⟨e, he⟩
    · exact basis15r6 ⟨e, he⟩
    · exact basis15r7 ⟨e, he⟩

private def positive18 : ℕ → ℕ
  | 0 => 0xa56fe000000000090742800000000016862940000000000d046e80000000000157d5e0034f6ea
  | 1 => 0x3bff920000000003a09968000000000ab57cfc00000000088c0188000000000227228200000000
  | 2 => 0xfa6aa000000000368aeb80000000014e6053c000000001e682338000000000bd14baa0000000000c29580
  | 3 => 0xba9e06000000000afdb998000000001ef4529400000000161b7bf800000000035873d600000000
  | 4 => 0xae5f600000000024f54b4000000000d8a3ca40000000012116f400000000005a39cf6000000000033dc7c
  | 5 => 0x2c620800000000027e1e7000000000067d982000000000040076d0000000000073f39800000000
  | _ => 0
private def negative18 : ℕ → ℕ
  | 0 => 0xf6fc00000000003215d6000000000112ce00000000000149fa24000000000056b4f40000000000000000
  | 1 => 0x564970000000001302f9f00000000076b8efe000000000b2f21860000000004d30e0b0000000000a1e73b
  | 2 => 0xad39dc000000000a52d3c0000000001dbba038000000001672cb6000000000042be5cc00000000
  | 3 => 0x10edb30000000003a75d4300000000160bf6f6000000001f03a5ce000000000adac8f700000000007de94f
  | 4 => 0x772a900000000006dc85100000000012991170000000000c4df5b0000000000192a94000000000
  | 5 => 0x418a70000000000d9cda30000000004d5702e00000000061e5b9e0000000001bd126b00000000000dbe7f
  | _ => 0
private def up18 (r t : ℕ) := readWeight 32 (positive18 r) t
private def down18 (r t : ℕ) := readWeight 32 (negative18 r) t
set_option maxHeartbeats 0 in
private theorem basis18r0 : ∀ e : Fin 11,
    (weighted 11 (up18 0) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 0) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis18r1 : ∀ e : Fin 11,
    (weighted 11 (up18 1) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 1) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis18r2 : ∀ e : Fin 11,
    (weighted 11 (up18 2) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 2) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis18r3 : ∀ e : Fin 11,
    (weighted 11 (up18 3) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 3) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis18r4 : ∀ e : Fin 11,
    (weighted 11 (up18 4) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 4) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis18r5 : ∀ e : Fin 11,
    (weighted 11 (up18 5) (fun t => t ^ e.val) : ℤ) - (weighted 11 (down18 5) (fun t => t ^ e.val) : ℤ) =
      (3628800 : ℤ) * baseCoord 18 5 e.val := by decide +kernel
def plan18 : IntegerMixer.Mixer (Nat.totient 18) where
  samples := 11
  den := 3628800
  positive := by decide
  H := baseCoord 18
  up := up18
  down := down18
  basis r hr e he := by
    change r < 6 at hr
    change e < 11 at he
    interval_cases r
    · exact basis18r0 ⟨e, he⟩
    · exact basis18r1 ⟨e, he⟩
    · exact basis18r2 ⟨e, he⟩
    · exact basis18r3 ⟨e, he⟩
    · exact basis18r4 ⟨e, he⟩
    · exact basis18r5 ⟨e, he⟩

private def positive20 : ℕ → ℕ
  | 0 => 0x77bd7c9400000000000000000d89600170000000000000000053d095a7140000000000000000a3ea357bc000000000000000006ec52f233c000000000000000017bcf9c35000000000000000000118a6209c00014361baeee
  | 1 => 0x15cd53c5f800000000000000029e0af9e28800000000000000119937acd9d00000000000000026ccc1e7ce10000000000000001fb2c855d41800000000000000099c397229e800000000000000011c0e29b1a00000000000000
  | 2 => 0x4a4628f260000000000000001ead6b768de00000000000000192a6712b60e000000000000005d92e0a82ff6000000000000007b043152e112000000000000003bc9f5ee225a0000000000000009f3a3214aba00000000000000005b64534bd2
  | 3 => 0x5d0c6279e0000000000000000b0e07b9f880000000000000004938e549e560000000000000009dad62fb9080000000000000007b7b3630e1200000000000000021ed5e73e50000000000000000027e9327d1a00000000000000
  | 4 => 0x4b2bec7ce0000000000000001eb9bf0d3cc0000000000000018d70c367732000000000000005a5f52df537800000000000000729d95fa53120000000000000033f528205f2c0000000000000007363524b92e0000000000000000251a30c650
  | 5 => 0x228b3c6b1800000000000000040a8532c158000000000000001a3015409c6000000000000000368dd19d10b0000000000000002867405ef3d80000000000000009f1dabebf7800000000000000009145acb3300000000000000
  | 6 => 0xcee5a03b00000000000000005326cf0f2d00000000000000041b6133323b000000000000000e77abd5ad45000000000000001178e1eec60900000000000000074d781c737f0000000000000000dfd8c7ea0100000000000000000370d2558f
  | 7 => 0x2c817c2d800000000000000005183783588000000000000000200f5029db000000000000000040117dc2b900000000000000002c97059cd3800000000000000009f33aafb68000000000000000007c410f5c00000000000000
  | _ => 0
private def negative20 : ℕ → ℕ
  | 0 => 0x822fde2000000000000000003341506260000000000000000276fd238920000000000000000860acf17a600000000000000009a0e8783d600000000000000003bfe636e220000000000000000067cd3e8b600000000000000000000000000
  | 1 => 0x172290c580000000000000000998953af100000000000000007eb19ce85b8000000000000001db39831833000000000000000279d763616480000000000000013d0e4289bb000000000000000039adc558ba8000000000000000041fda2fe10
  | 2 => 0x45db8df51c000000000000000858517221180000000000000037b683cddfe400000000000000797b47cf83d000000000000000614e84728aa4000000000000001c2a8b141f98000000000000000280e96653dc0000000000000
  | 3 => 0x632480d7a00000000000000028c26e860e600000000000000213816a9ad02000000000000007a4fdf8e470e000000000000009e2cf1f6968e000000000000004a6454f15572000000000000000b44833d54760000000000000000486aa0dd1a
  | 4 => 0x465c99682800000000000000084d842baaf800000000000000367612295e4000000000000000738662972bb00000000000000058228f941a680000000000000016ebad1dbb5800000000000000017628fe25300000000000000
  | 5 => 0x2508824770000000000000000f0644878e3000000000000000c06094018c3000000000000002b1b5ce8df1f00000000000000356f70b1fee50000000000000017479025c3e90000000000000002fd0d18e2a100000000000000000d2f2d0555
  | 6 => 0xc024bc8da000000000000000163c4e75a7c0000000000000008dfafc98d1e000000000000001218dcc5d428000000000000000cf91b201636000000000000000306d010b51c000000000000000028676fb8120000000000000
  | 7 => 0x3023318600000000000000001329a9c78e0000000000000000ef46ec88fe00000000000000033c98ef7ee60000000000000003d0983b2512000000000000000189ab95062a00000000000000002ca0fe3fea000000000000000000a20d13e2
  | _ => 0
private def up20 (r t : ℕ) := readWeight 52 (positive20 r) t
private def down20 (r t : ℕ) := readWeight 52 (negative20 r) t
set_option maxHeartbeats 0 in
private theorem basis20r0 : ∀ e : Fin 15,
    (weighted 15 (up20 0) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 0) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r1 : ∀ e : Fin 15,
    (weighted 15 (up20 1) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 1) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r2 : ∀ e : Fin 15,
    (weighted 15 (up20 2) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 2) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r3 : ∀ e : Fin 15,
    (weighted 15 (up20 3) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 3) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r4 : ∀ e : Fin 15,
    (weighted 15 (up20 4) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 4) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r5 : ∀ e : Fin 15,
    (weighted 15 (up20 5) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 5) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r6 : ∀ e : Fin 15,
    (weighted 15 (up20 6) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 6) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis20r7 : ∀ e : Fin 15,
    (weighted 15 (up20 7) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down20 7) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 20 7 e.val := by decide +kernel
def plan20 : IntegerMixer.Mixer (Nat.totient 20) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord 20
  up := up20
  down := down20
  basis r hr e he := by
    change r < 8 at hr
    change e < 15 at he
    interval_cases r
    · exact basis20r0 ⟨e, he⟩
    · exact basis20r1 ⟨e, he⟩
    · exact basis20r2 ⟨e, he⟩
    · exact basis20r3 ⟨e, he⟩
    · exact basis20r4 ⟨e, he⟩
    · exact basis20r5 ⟨e, he⟩
    · exact basis20r6 ⟨e, he⟩
    · exact basis20r7 ⟨e, he⟩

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

private def positive36 : ℕ → ℕ
  | 0 => 0x14f564bbfb3197e0000000000000000000000000000006214a47a7312231c0000000000000000000000000000070a42028c8185e5ee0000000000000000000000000000313fac1ae9a3759b9000000000000000000000000000009c155c9dcf6b54487c0000000000000000000000000000f22aab127ae4556e680000000000000000000000000000bc47181e743b2623cc000000000000000000000000000047d15f0a2d58c5ee1000000000000000000000000000000c7744488517c27bc6000000000000000000000000000000d448852b8ddb28dc000000000000000000000000000000037f02ce967bd486000003cee78d693edd1980f
  | 1 => 0x3fd5519bc326d7e9a800000000000000000000000000134aae5e49991bfec8480000000000000000000000000170b2f0bce25421dfddf00000000000000000000000000a92226c09add2c44a35a000000000000000000000000023932fe0966afb1aa28ef00000000000000000000000003b9ff432e0678384618ef00000000000000000000000003362d6f498c544211e918000000000000000000000000016a6df4577721675615a2000000000000000000000000004e594aeb5dc4fc46baa28000000000000000000000000007a2e7666725a0f90a10800000000000000000000000000053c81e17385067ee5d000000000000000000000000
  | 2 => 0xa18aa63e8cc55f186000000000000000000000000000a024899c1148f1ac164000000000000000000000000015fa0db156f3549bdd4ce0000000000000000000000000fbb3a3141e5faf4f542e00000000000000000000000004cdca7c249209ef33dc66c000000000000000000000000b4bda40e4a0cc49e240718000000000000000000000000d7e30c8dc3b06e216411ec00000000000000000000000084847ab9085a5da70189d000000000000000000000000028bef497269e2776d1b00e00000000000000000000000005d9b0fc954ade1f5c30a40000000000000000000000000057b7e33eebd0277bf54600000000000000000000000000016e405e7b757f7af630
  | 3 => 0x1749e25d2ad2abe5c20000000000000000000000000007043f649e9fa640035d800000000000000000000000008596b762826f60cd054880000000000000000000000003cfc4f42a681624e900560000000000000000000000000cbf216c7b61a909a30d66000000000000000000000000152e1bd0debe21f574a5350000000000000000000000001206f3b7649df0e322ae3f00000000000000000000000007cacd7fd31efa331025be00000000000000000000000001a03d857832319d2ec50400000000000000000000000000255ab655f2184aa4fcd980000000000000000000000000011627953921d663c8cc800000000000000000000000
  | 4 => 0xf6696358da6b0fd0d000000000000000000000000000f3733c97c2b234dbe67000000000000000000000000021456f74c252b95e4b0bf00000000000000000000000017b18b895e8a3ed5f795fd00000000000000000000000073005e3fa6fdd14345bd320000000000000000000000010c10229078e3daae6a01560000000000000000000000013c4e284e5750499991aaae000000000000000000000000beab83371b3e37001be44a00000000000000000000000038e958b1ebf6443964a3d100000000000000000000000007b784b902b67a5d235e7300000000000000000000000000637a04e26bd4bf2406830000000000000000000000000000e80ef6adad1c13a789
  | 5 => 0xe23e696ffc5bb5f5200000000000000000000000000043de228594b0677ccf100000000000000000000000000505391af54aefc56d6750000000000000000000000000246c92d9550fe5532df74000000000000000000000000078bffb0c9cbe80d728e300000000000000000000000000c64ce340e56c603c4aaee0000000000000000000000000a5ffb465c443d5f2523ce000000000000000000000000045f5c1bdaa97bb0446bc400000000000000000000000000dfbe649652eed19a472600000000000000000000000000126726e129e0dfad75e900000000000000000000000000006d1a6d527a1f629815000000000000000000000000
  | 6 => 0x488c26e50f0e4b91d0000000000000000000000000004759cc27c75980b591d000000000000000000000000009b29d4d8eb40d4b12d5300000000000000000000000006dbfb16cc36643cae97bb0000000000000000000000002101febdfea24a1e95fe820000000000000000000000004c1455945667b10a5874a200000000000000000000000058687089cbac0b4e8d98e6000000000000000000000000342218132f71513543fd160000000000000000000000000f09d4bf9a6970693904d100000000000000000000000001ebf53f4b05e815d6ec710000000000000000000000000015f7968be7bb6141b1570000000000000000000000000000270c74c69f088e7cff
  | 7 => 0x23f41a75de6bf52a10000000000000000000000000000ab9936abe023674e9e800000000000000000000000000c9b83884105364af4dc800000000000000000000000005ab2edac84bf430e3eea0000000000000000000000000129737ec113259d449f6800000000000000000000000001e1998fbebba8f7ba47a3000000000000000000000000018b5eb591dde341cf4a5b00000000000000000000000000a1faedbfa384555e4462000000000000000000000000001ef993711977afe1cb5b00000000000000000000000000025c301c95ec9da472f280000000000000000000000000000c1994e73df02176e4800000000000000000000000
  | 8 => 0x6b7aa2ca416872190000000000000000000000000000691ad84d14f926ffbb000000000000000000000000000e3026e4e13e2f0712a3000000000000000000000000009f3b8d9ca0e75d0c693900000000000000000000000002f652d6f5381e76149c6a00000000000000000000000006bcc4d0f44d6540ba04de00000000000000000000000007b15a1503cdc027b47836000000000000000000000000046d87850f2d3f3b1aae02000000000000000000000000013bae85acf6c3012d464d000000000000000000000000002632ff2df0b23f64b0d700000000000000000000000000018ed9f54cb3e01b80570000000000000000000000000000025ea85cfeafb1d355
  | 9 => 0x2066c332e53710cd000000000000000000000000000009995f49e67013dd6c0000000000000000000000000000b30fc4b3bdffff90430000000000000000000000000004fb429ffad132979d50000000000000000000000000001021ff6efa59571eb3e20000000000000000000000000019b407b45596a054d9880000000000000000000000000014a83827fbefc225de860000000000000000000000000008383d04de54bacbc0d0000000000000000000000000000181e125a58d38f8b6c100000000000000000000000000001b9ad4306f11641eec0000000000000000000000000000008043853105a3e1c7000000000000000000000000
  | 10 => 0x3d49dfc672c13c4000000000000000000000000000003b85487fed2deaaa600000000000000000000000000007f814bdc249126dcc8000000000000000000000000000588f8d8a2f795776c26000000000000000000000000001a0b8b2da5db79da1438000000000000000000000000003a5bba5c320c446824cc00000000000000000000000000415fb7e1f60b3fb200c00000000000000000000000000024b29ba640ae67375cfc0000000000000000000000000009e11ef82d0dd4980be4000000000000000000000000000123d9e52aee68beb7ce00000000000000000000000000000b1e168c98292ae2980000000000000000000000000000000f4f76c3ff51bb9e
  | 11 => 0xbe10b18aa7039680000000000000000000000000000037d925a9ed6c378e00000000000000000000000000000407c173ae295e243980000000000000000000000000001c5f676885f7cf0dc000000000000000000000000000005a99acf4e5113257e900000000000000000000000000008dd94af918647681ac00000000000000000000000000006f830aa3fc37215eab00000000000000000000000000002b1f7f2d4d2a36b7700000000000000000000000000000079d623fb9db8fa1d8800000000000000000000000000000848410032b78a996000000000000000000000000000000023e41c80cda57c3800000000000000000000000
  | _ => 0
private def negative36 : ℕ → ℕ
  | 0 => 0xec2ca548547c10000000000000000000000000000000e37a3dee3919107000000000000000000000000000001e2a5f6b194813ed3000000000000000000000000000014b7805b549a72aae50000000000000000000000000000602e5d191767d78a1a0000000000000000000000000000d40a4e31907dcb04f60000000000000000000000000000e8da1904a506977ef600000000000000000000000000007f83095e5426c41c3a00000000000000000000000000002144617f384a011ab5000000000000000000000000000003aff3f32ec11602f30000000000000000000000000000002220fccfff498da70000000000000000000000000000000000000000000000
  | 1 => 0x2c50629e1601b38b80000000000000000000000000002bfc310102aec95b0540000000000000000000000000060ba00872fc21d5c49f80000000000000000000000000455f0110a494458b1636c000000000000000000000000153c6e9189e6d0a7494c300000000000000000000000003219f5413d1f08467fec880000000000000000000000003c1f286310d3f262478e700000000000000000000000002529c56946dc94bc9dd7980000000000000000000000000b8fd79a40f406df1b711800000000000000000000000001b34575b3d608cf447de4000000000000000000000000001b7da8954e25cbb4e1980000000000000000000000000000e0e3aabfe2ef7dfa3c
  | 2 => 0xe88f0453e472f3998000000000000000000000000000462ff0e2513d73acf9b8000000000000000000000000053b1e9e754a58b0e30098000000000000000000000000264f7cf7253eeb3116b86000000000000000000000000080908ffb373ab867cef760000000000000000000000000d6a50f6998115338372810000000000000000000000000b7f2a0f6ddbc9078c7d6d0000000000000000000000000505e39f2894637747685e0000000000000000000000000111807c190312e6c1b0c60000000000000000000000000019a3908414a44e0c18ff8000000000000000000000000000e170ecb09fb8e549b5800000000000000000000000
  | 3 => 0x103059a3fac253231f000000000000000000000000001006170861e5ac7144ff0000000000000000000000000231df947b59bbcc4427990000000000000000000000001913f54a04316a11415d110000000000000000000000007a280ad6d51e9759e23e760000000000000000000000011e16eecf048ab5a404ff9600000000000000000000000153cafa85461615d14c64d2000000000000000000000000ced118991d0e5106d374e20000000000000000000000003eb499b4650fbe185ee5fb00000000000000000000000008c1ea13cb1ce2e1cb1b3b00000000000000000000000000796219013d9af03c180500000000000000000000000000016301423e271588e23d
  | 4 => 0x1622a8cbd2ce3c34a26000000000000000000000000006a7d7402bc4537f875f400000000000000000000000007e66878d39b621188027e0000000000000000000000003985d5d218fd1085d856f0000000000000000000000000bf94b34fc757ab9069226c0000000000000000000000013c950dc7a96bcd986d50b80000000000000000000000010b571b5fd6a1b0f898858c000000000000000000000000722a245e6ac563479aadf00000000000000000000000001753b3d423aaacad95a2ee0000000000000000000000000200a2b9b4eb32f5b5b874000000000000000000000000000d1fa25dc53e7386e47600000000000000000000000
  | 5 => 0x9d91ba85e8555f07a0000000000000000000000000009b583d70fc075b8b8b60000000000000000000000000152ceec2f959289c315460000000000000000000000000f08185b4ca9cc95674b6a00000000000000000000000048a9baa0c4968dad5d7a44000000000000000000000000a878dee7f733de58a8f01c000000000000000000000000c557a4835f33661fad28cc00000000000000000000000075b3a1fa697f6b37c8d114000000000000000000000000228c496cb4dd75fdd69c22000000000000000000000000048bd7b6687cbfba1e344e0000000000000000000000000036f5bdda25afcb4c130e00000000000000000000000000006d988c65eff589ae62
  | 6 => 0x680bdd666be1224a9a000000000000000000000000001f20fd8eba856e7a91c4000000000000000000000000024b9793a285c881b9d4da0000000000000000000000001095fb50e286c56e8bda7000000000000000000000000036b387e81acad6159fc0740000000000000000000000005938a947b663582fb5345800000000000000000000000049fc18c2ed8990d8c771c40000000000000000000000001ebff21ec7702ef2a8eaf00000000000000000000000000602d5410fa5eb3ace72b200000000000000000000000000799de91eb851ea52608400000000000000000000000000029978ba9dcbba274fa200000000000000000000000
  | 7 => 0x1919f611ad287b773000000000000000000000000000189ee6e3ca6f4d3927300000000000000000000000000355e2bff0780097d2365000000000000000000000000025990658595704a48665d0000000000000000000000000b406904c7acc1fed67cbe00000000000000000000000019c496593e96608c743b9e0000000000000000000000001db04b528c2d9e081fc3ea000000000000000000000000114cb49db754729b219a7a00000000000000000000000004e7321d41db5413ff541f000000000000000000000000009bf4eb5f1b165a69af7f0000000000000000000000000006a25369a8e2aba88c6100000000000000000000000000000ace295e7c71818599
  | 8 => 0x99b97cb1641021c3e0000000000000000000000000002db4ba7aa73d2245b140000000000000000000000000035846a0f24fd36dfda86000000000000000000000000017f254b84e0b622ff46f000000000000000000000000004e0ecbf89fad81e5de35c00000000000000000000000007d650c8c53c70cc8babf8000000000000000000000000065decb337ac91b202df9c0000000000000000000000000292190f5ebfc3d7fe66f0000000000000000000000000007b2ecf4a62bb68b0056600000000000000000000000000091465065745a6f57f1400000000000000000000000000002c1e3faad2bf0a0cde00000000000000000000000
  | 9 => 0x16b09fbc90a63e9a0000000000000000000000000000161d8dc7d62d9d88e60000000000000000000000000002f941aa055873f496660000000000000000000000000021373170b61361272cba000000000000000000000000009d44716b0eecb66e9c8400000000000000000000000001631865816cdb0b21b3fc0000000000000000000000000191a7f30028fdc30f660c00000000000000000000000000e45130b81b7a26a0cfb4000000000000000000000000003e800529d739bd0da7c2000000000000000000000000000760f16ad43105b53d3e00000000000000000000000000004a47fb4e8e54ad18ae0000000000000000000000000000006af6336d6e6ff172
  | 10 => 0x575e4bd1f5d16a0c000000000000000000000000000019c829b941f72aa9d80000000000000000000000000001deb2b02ca6059b29ec000000000000000000000000000d3e28ee2d622f4f55a0000000000000000000000000002a97f99c2de755e99018000000000000000000000000004347dec288471d23999000000000000000000000000000357b2026ea264c0bbd380000000000000000000000000014f9d23c5938097bf8a00000000000000000000000000003c5c1872b9d5cbf135c00000000000000000000000000004341437273c10cd6580000000000000000000000000000012cf018572360a35c00000000000000000000000
  | 11 => 0x85957d6fa49ee70000000000000000000000000000008137fb57d3fe7b3f0000000000000000000000000000113892d2211c2ef3f10000000000000000000000000000be55a796fd60327ed1000000000000000000000000000379c3cf555671c5c6460000000000000000000000000007b9d03397a1afa34b96000000000000000000000000000891c6e3bbf5533c91820000000000000000000000000004c0349bc1fce96e71e2000000000000000000000000000142336450f54b568ce3000000000000000000000000000024686e5de288ed52fb000000000000000000000000000001594ecf219ccab47d00000000000000000000000000000001ca52e0b318c97d
  | _ => 0
private def up36 (r t : ℕ) := readWeight 92 (positive36 r) t
private def down36 (r t : ℕ) := readWeight 92 (negative36 r) t
set_option maxHeartbeats 0 in
private theorem basis36r0 : ∀ e : Fin 23,
    (weighted 23 (up36 0) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 0) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r1 : ∀ e : Fin 23,
    (weighted 23 (up36 1) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 1) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r2 : ∀ e : Fin 23,
    (weighted 23 (up36 2) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 2) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r3 : ∀ e : Fin 23,
    (weighted 23 (up36 3) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 3) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r4 : ∀ e : Fin 23,
    (weighted 23 (up36 4) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 4) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r5 : ∀ e : Fin 23,
    (weighted 23 (up36 5) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 5) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r6 : ∀ e : Fin 23,
    (weighted 23 (up36 6) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 6) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r7 : ∀ e : Fin 23,
    (weighted 23 (up36 7) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 7) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 7 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r8 : ∀ e : Fin 23,
    (weighted 23 (up36 8) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 8) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 8 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r9 : ∀ e : Fin 23,
    (weighted 23 (up36 9) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 9) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 9 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r10 : ∀ e : Fin 23,
    (weighted 23 (up36 10) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 10) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 10 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis36r11 : ∀ e : Fin 23,
    (weighted 23 (up36 11) (fun t => t ^ e.val) : ℤ) - (weighted 23 (down36 11) (fun t => t ^ e.val) : ℤ) =
      (1124000727777607680000 : ℤ) * baseCoord 36 11 e.val := by decide +kernel
def plan36 : IntegerMixer.Mixer (Nat.totient 36) where
  samples := 23
  den := 1124000727777607680000
  positive := by decide
  H := baseCoord 36
  up := up36
  down := down36
  basis r hr e he := by
    change r < 12 at hr
    change e < 23 at he
    interval_cases r
    · exact basis36r0 ⟨e, he⟩
    · exact basis36r1 ⟨e, he⟩
    · exact basis36r2 ⟨e, he⟩
    · exact basis36r3 ⟨e, he⟩
    · exact basis36r4 ⟨e, he⟩
    · exact basis36r5 ⟨e, he⟩
    · exact basis36r6 ⟨e, he⟩
    · exact basis36r7 ⟨e, he⟩
    · exact basis36r8 ⟨e, he⟩
    · exact basis36r9 ⟨e, he⟩
    · exact basis36r10 ⟨e, he⟩
    · exact basis36r11 ⟨e, he⟩

private def positive40 : ℕ → ℕ
  | 0 => 0x11906eda03c13715aca6ec0000000000000000000000000000000000000000000009c04a60289c0484064a9cd800000000000000000000000000000000000000000001685031015f8ad5022c4875a40000000000000000000000000000000000000000001539441ac3dcf49d81026bed700000000000000000000000000000000000000000009de7fa94393e138b8d58f36acc0000000000000000000000000000000000000000028060835cd3096b3a87bb6f2b28000000000000000000000000000000000000000005d892571feb5895a32da3b398240000000000000000000000000000000000000000081ac980a27864daa373ff0df420000000000000000000000000000000000000000006ba6513905686cbe87268f1646400000000000000000000000000000000000000000351214a02b01c024b7349fea1a8000000000000000000000000000000000000000000f1c316c04443cc0d501db0d80c00000000000000000000000000000000000000000025a52877df391ae4a406bae37000000000000000000000000000000000000000000002e7c90f3cad1a7a07c5e419e40000000000000000000000000000000000000000000017906dc1a9154f3000f551580000000000000000000000000000000000000000000000320d1dc155c6d473fb0a2c0000000d13f635492d326e4a4b890eb316
  | 1 => 0xd8768a1a8f4c8edcf1b12f1d9800000000000000000000000000000000000000007ae8a3ff4eb607165dcd4f362c540000000000000000000000000000000000000012333998ba009b3b22a68ac71ccc44000000000000000000000000000000000000011a9c36cea49ca784ee5eefdf1d72b0000000000000000000000000000000000000087f46b622cdee4c8da547c66265a8f800000000000000000000000000000000000023dbdfb1231d47b98b70a6379f96308400000000000000000000000000000000000057dcc48816167f6fdaa6c76f2ec4248400000000000000000000000000000000000080f9f47329d6fbb2280a41ff4fbfeb0000000000000000000000000000000000000072e59e8ba8f967305312f8d2f44205a80000000000000000000000000000000000003df0254a6c4af9ebec97cc4a2475b01c00000000000000000000000000000000000013d3a4fee6499700ec52ef7cb1a04ccc00000000000000000000000000000000000003a0938fa7eee81fcebd4649088f2d50000000000000000000000000000000000000005b0020006d1f68e5723f92c24855c80000000000000000000000000000000000000004522dc4436fcd9d212870b375c80c000000000000000000000000000000000000000018856da70a069aa427bae83b406c00000000000000000000000000000000000
  | 2 => 0x1ba1d927a3912e9032a00a434660000000000000000000000000000000000000003246d91e272f8b7daa43c588db70200000000000000000000000000000000000000d50b79efb4cdca573a4d9b3dae648e000000000000000000000000000000000000138495aa5291ba65191009975177ec4a000000000000000000000000000000000000d1ae06c607c2a9ba47ff1ed66e26708e0000000000000000000000000000000000049ea11668acee76b03b391a2ebb02cada00000000000000000000000000000000000ec17e5f70af8f21ad99866beccd6ea0f600000000000000000000000000000000001bdc78bb7960a7d0385904df23fab5162200000000000000000000000000000000001fc4e3801301904bd6bb9d02d379d5df92000000000000000000000000000000000015fa495dd14976b24591246eba83b809e60000000000000000000000000000000000091f47ccf11da5cb716ce776c4e5032d4a00000000000000000000000000000000000235018ba2466bb6cc49bcbeeeee7a7d7e0000000000000000000000000000000000004b9a6403eb5a5e0ca97ae7e87a1be5fa000000000000000000000000000000000000051ec0a5ede9ef569e77790a3775adbe0000000000000000000000000000000000000026d5599fade24cbb3ce921377562b200000000000000000000000000000000000000005dd1e56ee48ddc2703086c484696
  | 3 => 0x5f351ad8d4b9f15eac18b7476cf00000000000000000000000000000000000000035fb75261d95269785582e87fccad000000000000000000000000000000000000007fafa986c63d6afdc6027f218ffcf200000000000000000000000000000000000007badc1445d06d8564e4a043ffe18ea60000000000000000000000000000000000003b5c4c1955e47f89ecf032cf2900d9cd000000000000000000000000000000000000f9ce9d59ca870bb2a01de551ead2785f00000000000000000000000000000000000261f89952ad65e3356384d8eac0668ac40000000000000000000000000000000000037b7c09fb4296813b638a6d55734af70400000000000000000000000000000000000315a0ff0696efe49bf94cbcc5c3de5939000000000000000000000000000000000001a65a945b1179682456f868218977111b00000000000000000000000000000000000085adbe221900d78a52fd81ffc8589f92000000000000000000000000000000000000180680749ad8511435c48f21afb23df60000000000000000000000000000000000000247c20c0ebeedc87ba50847271f87cb0000000000000000000000000000000000000019b973dba6fd1e142f20abf2c1963900000000000000000000000000000000000000006678bd043dcd4715616223d3f71800000000000000000000000000000000000
  | 4 => 0x34d0a5a0419c0613480da65bdfe0000000000000000000000000000000000000005ff2280f5c986bbc4cd4d9e846f3e0000000000000000000000000000000000000195d4618546411c0880355f916e2bee0000000000000000000000000000000000002519f06623896826482b3d0c64901e6e0000000000000000000000000000000000018d95fcf7e762e179d3e8a8e6c275f4d6000000000000000000000000000000000008bbc5183c3dccf9907a1063277d681a9600000000000000000000000000000000001bcb70147dc9fd66886b500010588572260000000000000000000000000000000000343e2f2be1e76a9de25cc8c4a57061f62600000000000000000000000000000000003b39aa223450a37e9992d0fd9b450d74ba000000000000000000000000000000000028a81d7c02f66515d88e8709c8272b0d7a000000000000000000000000000000000010b1eba6936e646da4525b16b76ed66bca000000000000000000000000000000000003f9af57b23320ba0d543dab6eec8bb04a00000000000000000000000000000000000084a92861eb9c2a15192b24b2e3205ff2000000000000000000000000000000000000088a9ea1d4d47b4869c870646fb13832000000000000000000000000000000000000003898b966816e782059af2d3b0beea200000000000000000000000000000000000000004c4feb4d83424cc13b582ed9eba2
  | 5 => 0x4b6a321a2b056e796965b1c549b0000000000000000000000000000000000000002aad6fd49f1029ad3f1eea3fd6db50000000000000000000000000000000000000064b8b42380705df3993880da7e68960000000000000000000000000000000000000614e48cc1e1f183c2b780c46e39310e0000000000000000000000000000000000002e8ee3ece75029c39340bed4eb493f71000000000000000000000000000000000000c3335bee987897417326327e4c548fff000000000000000000000000000000000001da741bc3363715818bfe9ee0c13a21f0000000000000000000000000000000000002b16f2f1819fe4a999462a28eb0db90540000000000000000000000000000000000025e1dd6596539660905573e4fb016f0ed00000000000000000000000000000000000140f38253b9496bc58fba37cf5b963fe30000000000000000000000000000000000006424f7ada1d48d7b2fd3a3a444c404ae000000000000000000000000000000000000119c4f6711b2321eaea16a1267e21bbe000000000000000000000000000000000000019c448fb08e7110c3814c5dd61dff270000000000000000000000000000000000000010d3dc7852d0a8bb964085eb3ff5490000000000000000000000000000000000000000361f938d6fad783df0c2dcc9dcac00000000000000000000000000000000000
  | 6 => 0x151a60ccdf8478f2330caab0bee0000000000000000000000000000000000000002642568c77dc602bf5fa2c24e9e6e00000000000000000000000000000000000000a1739f0e13b35d9f3a6ab41fc8ac5e0000000000000000000000000000000000000eb8639d454c5dd3af4c1de1c2015fde0000000000000000000000000000000000009d3efeea28636c0022a9eef073701d8600000000000000000000000000000000000370ea7788fd4f1dfdcd10a403e2f54d0600000000000000000000000000000000000ae6bdf3e5bb8f408ebe557140c86e64560000000000000000000000000000000000145fd9a1799596b9ccb5e64a5a4e95e8d6000000000000000000000000000000000016eea070a8d90b45e85e6caeb519b6a48a00000000000000000000000000000000000f984fe9447afc005810f21e381a3f8a0a00000000000000000000000000000000000652771ef12f1a79a4914ecad512b6cd1a0000000000000000000000000000000000017a4d8ec35b6fb68a3626fa91ea783d9a0000000000000000000000000000000000002fe7713b8c4c26e269b68c53281e558200000000000000000000000000000000000002ee2b04e6844fdb0b011dd3a7c10e0200000000000000000000000000000000000000116aa557b60451d20c9a4c35a97eb2000000000000000000000000000000000000000011cb964671d2ea704ef8ad247632
  | 7 => 0x11001256eaceed7119e36d5ccf40000000000000000000000000000000000000000998f267d94114fde72390a5867f800000000000000000000000000000000000000169688364fc1adde9d27e17a1e858c000000000000000000000000000000000000015c077ce7bffa74b485ea965276dc100000000000000000000000000000000000000a5e41f93c5ed6dd054138a9278a3d140000000000000000000000000000000000002b45cec6d42b6fa387483ce5019060a80000000000000000000000000000000000006898f0b8c7090294fe3fe5b264fb1b8c00000000000000000000000000000000000096f2a0af93c00152ea520e7e61876b60000000000000000000000000000000000000838abfcb47694db43d9a81662dc274bc00000000000000000000000000000000000044d91326857b050e7135c1a020b871c80000000000000000000000000000000000001523b6b9110583daf0b4aa17c3115e8400000000000000000000000000000000000003a17c9d01ded17d71d0e5ec35a8bb900000000000000000000000000000000000000051dcf5257dca67df3d1c650e7fe93c00000000000000000000000000000000000000031f9d0533f90d0df1a85c50d8c298000000000000000000000000000000000000000008bc62f20b58add708ef2411986400000000000000000000000000000000000
  | 8 => 0x2e5ffbce91324614b792303430000000000000000000000000000000000000000053de8da031e54ee4d9beeddf9a1800000000000000000000000000000000000000160ed99fffd6af4b9a7dd05ac38ea000000000000000000000000000000000000002012cb9e992a7121931ae148491ff1800000000000000000000000000000000000015551060459209fe3b6d22b07b5cf01000000000000000000000000000000000000076f84a7bd1148af94c5285543360457800000000000000000000000000000000000176dd1d40b10e628557713bd5cf51a640000000000000000000000000000000000002b7fe08fc1286fd3ffae1d2aae1e7cf7800000000000000000000000000000000000308e75cf53ed81da43efb32fe2db93f500000000000000000000000000000000000020abc063d5d64dd77fabeb68bdce22448000000000000000000000000000000000000d0edba1d145ba80720880c1172d7a8a00000000000000000000000000000000000002fe101595fee1d2961d05ab55839894800000000000000000000000000000000000005e34958eed31ea6aa689d5b959b22700000000000000000000000000000000000000057f713387ef09ee18c12ebd8c236280000000000000000000000000000000000000001e0e5ce298f95c7e7db53f37e1c80000000000000000000000000000000000000000001a1f721f5ea80b32fe1f51bee28
  | 9 => 0x17ee8bafa1369d494a6f485dcd00000000000000000000000000000000000000000d78d223b56c20fdadbc1e49f8970000000000000000000000000000000000000001f9a53ac827b946e401456dd66506000000000000000000000000000000000000001e51412cb0a73d273dac5e0290cc8200000000000000000000000000000000000000e6307546fadafdcfb27eb0311d985700000000000000000000000000000000000003bba76b3d71043d3462f0757c8642dd00000000000000000000000000000000000008f74f27c74305bb2964aaa2a16205ac0000000000000000000000000000000000000cd69d8122f7b2ee380a80a5860f182c0000000000000000000000000000000000000b1411baaddb426b9bbc18b83a08b3eb00000000000000000000000000000000000005b9a20528d4bb00f315600d0bd8076100000000000000000000000000000000000001ba6cfdf2696cc725f9b1dcad9e8aa6000000000000000000000000000000000000004a32f302e94b82b544ac917660df3200000000000000000000000000000000000000064ecc367054c9b42c96c0d6e373d100000000000000000000000000000000000000003a3be87f2ab51ec59ebfde79894b00000000000000000000000000000000000000000093dc1cf1b9b5e4f93b2db45cc800000000000000000000000000000000000
  | 10 => 0x2b928de722c53033ab5f23a2e000000000000000000000000000000000000000004e9271ddba2153686d6fd6ab8940000000000000000000000000000000000000001498b1964b6fbf4adce93c3982c8a000000000000000000000000000000000000001dd5a7b843bbf420d9d4428ad6fbe0000000000000000000000000000000000000013c1834b6c9162d951b1adf0921c4be00000000000000000000000000000000000006d9c27c093975b70809f6e8537ff29c00000000000000000000000000000000000015740e4ea52547b6b8a16988c9ae7c6a00000000000000000000000000000000000027895944b4a4c696b4383a8eccc59a180000000000000000000000000000000000002bbb142166e2b3779c353530d9e59dda0000000000000000000000000000000000001d163386b1877cd50f94823484f09fcc0000000000000000000000000000000000000b740352db96de1eb2b6986a2d1c66ae000000000000000000000000000000000000029296cd02d661e66dc3210dc1dcafb0000000000000000000000000000000000000004ec0109568e01406422d5919820d3a000000000000000000000000000000000000000468ef00aac1b82909555819c928840000000000000000000000000000000000000000169b265f8de27e4bb3fae964065e00000000000000000000000000000000000000000011b1e79dd319d81c9b209f86d8
  | 11 => 0xf677c34b46ed5b0a780b1d1b0000000000000000000000000000000000000000008a48162c898f14ff7c2a43b767000000000000000000000000000000000000000014326faff81d492a6097ab4797ac000000000000000000000000000000000000000134a7ca6a6fb358ba648ccd61428200000000000000000000000000000000000000091ba51176f64d5d5c96ba23dd5a6d00000000000000000000000000000000000000259683e724b83ce34684618dbe272d0000000000000000000000000000000000000059a4183dc396f100b3443158d20c5a000000000000000000000000000000000000007f4220d38d364663c3116023efe7ac000000000000000000000000000000000000006ca851b98cfac65815a5c0db1e86b50000000000000000000000000000000000000037689ff12bdbc6e04dbfdc693070d100000000000000000000000000000000000000107097af3d19dd6f52ca8231d858380000000000000000000000000000000000000002b1b7be009c2215264ab41be295b2000000000000000000000000000000000000000038c8de00699637352e37a2da8023000000000000000000000000000000000000000001f476d7165883b8545cab8f00bb00000000000000000000000000000000000000000004a101f699b435e784ea37756200000000000000000000000000000000000
  | 12 => 0x13b41e1eb8f90a40c7f69ab900000000000000000000000000000000000000000023692a606cd5870b699adf06b10000000000000000000000000000000000000000093f3f12d66da50ddb69dca89a910000000000000000000000000000000000000000d56273a665879883958079c485d90000000000000000000000000000000000000008c9849fe55437a46e288540d1478d0000000000000000000000000000000000000030789486389d9446e4c33c897b72c50000000000000000000000000000000000000096c290e0e47af151ee839cebc304750000000000000000000000000000000000000113974cffad15d0e5e57cd41b35c93d000000000000000000000000000000000000012dd9e1def82d797723ef8be19ef50b00000000000000000000000000000000000000c65c43fe794d066898e40f53faed33000000000000000000000000000000000000004cedd8b25c4c57bfd17d7e747592f30000000000000000000000000000000000000010f1e17e56f9a568cdeb545aca790b0000000000000000000000000000000000000001f967b254cae4f5d39e03dabbb8ef00000000000000000000000000000000000000001b5066d18fbb324614738e49a197000000000000000000000000000000000000000000852bd73e7fd9285aaa29c3fdc70000000000000000000000000000000000000000000060f694d43cd1c34f21d46f9f
  | 13 => 0x4f5a432758a0da7cfe95a3180000000000000000000000000000000000000000002c59cd88d124ddb9b9f7878f2800000000000000000000000000000000000000000673231d231b969ee2501c82db7000000000000000000000000000000000000000006214d8ad088207df61111e7e91f00000000000000000000000000000000000000002e0bc9f9942fb77e4451bf08d7448000000000000000000000000000000000000000bcc828188b0535693c40673782bf8000000000000000000000000000000000000001bebfc75712b30eb42e1c0e78d49c0000000000000000000000000000000000000002746d981b8d29b4935220437266da000000000000000000000000000000000000000212a9c099cfba49297c60bff03f5280000000000000000000000000000000000000010af41d9a20ad6af190d5712b0a0980000000000000000000000000000000000000004ddee211b5cf5c53669aa995956b00000000000000000000000000000000000000000c7cc8eeedaa4ee83f0403000b17000000000000000000000000000000000000000000ffd064180e3ba8efb4994f90c7800000000000000000000000000000000000000000087a46f147e93c15b41204073480000000000000000000000000000000000000000000130dcc8325dc4cd097bdfeb200000000000000000000000000000000000
  | 14 => 0x496fbf780cfa6c8d790eb300000000000000000000000000000000000000000000837866ad9ad73e5087dc7dfd000000000000000000000000000000000000000000222ef6eadfd74972b1e775267f00000000000000000000000000000000000000000310f7effba195e5bf296ba9dd790000000000000000000000000000000000000000202548933e288763f8b45223e3770000000000000000000000000000000000000000b0309accc76ec0b8014e132bb0c900000000000000000000000000000000000000021ff726a2761e06a73edf104bdac30000000000000000000000000000000000000003d9cbcbb2d884dd07dd9e621c366500000000000000000000000000000000000000042cb2e37300f38d82031a788db4e90000000000000000000000000000000000000002b5aecda5ad94b0e4f62712e7188700000000000000000000000000000000000000010902d802b1bf45273d32adb313ed0000000000000000000000000000000000000000394b4c52e0713252deee6b05e45b000000000000000000000000000000000000000006851ab5f11dbc521d462ac83f2d000000000000000000000000000000000000000000578391e026ed5c9165fa318d73000000000000000000000000000000000000000000019a1d3651fedc7d46dd86849100000000000000000000000000000000000000000000011b5e3dd342694db925b307
  | 15 => 0xd730289cfce90c764185300000000000000000000000000000000000000000000077bfe0c3b2ceda7c22fb915000000000000000000000000000000000000000000011548711129ec6125b5cd429e000000000000000000000000000000000000000000106192657eddec25340e25f8d60000000000000000000000000000000000000000007a4836335c0b3921e966b3ed11000000000000000000000000000000000000000001f1c5d1f84f554cc1813d24a5d7000000000000000000000000000000000000000004904c8831f594c9ab3881eaefd00000000000000000000000000000000000000000065bae164340f204562a56a2c1240000000000000000000000000000000000000000054ef5e4de995562fbbc0a959fe5000000000000000000000000000000000000000002a2718b14b0dd3a832328d999f3000000000000000000000000000000000000000000c18af249c0c6900195dabfefb60000000000000000000000000000000000000000001e6ba29786c2900395beaf5aa6000000000000000000000000000000000000000000025fd6e8e0591d07d6ad27325700000000000000000000000000000000000000000000138566fa3000366d8c9fa28100000000000000000000000000000000000000000000002a27f998e14057576d563c00000000000000000000000000000000000
  | _ => 0
private def negative40 : ℕ → ℕ
  | 0 => 0x926157e156932c95f126000000000000000000000000000000000000000000000104ea96f806220e85a847b60000000000000000000000000000000000000000000043830582d41c9d2715a779b60000000000000000000000000000000000000000000605e655ea2187b6616bb640e60000000000000000000000000000000000000000003ec219d078ee9191f5f573bd5e000000000000000000000000000000000000000001559a5204cfb4852fecc28d08ee000000000000000000000000000000000000000004165b4b061c3506944ee4aed14e00000000000000000000000000000000000000000757179c6ea34cf2e77058f8f3fe000000000000000000000000000000000000000007dfbfe3adcc9912bf0f597bf8b20000000000000000000000000000000000000000050c5856881eaffa7874c9bcd4e2000000000000000000000000000000000000000001e68f46911d4775764a3c506ea2000000000000000000000000000000000000000000675ec8faa7f4aa12cc103990b20000000000000000000000000000000000000000000b8480d7be577f5e0b923b2e4a0000000000000000000000000000000000000000000096a9ac02df113a31e6c747fa0000000000000000000000000000000000000000000002ac010200ffeca53704f0da00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x6f99460fda15ad52298e968e020000000000000000000000000000000000000000cb2cfa32ddccb3c3f1284cea60ca0000000000000000000000000000000000000035d8b07687e8a63fe026f8da78a51200000000000000000000000000000000000004efe54a6fb40fd900c3d727400e6cba0000000000000000000000000000000000003516fb631471b3a1254b363424a527ea0000000000000000000000000000000000012bc7beb3db42121b6a5360ec511e2392000000000000000000000000000000000003bee4a010cd7e1ae391a97b1f8ecb5f1a00000000000000000000000000000000000715bafd8f5c0a70de79f69ef98b1896a200000000000000000000000000000000000818d5b41b50a34ea5c7ae69a88cb7bec60000000000000000000000000000000000059e56f02db3fe1dd58f67e107d3f2399e000000000000000000000000000000000002578f7d7635696571c9bec8e1fb3637b600000000000000000000000000000000000091ff33558bce93410751e52a281ee82e00000000000000000000000000000000000013bf952aa93f550761634de406a52fce000000000000000000000000000000000000015e007b173d11d8a1ee249440582486000000000000000000000000000000000000000b1c75af9bac675934157f8d7f9f9e0000000000000000000000000000000000000000343f1070628a4cfbb115a1d4b1f6
  | 2 => 0x3594d86eaf8f74d8dc2fed60ee64000000000000000000000000000000000000001e6777a591febd7fa3ccacf2960ef8000000000000000000000000000000000000047fb2cc9e47e92c671a682070516d7c00000000000000000000000000000000000045cbc9c71df7a77e72f84caa752e94f000000000000000000000000000000000000218a9daef05377e5ab7bc0ba1966beea4000000000000000000000000000000000008d5e539b8be180bb3fc4c4c3282d95ec80000000000000000000000000000000000159d736c267de8877f39cb55f640eb16dc00000000000000000000000000000000001faa91bbe764553dcac981546d7a77202000000000000000000000000000000000001c22c71ea41740317e68986eb3893608cc00000000000000000000000000000000000f1cfa15bd3afe56d65505066adaec8d08000000000000000000000000000000000004d012c901b0a5a59304659ba6b5b00994000000000000000000000000000000000000df8ff3e7baf19e67f5a00fad6b7087f0000000000000000000000000000000000000159587ea985d91b248ebb888a772382c00000000000000000000000000000000000000fd27197b61442bb1ddf957c5f348380000000000000000000000000000000000000004970d12baebcb5b3c44da7338d4140000000000000000000000000000000000
  | 3 => 0x311dbfed05828d7666547dacd68000000000000000000000000000000000000000594d46732b613035f6940b3a6efc8000000000000000000000000000000000000017a181e4f66ed3f50316ff6f0e74da8000000000000000000000000000000000000229ada3ca75ed9d972ae262a190da50800000000000000000000000000000000000173543ef5c55aa2988e563b3598f397880000000000000000000000000000000000082b753a51b34fa3dc53ac5f2e70e1876800000000000000000000000000000000001a0d20fc7cd95edde419153285d0e58c4800000000000000000000000000000000003115b74aa8513afaee8408e781cfcfdb28000000000000000000000000000000000037d15c22b563a083a9d8ff4f2c646b353800000000000000000000000000000000002679a09033393b00c97ba7f63794d2345800000000000000000000000000000000000fe3a69595c1c025a555941b8110c304f8000000000000000000000000000000000003d0bd3c8856e41d8147356ed054935f18000000000000000000000000000000000000811271390404a17487fc1e45881b3fd800000000000000000000000000000000000008872f7a048fbdb877720ce95f6da678000000000000000000000000000000000000003c4b279de03d602d869f1763ad471800000000000000000000000000000000000000006619127a23f467d3683fa634ceb8
  | 4 => 0x6655e61e82277ae403d05a30440c0000000000000000000000000000000000000039f8ac5486fb1402e0e7d24c6bdbc8000000000000000000000000000000000000088fa6a721dd95ee05cca4fb02f6e73400000000000000000000000000000000000084842e39eb156194be067b42d00a9b90000000000000000000000000000000000003f8272308ca5dffbe484db9715ded850c000000000000000000000000000000000010acc2d7d3b2d609c2a3e6391722bdd378000000000000000000000000000000000028a0c773d2363f8baeaa60e72870b2f91400000000000000000000000000000000003b377eae0ce0c6eb0816156636aa1352e000000000000000000000000000000000003443e6ca9992237dff12071536abd3478400000000000000000000000000000000001bd25669995f8f8fa8913bd082cfdce638000000000000000000000000000000000008bee6f84d5c053b24a63c247f7fce277c0000000000000000000000000000000000018e29fb78e1eaa1903f312d93cf54fc90000000000000000000000000000000000000251ad3376e09d37d8ccd10fd7f1a956400000000000000000000000000000000000001928a2131c68fd61c5d116aec16ff8800000000000000000000000000000000000000058f645a3e66ed7ac5e827b0ebd23c0000000000000000000000000000000000
  | 5 => 0x26f077f954e26d0003a60ae8a0e00000000000000000000000000000000000000046abcf0b494937d29d2a05b59642e000000000000000000000000000000000000012a981dcd0f0134900afcae2659d3be0000000000000000000000000000000000001b434bc82b2100f424576346550f3b1e00000000000000000000000000000000000123b735591603086fd7ac303d7e5d54a6000000000000000000000000000000000006657ac91d7801896854405c5631c43cc60000000000000000000000000000000000144fffff23b540fe5e8884eecdb1576fb60000000000000000000000000000000000261388ffb7903cf6f70a29c2a97400a01600000000000000000000000000000000002b045cee150b0ac10d3e9cda66f5622dea00000000000000000000000000000000001d659c3615218384471f2d7aba8e20054a00000000000000000000000000000000000bff24ea656b2720ceac79405131ca3e3a000000000000000000000000000000000002d4b4a75db3109c21210ee458163df15a0000000000000000000000000000000000005d1ffb216080e37e1932e67d947a36e200000000000000000000000000000000000005d7aa31a0fdf94a8ff55baac1b71d4200000000000000000000000000000000000000248989b71a4d9825ff13d5309fbad200000000000000000000000000000000000000002a007cffb86689961ff220b9eff2
  | 6 => 0x28d98868bd4693595260e6c25f9c00000000000000000000000000000000000000171732514b4fc745c3af9879130e780000000000000000000000000000000000000366c6bded5f0b8fc48a38df5b3a6a74000000000000000000000000000000000000347f465ab3e6aafdab266fa1911d6a30000000000000000000000000000000000001912aa04537b8662870bfe03bc2b946fc0000000000000000000000000000000000068e47d30682432a64184a6f2fbde5a30800000000000000000000000000000000000fe463b39f7514fca92e09f7ef99121af4000000000000000000000000000000000017043d64792143492803e52ec9876e7ca00000000000000000000000000000000000142627a2c8e91898854464e275b5e086f400000000000000000000000000000000000a9bf034a6b14442a6e91da10b1a8a310800000000000000000000000000000000000348ca6f4ae1183d17f0ba90e1ee6446fc0000000000000000000000000000000000009223853706630bdf60431060a227b2300000000000000000000000000000000000000d1ceef712ae6ac5d6ffa999a2f2327400000000000000000000000000000000000000844b524b767a8b6fd4de8ac59e047800000000000000000000000000000000000000018a156d20a12c9bb8b232092c539c0000000000000000000000000000000000
  | 7 => 0x8c9912fcedb0189286a9aeb6be0000000000000000000000000000000000000000fe99889ab6211580d09ab1cf144e00000000000000000000000000000000000000430f366c80bd65bd49aca06b6715ee000000000000000000000000000000000000061ac5bf602e30edf8c83303f125333e00000000000000000000000000000000000041178a12331a09b93cdb46b17e68a2160000000000000000000000000000000000016bddd828d174897247c6156016f2f7660000000000000000000000000000000000047dba9f8f283dfb394d41a4983ecc4fa60000000000000000000000000000000000085df5f2708d55984a8bfdf4e9658670b6000000000000000000000000000000000009612f73fd41473653388659dfaea997fa0000000000000000000000000000000000065876703981be93852d001325176109aa0000000000000000000000000000000000028dfa6c60d12189ba48b926de75ec2eca000000000000000000000000000000000000975ee9b6e626116c24eb60f3ecbeb9ba00000000000000000000000000000000000012e33f631f8e22356eb9b9a788e54eb20000000000000000000000000000000000000120b5084b28a7f5f36d354ad81ff6220000000000000000000000000000000000000006692580feb2894564cb20ffa5ac22000000000000000000000000000000000000000005fbd8a65959e0b7254904e716d2
  | 8 => 0x59a98cc7d4817eac591061be520000000000000000000000000000000000000000328c8c255ec996db636182a2183900000000000000000000000000000000000000076c82005e88bbfdeba8fe9cecd2d300000000000000000000000000000000000000722ce8b9c805e71d44b7c3c272e62e0000000000000000000000000000000000000364e539b07ae76a0ae83c404a438f600000000000000000000000000000000000000e212bb97c49d171c835759b287e86d3000000000000000000000000000000000000220c5bdb85882e011adf11fdd07f321d00000000000000000000000000000000000030f30dc667598216a424a88b8c220ef40000000000000000000000000000000000002a73b704ecd92ff7f201256f95906f9a0000000000000000000000000000000000001614a2764a8918f239a22dc3e42d2c0f00000000000000000000000000000000000006b909eafd5a0b3bbec55ff2371e2ead0000000000000000000000000000000000000124151ea945fbd2aeee7c3bc0cf2b7e000000000000000000000000000000000000001943a7adb8c1e36550d702246b6d540000000000000000000000000000000000000000ef96fc6c0111b54bd9f91902b4450000000000000000000000000000000000000000027bd342bb5dfb6b008c7de001c300000000000000000000000000000000000
  | 9 => 0xc62e7abfa718c2b927ac397440000000000000000000000000000000000000000165e95c0bcfc1ee9e941e097a5480000000000000000000000000000000000000005dfb7cff1554eeda28d9e9b3d028400000000000000000000000000000000000000886797340897e4c977ff57dd899bd800000000000000000000000000000000000005a87ddab7edeaebdf721a230c59b5b40000000000000000000000000000000000001f7a020444ec6e67d4777d13afa214e800000000000000000000000000000000000062e255435bee20e0f1538c18e83d4374000000000000000000000000000000000000b6ee03423b76be572e47f1efd275b4f8000000000000000000000000000000000000cb487db9e55d5737e6e2b230b440b48c0000000000000000000000000000000000008800ec7aa63351bd31b6dd40db3a855800000000000000000000000000000000000035f512786984f3817a1cd3147285064c0000000000000000000000000000000000000c3ddbfa5682c3a341ad60dfc65b2088000000000000000000000000000000000000017beeecf9ecf64fb856d57e48a4e97c0000000000000000000000000000000000000015b41c6180e40523243340118ce678000000000000000000000000000000000000000072a89045a6f1744940cfc57bc8bc0000000000000000000000000000000000000000005e15b1bd5ba3468c73cd2668a8
  | 10 => 0x542012864c791e57343e8d0c6000000000000000000000000000000000000000002f47cfdfd7cc6bf68ab20fb90bd00000000000000000000000000000000000000006eb54aba19c8e356cfce282efaeb00000000000000000000000000000000000000069fb0cc50b018a4eebf047479c3f600000000000000000000000000000000000000322b1e027e6f7c9634089deeca10ec00000000000000000000000000000000000000cfad16145467ef28d09a81d1f54daf00000000000000000000000000000000000001f113632e97ff7379b3b817a7b51a9d00000000000000000000000000000000000002c4c41c6dc3fb131dc3e70b903b146400000000000000000000000000000000000002606cd8dc6c49620c81d4936d1b156600000000000000000000000000000000000001385a00df2ba2e863b52f46d1fd5d0b000000000000000000000000000000000000005d7a53481abb0c54e3474f1f5761e5000000000000000000000000000000000000000f7ebdc9dc744709a1bcbe2504a5c600000000000000000000000000000000000000014bb5dce744b5f4705787b3e84a0800000000000000000000000000000000000000000bacb2cf6cf552cd5dad9372e6690000000000000000000000000000000000000000001c8c9051521c3f4e1df2f3a77300000000000000000000000000000000000
  | 11 => 0x7fc217722a0cf850038e4f5b000000000000000000000000000000000000000000e601566780ac2dc9e2565843bb00000000000000000000000000000000000000003c2e69c8367b730c538936d74e5300000000000000000000000000000000000000056fdb9068dfbcb29fd3503cb376d3000000000000000000000000000000000000003976dd34e4023f7d18abe6d97c8f37000000000000000000000000000000000000013decbdbdcd8fe9e68a1724bbbc7ed700000000000000000000000000000000000003e04ce1e30d01192596bf4352e5451f000000000000000000000000000000000000071d7433fa8f3a365b8b4949e3c8b35f00000000000000000000000000000000000007d4f774c87ab19bc5c3f8b695ac3a71000000000000000000000000000000000000052d9ae37e35fd38867887815767ba1100000000000000000000000000000000000002060632ccf82efca269515614e958790000000000000000000000000000000000000073370d47f15cb77ceed7f4feff2c79000000000000000000000000000000000000000d985cc772a39824433e67db06adbd0000000000000000000000000000000000000000bf54b5c3df735eb93d4aceeb3e1d000000000000000000000000000000000000000003bb1318cfe935f673cec2d70d5500000000000000000000000000000000000000000002cecc77a38ad406a838e22e95
  | 12 => 0x25fabd56a165c231d1ff19aea000000000000000000000000000000000000000001544df2e7e5ab52e45f69ce246c0000000000000000000000000000000000000000319981235b5641f7763310b805a60000000000000000000000000000000000000002f42d4c380679f5d37580aee232180000000000000000000000000000000000000016408b4838236ebed811292ef7898a000000000000000000000000000000000000005b89a6e7e09a692763719d1c427b3400000000000000000000000000000000000000d979dc571c4c49f49191b34eb39e9600000000000000000000000000000000000001335802305a32e47ce8c2f29194bdd00000000000000000000000000000000000000104fbb3a6a7632e224d80e6bbe2114e00000000000000000000000000000000000000842f822b0f395f0e476b59e096d8140000000000000000000000000000000000000026e2a535d45d6ba5a80574866e074200000000000000000000000000000000000000064d74db3bcfa625499c491c3c7498000000000000000000000000000000000000000082e6cfb4449552b0a795f0a2353e0000000000000000000000000000000000000000046ad9531878d37169392458e3cc0000000000000000000000000000000000000000000a2c08a8acc2d0163c7b0529820000000000000000000000000000000000
  | 13 => 0x29348394020d2f7f1edcb5d000000000000000000000000000000000000000000049ea304b8cdd16c25080a1829000000000000000000000000000000000000000001342eadd2fdbc3d59f3a3ea2c8500000000000000000000000000000000000000001bb6b83a1ce49f47148d70afb7610000000000000000000000000000000000000001235e8c7f297fe05037157ca7bfc100000000000000000000000000000000000000064236791b67db8088fbf21ab73edd0000000000000000000000000000000000000013655156e923f6887f7e724109c83900000000000000000000000000000000000000234df87bdde8b8d04afe84a94d20e5000000000000000000000000000000000000002678ecc6c163b4e3acacf83350a277000000000000000000000000000000000000001920806a914f1ab586604c838a039b0000000000000000000000000000000000000009abe621000b09db60b210d122474f00000000000000000000000000000000000000021c38668f7d71f0509f21338e292300000000000000000000000000000000000000003e2f56760d5842e450ca87eaffab0000000000000000000000000000000000000000034ee57a2d1de440ba6d3d09df9f0000000000000000000000000000000000000000000fcb93d311bfa34266291ad6b3000000000000000000000000000000000000000000000b2e60a951a62bb0861d8457
  | 14 => 0x8d496a4f921f0b24cfee46200000000000000000000000000000000000000000004eccde7de956d018ca15aef94000000000000000000000000000000000000000000b6ebaa31110576f0cec323ffc600000000000000000000000000000000000000000ad63e56f120825cff06576946c80000000000000000000000000000000000000000512741ee48c6cdee3994b38a8ed200000000000000000000000000000000000000014b8d96610da89114a6f34c0a4fec00000000000000000000000000000000000000030d6edafbab3d38d7bba772078c66000000000000000000000000000000000000000445fe62cdcec2eb3f13f2d549b4f00000000000000000000000000000000000000003969861bbe395eeb11ee8e2146f560000000000000000000000000000000000000001cafa7019b245c400483fd1f5682c000000000000000000000000000000000000000084c7e0c83525d7e9d7a073badec20000000000000000000000000000000000000000151369a68c8a66d0e857414751c8000000000000000000000000000000000000000001aa39b215c6adbc48a4b79c5b760000000000000000000000000000000000000000000de5074d997133d819f3f4cad4000000000000000000000000000000000000000000001e928ba533b451a63b9597120000000000000000000000000000000000
  | 15 => 0x6ff6a9ca3ea189285c136000000000000000000000000000000000000000000000c804fdeded258992e6661f6000000000000000000000000000000000000000000033e2590d4551e83cb33bde1260000000000000000000000000000000000000000004a44915494267ddfbcee8477260000000000000000000000000000000000000000030844cdbc3ed29b532a330124ee0000000000000000000000000000000000000000109048927fb6f6a90bfc80edea2e000000000000000000000000000000000000000032f07f9b4d0011d12eb13f50aebe00000000000000000000000000000000000000005be66b27f35669553004b6ae4a3e0000000000000000000000000000000000000000631b667b5c5ad97d34336175f06200000000000000000000000000000000000000003feec6d3598b8c89f6c3dec16ba20000000000000000000000000000000000000000183ebe3934cc467a2b9558ce4a7200000000000000000000000000000000000000000531fcbdd163adcd47ecc926e57200000000000000000000000000000000000000000095b72454113e3ac4999a3776fa00000000000000000000000000000000000000000007becd701263c190fbcba31dba0000000000000000000000000000000000000000000023b1f65dfd7e38e55ec4582a00000000000000000000000000000000000000000000001826d2e90c0f57cc1803aa
  | _ => 0
private def up40 (r t : ℕ) := readWeight 136 (positive40 r) t
private def down40 (r t : ℕ) := readWeight 136 (negative40 r) t
set_option maxHeartbeats 0 in
private theorem basis40r0 : ∀ e : Fin 31,
    (weighted 31 (up40 0) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 0) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r1 : ∀ e : Fin 31,
    (weighted 31 (up40 1) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 1) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r2 : ∀ e : Fin 31,
    (weighted 31 (up40 2) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 2) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r3 : ∀ e : Fin 31,
    (weighted 31 (up40 3) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 3) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r4 : ∀ e : Fin 31,
    (weighted 31 (up40 4) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 4) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r5 : ∀ e : Fin 31,
    (weighted 31 (up40 5) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 5) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r6 : ∀ e : Fin 31,
    (weighted 31 (up40 6) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 6) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r7 : ∀ e : Fin 31,
    (weighted 31 (up40 7) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 7) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 7 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r8 : ∀ e : Fin 31,
    (weighted 31 (up40 8) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 8) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 8 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r9 : ∀ e : Fin 31,
    (weighted 31 (up40 9) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 9) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 9 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r10 : ∀ e : Fin 31,
    (weighted 31 (up40 10) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 10) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 10 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r11 : ∀ e : Fin 31,
    (weighted 31 (up40 11) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 11) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 11 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r12 : ∀ e : Fin 31,
    (weighted 31 (up40 12) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 12) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 12 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r13 : ∀ e : Fin 31,
    (weighted 31 (up40 13) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 13) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 13 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r14 : ∀ e : Fin 31,
    (weighted 31 (up40 14) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 14) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 14 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis40r15 : ∀ e : Fin 31,
    (weighted 31 (up40 15) (fun t => t ^ e.val) : ℤ) - (weighted 31 (down40 15) (fun t => t ^ e.val) : ℤ) =
      (265252859812191058636308480000000 : ℤ) * baseCoord 40 15 e.val := by decide +kernel
def plan40 : IntegerMixer.Mixer (Nat.totient 40) where
  samples := 31
  den := 265252859812191058636308480000000
  positive := by decide
  H := baseCoord 40
  up := up40
  down := down40
  basis r hr e he := by
    change r < 16 at hr
    change e < 31 at he
    interval_cases r
    · exact basis40r0 ⟨e, he⟩
    · exact basis40r1 ⟨e, he⟩
    · exact basis40r2 ⟨e, he⟩
    · exact basis40r3 ⟨e, he⟩
    · exact basis40r4 ⟨e, he⟩
    · exact basis40r5 ⟨e, he⟩
    · exact basis40r6 ⟨e, he⟩
    · exact basis40r7 ⟨e, he⟩
    · exact basis40r8 ⟨e, he⟩
    · exact basis40r9 ⟨e, he⟩
    · exact basis40r10 ⟨e, he⟩
    · exact basis40r11 ⟨e, he⟩
    · exact basis40r12 ⟨e, he⟩
    · exact basis40r13 ⟨e, he⟩
    · exact basis40r14 ⟨e, he⟩
    · exact basis40r15 ⟨e, he⟩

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
  by_cases h10 : d = 10
  · subst h10; exact ⟨plan10, by funext r e; rfl⟩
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
  by_cases h15 : d = 15
  · subst h15; exact ⟨plan15, rfl⟩
  by_cases h18 : d = 18
  · subst h18; exact ⟨plan18, rfl⟩
  by_cases h20 : d = 20
  · subst h20; exact ⟨plan20, rfl⟩
  by_cases h36 : d = 36
  · subst h36; exact ⟨plan36, rfl⟩
  by_cases h40 : d = 40
  · subst h40; exact ⟨plan40, rfl⟩
  exact False.elim (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction)

noncomputable def planOf {q d : ℕ} (hq : SmallModAP.Good q) (hd : d ∣ Group30.s3 q) :
    IntegerMixer.Mixer d.totient :=
  (choosePlan30 d (supported_cyc_dvd (good_cyc hq) hd)).val

theorem planOf_H {q d : ℕ} (hq : SmallModAP.Good q) (hd : d ∣ Group30.s3 q) :
    (planOf hq hd).H = baseCoord d :=
  (choosePlan30 d (supported_cyc_dvd (good_cyc hq) hd)).property

end SmallModAP.Plans30
