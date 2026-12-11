import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Parameters

namespace SmallModAP.Group30
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer

def s1 : ℕ → ℕ
  | 24 => 2
  | _ => 1

def s2 : ℕ → ℕ
  | 3 => 2
  | 4 => 2
  | 7 => 2
  | 8 => 2
  | 11 => 2
  | 12 => 2
  | 16 => 2
  | 19 => 2
  | 20 => 2
  | 23 => 2
  | 24 => 2
  | 28 => 2
  | _ => 1

def s3 : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 7 => 3
  | 8 => 2
  | 11 => 5
  | 12 => 2
  | 13 => 12
  | 16 => 4
  | 17 => 16
  | 19 => 9
  | 20 => 4
  | 23 => 11
  | 24 => 2
  | 28 => 6
  | 29 => 28
  | _ => 1

def size (q : ℕ) : ℕ := s1 q * s2 q * s3 q

def gen1 : ℕ → ℕ
  | 24 => 5
  | _ => 1

def gen2 : ℕ → ℕ
  | 3 => 2
  | 4 => 3
  | 7 => 6
  | 8 => 3
  | 11 => 10
  | 12 => 5
  | 16 => 7
  | 19 => 18
  | 20 => 11
  | 23 => 22
  | 24 => 7
  | 28 => 13
  | _ => 1

def gen3 : ℕ → ℕ
  | 5 => 2
  | 7 => 2
  | 8 => 5
  | 11 => 3
  | 12 => 7
  | 13 => 2
  | 16 => 3
  | 17 => 3
  | 19 => 4
  | 20 => 3
  | 23 => 2
  | 24 => 13
  | 28 => 3
  | 29 => 2
  | _ => 1

def c1 (q c : ℕ) : ℕ := c / (s2 q * s3 q)
def c2 (q c : ℕ) : ℕ := Nat.mod (c / s3 q) (s2 q)
def c3 (q c : ℕ) : ℕ := Nat.mod c (s3 q)

def res (q c : ℕ) :=
  Nat.mod (gen1 q ^ c1 q c * gen2 q ^ c2 q c * gen3 q ^ c3 q c) q

def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)

def op (q i j : ℕ) :=
  Nat.mod (c1 q i + c1 q j) (s1 q) * (s2 q * s3 q) +
  Nat.mod (c2 q i + c2 q j) (s2 q) * s3 q +
  Nat.mod (c3 q i + c3 q j) (s3 q)

def subClass (q c i : ℕ) :=
  Nat.mod (c1 q c + s1 q - c1 q i) (s1 q) * (s2 q * s3 q) +
  Nat.mod (c2 q c + s2 q - c2 q i) (s2 q) * s3 q +
  Nat.mod (c3 q c + s3 q - c3 q i) (s3 q)

set_option maxHeartbeats 0 in
private theorem tables {q : ℕ} (hm : SmallModAP.Good q) :
    (∀ a : Fin q, a.val.Coprime q → locate q a.val < size q ∧ res q (locate q a.val) = a.val) ∧
    (∀ i j : Fin (size q), (res q i = res q j → i.val = j.val) ∧
      res q (op q i j) = Nat.mod (res q i * res q j) q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem op_lt {q i j : ℕ} (hm : SmallModAP.Good q) : op q i j < size q := by
  have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold op size
  have h1 : Nat.mod (c1 q i + c1 q j) (s1 q) < s1 q := Nat.mod_lt _ hs.1
  have h2 : Nat.mod (c2 q i + c2 q j) (s2 q) < s2 q := Nat.mod_lt _ hs.2.1
  have h3 : Nat.mod (c3 q i + c3 q j) (s3 q) < s3 q := Nat.mod_lt _ hs.2.2
  have h23 : Nat.mod (c2 q i + c2 q j) (s2 q) * s3 q + Nat.mod (c3 q i + c3 q j) (s3 q) < s2 q * s3 q := by
    have : (Nat.mod (c2 q i + c2 q j) (s2 q) + 1) * s3 q ≤ s2 q * s3 q :=
      Nat.mul_le_mul_right _ h2
    linarith
  have h123 : (Nat.mod (c1 q i + c1 q j) (s1 q) + 1) * (s2 q * s3 q) ≤ s1 q * (s2 q * s3 q) :=
    Nat.mul_le_mul_right _ h1
  nlinarith

theorem subClass_lt {q c i : ℕ} (hm : SmallModAP.Good q) : subClass q c i < size q := by
  have hs : 0 < s1 q ∧ 0 < s2 q ∧ 0 < s3 q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold subClass size
  have h1 : Nat.mod (c1 q c + s1 q - c1 q i) (s1 q) < s1 q := Nat.mod_lt _ hs.1
  have h2 : Nat.mod (c2 q c + s2 q - c2 q i) (s2 q) < s2 q := Nat.mod_lt _ hs.2.1
  have h3 : Nat.mod (c3 q c + s3 q - c3 q i) (s3 q) < s3 q := Nat.mod_lt _ hs.2.2
  have h23 : Nat.mod (c2 q c + s2 q - c2 q i) (s2 q) * s3 q + Nat.mod (c3 q c + s3 q - c3 q i) (s3 q) < s2 q * s3 q := by
    have : (Nat.mod (c2 q c + s2 q - c2 q i) (s2 q) + 1) * s3 q ≤ s2 q * s3 q :=
      Nat.mul_le_mul_right _ h2
    linarith
  have h123 : (Nat.mod (c1 q c + s1 q - c1 q i) (s1 q) + 1) * (s2 q * s3 q) ≤ s1 q * (s2 q * s3 q) :=
    Nat.mul_le_mul_right _ h1
  nlinarith

set_option maxHeartbeats 0 in
theorem op_iff {q i j c : ℕ} (hm : SmallModAP.Good q) (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  have htab : ∀ a b d : Fin (size q), op q a.val b.val = d.val ↔ b.val = subClass q d.val a.val := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact htab ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩

theorem cls_spec {q n : ℕ} (hm : SmallModAP.Good q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  exact (tables hm).1 ⟨Nat.mod n q, Nat.mod_lt n hp⟩ h

theorem cls_mul {q a b : ℕ} (hm : SmallModAP.Good q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a * b) = op q (cls q a) (cls q b) := by
  obtain ⟨la, ea⟩ := cls_spec hm ha
  obtain ⟨lb, eb⟩ := cls_spec hm hb
  obtain ⟨lc, ec⟩ := cls_spec hm (Nat.Coprime.mul_left ha hb)
  have tab := (tables hm).2 ⟨_, la⟩ ⟨_, lb⟩
  apply ((tables hm).2 ⟨_, lc⟩ ⟨_, op_lt hm⟩).1
  change res q (cls q (a * b)) = res q (op q (cls q a) (cls q b))
  rw [ec, tab.2, ea, eb]
  exact Nat.mul_mod a b q

theorem cls_eq_iff {q n c : ℕ} (hm : SmallModAP.Good q) (hn : n.Coprime q) (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  obtain ⟨h1, h2⟩ := cls_spec hm hn
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have reduced : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (Nat.mod_lt _ qp)
  rw [reduced]
  exact ⟨fun eqn => eqn ▸ h2.symm, fun eqn => ((tables hm).2 ⟨_, h1⟩ ⟨_, hc⟩).1 (h2.trans eqn)⟩

theorem product_unit {q B k : ℕ} (hm : SmallModAP.Good q) (t : Tuple B k) : (product t).Coprime q := by
  unfold product
  exact Nat.Coprime.prod_left fun i _ =>
    ((t i).prop.2.pow_right 4).coprime_dvd_right (SmallModAP.modulus_dvd_wheel4 hm)

noncomputable def tuplePoly30 (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if cls q (product t) = c then X ^ index bin t else 0

theorem poly_coeff30 {q : ℕ} (hm : SmallModAP.Good q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) (hc : c < size q) :
    (tuplePoly30 q B bin k c).coeff i = count q B bin k (res q c) i := by
  rw [tuplePoly30, finsetSum_coeff, count_tuples]
  apply sum_congr rfl
  intro t _
  have h := cls_eq_iff hm (product_unit hm t) hc
  by_cases hc1 : cls q (product t) = c
  · rw [ite_eq_left hc1, coeff_X_pow]
    by_cases hi : i = index bin t
    · simp [hi, h.mp hc1]
    · simp [hi, Ne.symm hi]
  · rw [ite_eq_right hc1, coeff_zero]
    have h2 : ¬(index bin t = i ∧ Nat.mod (product t) q = Nat.mod (res q c) q) := fun p => hc1 (h.mpr p.2)
    rw [ite_eq_right h2]

theorem poly_add30 {q : ℕ} (hm : SmallModAP.Good q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < size q) :
    tuplePoly30 q B bin (a + b) c =
      ∑ d ∈ range (size q), tuplePoly30 q B bin a d * tuplePoly30 q B bin b (subClass q c d) := by
  unfold tuplePoly30
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if cls q (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls q (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  have prod_append : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have idx_append : index bin (Fin.append u v) = index bin u + index bin v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [prod_append, idx_append, cls_mul hm (product_unit hm u) (product_unit hm v), pow_add]
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  have key := op_iff hm hu hv hc
  rw [Finset.sum_eq_single (cls q (product u))]
  · rw [ite_eq_left rfl]
    by_cases h : op q (cls q (product u)) (cls q (product v)) = c
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hv' => h (key.mpr hv')), mul_zero]
  · intro d _ hne
    rw [ite_eq_right (Ne.symm hne), zero_mul]
  · intro hnot
    exact (hnot (mem_range.mpr hu)).elim

end SmallModAP.Group30

namespace SmallModAP.HistBank30
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve PrimePowerAP.TileEdges PrimePowerAP.HistTile PrimePowerAP.BinTransfer
open PrimePowerAP.AtomTuples PrimePowerAP.Edges

def startBinAt30 (q t : ℕ) := SmallModAP.baseBin q + 256 * t
noncomputable def e30 (q j : ℕ) := HistTile.e (SmallModAP.refMod q) j
noncomputable def hist30 (q a j : ℕ) := count q HistTile.bound (logBin (SmallModAP.rate q)) 1 a j

private theorem one_count30 (q B a j : ℕ) :
    count q B (logBin (SmallModAP.rate q)) 1 a j = ((Ico (ideal (SmallModAP.rate q) j) (ideal (SmallModAP.rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q)).card := by
  classical
  have char (m : ℕ) (hm : 0 < m) :
      logBin (SmallModAP.rate q) m = j ↔ m ∈ Ico (ideal (SmallModAP.rate q) j) (ideal (SmallModAP.rate q) (j + 1)) := by
    rw [mem_Ico, ideal_log hm, ← not_le, ideal_log hm]; omega
  rw [count_tuples]
  have fcard : (∑ t : Tuple B 1, if index (logBin (SmallModAP.rate q)) t = j ∧ Nat.mod (product t) q = Nat.mod a q then 1 else 0) =
      (univ.filter fun t : Tuple B 1 => index (logBin (SmallModAP.rate q)) t = j ∧ Nat.mod (product t) q = Nat.mod a q).card := by
    rw [card_filter]
  rw [fcard]
  apply card_bij (fun t _ => (t 0).val.val)
  · intro t ht
    obtain ⟨_, hidx, hmod⟩ := mem_filter.mp ht
    have hm1 := (t 0).prop.1
    have hmw := (t 0).prop.2
    have hmb : (t 0).val.val ≤ B := by have := (t 0).val.isLt; omega
    have hprod : product t = (t 0).val.val := by simp [product, value]
    have hbin : index (logBin (SmallModAP.rate q)) t = logBin (SmallModAP.rate q) (t 0).val.val := by simp [index, value]
    rw [hbin] at hidx; rw [hprod] at hmod
    exact mem_filter.mpr ⟨(char _ (by omega)).mp hidx, hm1, hmb, hmw, hmod⟩
  · intro t1 _ t2 _ heq
    funext i; fin_cases i
    exact Subtype.ext (Fin.ext heq)
  · intro m hm
    obtain ⟨inCell, hm1, hmb, hmw, hmc⟩ := mem_filter.mp hm
    let v : Atom B := ⟨⟨m, by omega⟩, hm1, hmw⟩
    have hvprod : product (fun _ : Fin 1 => v) = m := by simp [product, value, v]
    have hvbin : index (logBin (SmallModAP.rate q)) (fun _ : Fin 1 => v) = logBin (SmallModAP.rate q) m := by simp [index, value, v]
    exact ⟨fun _ => v, mem_filter.mpr ⟨mem_univ _, by rw [hvbin]; exact (char m (by omega)).mpr inCell, by rw [hvprod]; exact hmc⟩, rfl⟩

theorem hist30_eq {q a j : ℕ} (ha : a < q) (hj : 1 < ideal (SmallModAP.rate q) j) :
    hist30 q a j = countCell q (e30 q j) (e30 q (j + 1) - e30 q j) a := by
  classical
  rw [hist30, one_count30]
  symm
  have char (m : ℕ) : e30 q j < m ∧ m ≤ e30 q (j + 1) ↔
      ideal (SmallModAP.rate q) j ≤ m ∧ m < ideal (SmallModAP.rate q) (j + 1) ∧ 1 < m ∧ m ≤ HistTile.bound := by
    have := ideal_mono (SmallModAP.rate q) (Nat.le_succ j)
    unfold e30 HistTile.e SmallModAP.rate at *; change _ ↔ _; omega
  let T := (active (e30 q j) (e30 q (j + 1) - e30 q j)).filter (fun i => Nat.mod (e30 q j + i + 1) q = a)
  change T.card = _
  have dom (i : ℕ) : i ∈ T ↔ i < e30 q (j + 1) - e30 q j ∧
      (e30 q j + i + 1).Coprime LogShort.wheel ∧ Nat.mod (e30 q j + i + 1) q = a := by
    simp only [T, active, mem_filter, mem_range, and_assoc]
  have cod (m : ℕ) : m ∈ (Ico (ideal (SmallModAP.rate q) j) (ideal (SmallModAP.rate q) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ HistTile.bound ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = Nat.mod a q) ↔
      (e30 q j < m ∧ m ≤ e30 q (j + 1)) ∧ m.Coprime LogShort.wheel ∧ Nat.mod m q = a := by
    rw [char, small_mod ha]; simp only [mem_filter, mem_Ico, and_assoc]
  apply card_bij (fun i _ => e30 q j + i + 1)
  · intro i hi
    obtain ⟨h, c, r⟩ := (dom i).1 hi
    exact (cod _).2 ⟨⟨by omega, by omega⟩, c, r⟩
  · intro i _ k _ eqn; omega
  · intro m hm
    obtain ⟨⟨l, u⟩, c, r⟩ := (cod m).1 hm
    have eqn : e30 q j + (m - (e30 q j + 1)) + 1 = m := by omega
    refine ⟨m - (e30 q j + 1), (dom _).2 ⟨by omega, ?_, ?_⟩, eqn⟩ <;> rwa [eqn]

def gapCap : ℕ → ℕ
  | 9 => 1910
  | 25 => 3820
  | 49 => 7640
  | _ => 1910

private theorem unit_bound30 {q : ℕ} (hm : SmallModAP.Good q) :
    Real.exp (1 / ((SmallModAP.rate q : ℕ) : ℝ)) ≤ 1 + (gapCap (SmallModAP.refMod q) : ℝ) / HistTile.bound := by
  have u := (SmallModAP.seed_ok hm).2
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [SmallModAP.rate, SmallModAP.seed, SmallModAP.refMod, gapCap, Mesh.rate, Mesh.seed,
      unit, seed131072, seed262144, seed524288, scale, HistTile.bound] at u ⊢ <;> linarith only [u]

theorem gap30 {q : ℕ} (hm : SmallModAP.Good q) (j : ℕ) :
    e30 q (j + 1) - e30 q j ≤ gapCap (SmallModAP.refMod q) := by
  by_cases cap : ideal (SmallModAP.rate q) j ≤ HistTile.bound
  · let l := ideal (SmallModAP.rate q) j
    have lr : (l : ℝ) ≤ (HistTile.bound : ℝ) := by exact_mod_cast cap
    have lp : 0 < l := Nat.ceil_pos.mpr (Real.exp_pos _)
    have near : ideal (SmallModAP.rate q) (j + 1) ≤ l + gapCap (SmallModAP.refMod q) := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      have first : Real.exp ((j : ℝ) / (SmallModAP.rate q : ℕ)) ≤ (l : ℝ) := Nat.le_ceil _
      have ev := mul_le_mul first (unit_bound30 hm) (Real.exp_pos _).le (Nat.cast_nonneg l)
      have h := mul_le_mul_of_nonneg_right lr
        (show (0 : ℝ) ≤ (gapCap (SmallModAP.refMod q) : ℝ) / HistTile.bound by positivity)
      push_cast
      dsimp [HistTile.bound] at h ev
      linarith only [h, ev]
    change min HistTile.bound (ideal (SmallModAP.rate q) (j + 1) - 1) - min HistTile.bound (l - 1) ≤ _
    omega
  · unfold e30 HistTile.e SmallModAP.rate at *; change min HistTile.bound _ - min HistTile.bound _ ≤ _; omega

abbrev DirectMod (q : ℕ) := q = 12 ∨ q = 16 ∨ q = 19 ∨ q = 20 ∨ q = 23 ∨ q = 24 ∨ q = 28 ∨ q = 29

theorem direct_good {q : ℕ} (hd : DirectMod q) : SmallModAP.Good q := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem gap30_direct {q : ℕ} (hd : DirectMod q) (j : ℕ) : e30 q (j + 1) - e30 q j ≤ 250 * q := by
  have h1 := gap30 (direct_good hd) j
  have h2 : gapCap (SmallModAP.refMod q) ≤ 250 * q := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

theorem edge_gt_one30 {q j : ℕ} (hm : SmallModAP.Good q) (h : SmallModAP.baseBin q ≤ j) :
    1 < ideal (SmallModAP.rate q) j := by
  have first : 0 < SmallModAP.baseBin q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_contra! le
  have x := (ideal_log (by decide : 0 < 1)).1 le
  have z : logBin (SmallModAP.rate q) 1 = 0 := by simp [logBin]
  omega

theorem fits_bytes30_direct {q j : ℕ} (hd : DirectMod q) (left : SmallModAP.baseBin q ≤ j) :
    Fits 8 q (fun a => hist30 q a j) := by
  have qp : 0 < q := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro a ha
  change hist30 q a j < 2 ^ 8
  rw [hist30_eq ha (edge_gt_one30 (direct_good hd) left)]
  exact (count_cap qp (gap30_direct hd j) _ _).trans_lt (by decide)

theorem hist30_le_gap {q a j : ℕ} (hm : SmallModAP.Good q) (ha : a < q) (left : SmallModAP.baseBin q ≤ j) :
    hist30 q a j < 2 ^ 16 := by
  rw [hist30_eq ha (edge_gt_one30 hm left)]
  have hle : countCell q (e30 q j) (e30 q (j + 1) - e30 q j) a ≤ e30 q (j + 1) - e30 q j := by
    unfold countCell active
    calc ((range (e30 q (j + 1) - e30 q j)).filter _ |>.filter _).card
        ≤ (range (e30 q (j + 1) - e30 q j)).card :=
          (card_filter_le _ _).trans (card_filter_le _ _)
      _ = e30 q (j + 1) - e30 q j := card_range _
  have hg := gap30 hm j
  have hcap : gapCap (SmallModAP.refMod q) < 2 ^ 16 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

theorem past_cap30 {q a j : ℕ} (hm : SmallModAP.Good q) (ha : a < q) (h : SmallModAP.capBin q < j) :
    hist30 q a j = 0 := by
  have c := (SmallModAP.pin_constants hm).2.1
  have n : HistTile.bound < ideal (SmallModAP.rate q) j := by
    by_contra! bad
    have v := (ideal_log (by decide : 0 < HistTile.bound)).1 bad
    change j ≤ logBin (SmallModAP.rate q) 1000000000 at v
    omega
  have m : ideal (SmallModAP.rate q) j ≤ ideal (SmallModAP.rate q) (j + 1) := ideal_mono _ (Nat.le_succ j)
  have hi : 1 < ideal (SmallModAP.rate q) j := (by decide : 1 ≤ HistTile.bound).trans_lt n
  rw [hist30_eq ha hi]
  have e1 : e30 q j = HistTile.bound := by
    unfold e30 HistTile.e SmallModAP.rate at *; exact min_eq_left (by omega)
  have e2' : e30 q (j + 1) = HistTile.bound := by
    unfold e30 HistTile.e SmallModAP.rate at *
    exact min_eq_left (show HistTile.bound ≤ ideal (Mesh.rate (SmallModAP.refMod q)) (j + 1) - 1 by omega)
  simp [e1, e2', countCell, active]

theorem hist30_sum_divisor {q Q a j : ℕ} (hq : 0 < q) (ha : a < q) (hdiv : q ∣ Q)
    (hQ : 0 < Q) :
    count q HistTile.bound (logBin (SmallModAP.rate q)) 1 a j =
      ∑ k ∈ range (Q / q), count Q HistTile.bound (logBin (SmallModAP.rate q)) 1 (a + k * q) j := by
  classical
  simp only [count_tuples, card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  have hmul : Q / q * q = Q := Nat.div_mul_cancel hdiv
  by_cases hidx : index (logBin (SmallModAP.rate q)) t = j
  · simp only [hidx, true_and]
    by_cases hmod : Nat.mod (product t) q = Nat.mod a q
    · rw [ite_eq_left hmod]
      have hma : product t % q = a := hmod.trans (Nat.mod_eq_of_lt ha)
      let k0 := (product t % Q) / q
      have hk0 : k0 < Q / q := by
        have hlt : product t % Q < Q := Nat.mod_lt _ hQ
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [hmul])
      have hrep : a + k0 * q = product t % Q := by
        have h1 : (product t % Q) % q = a := (Nat.mod_mod_of_dvd _ hdiv).trans hma
        have h2 := Nat.div_add_mod (product t % Q) q
        rw [h1] at h2
        dsimp [k0]; linarith
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left]
        change product t % Q = (a + k0 * q) % Q
        rw [hrep, Nat.mod_eq_of_lt (Nat.mod_lt _ hQ)]
      · intro k hk hne
        rw [ite_eq_right]
        intro heq
        have hklt : a + k * q < Q := by
          have hk' : k + 1 ≤ Q / q := mem_range.mp hk
          have : (k + 1) * q ≤ Q / q * q := Nat.mul_le_mul_right q hk'
          nlinarith
        change product t % Q = (a + k * q) % Q at heq
        rw [Nat.mod_eq_of_lt hklt, ← hrep] at heq
        have : k0 * q = k * q := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right hq this).symm
      · intro hnot; exact (hnot (mem_range.mpr hk0)).elim
    · rw [ite_eq_right hmod]
      symm; apply Finset.sum_eq_zero
      intro k hk
      rw [ite_eq_right]
      intro heq
      have hklt : a + k * q < Q := by
        have hk' : k + 1 ≤ Q / q := mem_range.mp hk
        have : (k + 1) * q ≤ Q / q * q := Nat.mul_le_mul_right q hk'
        nlinarith
      change product t % Q = (a + k * q) % Q at heq
      rw [Nat.mod_eq_of_lt hklt] at heq
      have h1 : product t % q = (a + k * q) % q := by
        rw [← Nat.mod_mod_of_dvd (product t) hdiv, heq]
      rw [Nat.add_mul_mod_self_right] at h1
      exact hmod h1
  · simp [hidx]

structure Block30 (q d t : ℕ) where
  data : ℕ → ℕ → ℕ
  correct : ∀ w, 8 ≤ w → w ≤ 8 * q → ∀ a < q, data w a =
    packed w (256 * 2 ^ d) (fun i => hist30 q a (startBinAt30 q t + i))

def join30 {q d t : ℕ} (l : Block30 q d t) (r : Block30 q d (t + 2 ^ d)) : Block30 q (d + 1) t where
  data w a := l.data w a + (r.data w a <<< (w * (256 * 2 ^ d)))
  correct w h1 h2 a ha := by
    rw [l.correct _ h1 h2 _ ha, r.correct _ h1 h2 _ ha]
    have len : 256 * 2 ^ (d + 1) = 256 * 2 ^ d + 256 * 2 ^ d := by ring
    have idx (i : ℕ) : startBinAt30 q (t + 2 ^ d) + i = startBinAt30 q t + (256 * 2 ^ d + i) := by
      unfold startBinAt30; ring
    simp only [idx, len, Nat.shiftLeft_eq]
    rw [pow_mul 2 w (256 * 2 ^ d), Nat.mul_comm _ ((2 ^ w) ^ (256 * 2 ^ d))]
    exact (Packing.split (2 ^ w) (256 * 2 ^ d) (256 * 2 ^ d) _).symm

noncomputable def empty30 {q d t : ℕ} (hm : SmallModAP.Good q) (late : SmallModAP.capBin q < startBinAt30 q t) :
    Block30 q d t where
  data _ _ := 0
  correct w _ _ a ha := by
    symm
    apply sum_eq_zero
    intro i _
    change hist30 q a (startBinAt30 q t + i) * (2 ^ w) ^ i = 0
    rw [past_cap30 hm ha (by omega), zero_mul]

end SmallModAP.HistBank30

namespace SmallModAP.PackedPower30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.AtomTuples PrimePowerAP.HistTile PrimePowerAP.PackedPower
open SmallModAP.Group30 SmallModAP.HistBank30

noncomputable def bin30 (q n : ℕ) := PackedPower.bin (SmallModAP.refMod q) n
noncomputable def CP30 (q k c : ℕ) := tuplePoly30 q HistTile.bound (bin30 q) k c
noncomputable def SP30 (q k : ℕ) := PackedPower.SP (SmallModAP.refMod q) k

theorem shifted30 {q B k : ℕ} (hm : SmallModAP.Good q) (t : Tuple B k) :
    index (logBin (SmallModAP.rate q)) t = k * SmallModAP.baseBin q + index (bin30 q) t :=
  PackedPower.shifted (SmallModAP.refGood hm) t

private theorem coeff_shift30 {q B k a : ℕ} (hm : SmallModAP.Good q) (i : ℕ) :
    count q B (bin30 q) k a i = count q B (logBin (SmallModAP.rate q)) k a (k * SmallModAP.baseBin q + i) := by
  simp only [count_tuples]
  apply sum_congr rfl
  intro t _
  have hs := shifted30 hm t
  by_cases h : index (bin30 q) t = i ∧ Nat.mod (product t) q = Nat.mod a q
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun p => h ⟨by omega, p.2⟩)]

theorem fine_coeff30 {q k c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) (i : ℕ) :
    (CP30 q k c).coeff i = count q HistTile.bound (logBin (SmallModAP.rate q)) k (res q c) (k * SmallModAP.baseBin q + i) := by
  rw [CP30, poly_coeff30 hm _ _ k c i hc, coeff_shift30 hm i]

theorem fine_zero30 {q B k a i : ℕ} (hm : SmallModAP.Good q) (hi : i < k * SmallModAP.baseBin q) :
    count q B (logBin (SmallModAP.rate q)) k a i = 0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  have hs := shifted30 hm t
  rw [ite_eq_right (fun p => by omega)]

theorem base_vanish30 {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) {i : ℕ} (hi : SmallModAP.baseLength q ≤ i) :
    (CP30 q 1 c).coeff i = 0 := by
  rw [fine_coeff30 hm hc i, one_mul]
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr : res q c < q := Nat.mod_lt _ qp
  exact past_cap30 hm hr (by unfold SmallModAP.baseLength at hi; omega)

theorem scalar_eq_classes30 {q : ℕ} (hm : SmallModAP.Good q) (k : ℕ) :
    SP30 q k = ∑ c ∈ range (size q), CP30 q k c := by
  unfold SP30 PackedPower.SP CP30 tuplePoly30
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  have hlt := (cls_spec hm (product_unit hm t)).1
  rw [Finset.sum_eq_single (cls q (product t))]
  · rw [ite_eq_left rfl]; rfl
  · intro c _ hne; exact ite_eq_right (Ne.symm hne)
  · intro hnot; exact (hnot (mem_range.mpr hlt)).elim

theorem class_le_scalar30 {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) (k i : ℕ) :
    (CP30 q k c).coeff i ≤ (SP30 q k).coeff i := by
  rw [scalar_eq_classes30 hm k, finsetSum_coeff]
  exact single_le_sum (f := fun b => (CP30 q k b).coeff i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)

theorem byte_fit30 {q c : ℕ} (hq : SmallModAP.Good q) (hc : c < size q) (i : ℕ) :
    (CP30 q 1 c).coeff i < 2 ^ 16 := by
  rw [fine_coeff30 hq hc i, one_mul]
  have qp : 0 < q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hist30_le_gap hq (Nat.mod_lt _ qp) (Nat.le_add_right _ _)

end SmallModAP.PackedPower30

namespace SmallModAP.ScalarLayers30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open SmallModAP.Group30 SmallModAP.HistBank30 SmallModAP.PackedPower30

structure Input30 (q : ℕ) where
  data : ℕ → ℕ → ℕ
  sound : ∀ w, 16 ≤ w → w ≤ 26 → ∀ c < size q, data w c = (CP30 q 1 c).eval (2 ^ w)

private theorem good_pos {q : ℕ} (hm : SmallModAP.Good q) : 0 < q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

noncomputable def of_block30 {q d : ℕ} (hm : SmallModAP.Good q) (r : Block30 q d 0)
    (length : SmallModAP.baseLength q ≤ 256 * 2 ^ d)
    (hwq : 26 ≤ 8 * q) : Input30 q where
  data w c := r.data w (res q c)
  sound w lo hi c hc := by
    have qp : 0 < q := good_pos hm
    have qa : res q c < q := Nat.mod_lt _ qp
    have hw8 : 8 ≤ w := by omega
    rw [r.correct _ hw8 (hi.trans hwq) _ qa,
      eval_of_vanish _ _ _ (fun i h => base_vanish30 hm hc (length.trans h))]
    apply pack_congr
    intro i _
    rw [startBinAt30, Nat.mul_zero, Nat.add_zero, hist30, fine_coeff30 (k := 1) hm hc i, one_mul]

noncomputable def of_divisor30 {q Q d : ℕ} (hm : SmallModAP.Good q)
    (hdiv : q ∣ Q) (hQ : 0 < Q)
    (rData : ℕ → ℕ → ℕ)
    (rCorrect : ∀ w, 16 ≤ w → w ≤ 26 → ∀ A < Q,
      rData w A = packed w (256 * 2 ^ d) (fun i =>
        PrimePowerAP.BinTransfer.count Q HistTile.bound (BinTransfer.logBin (SmallModAP.rate q)) 1 A (SmallModAP.baseBin q + i)))
    (length : SmallModAP.baseLength q ≤ 256 * 2 ^ d) : Input30 q where
  data w c := ∑ k ∈ range (Q / q), rData w (res q c + k * q)
  sound w lo hi c hc := by
    have qp : 0 < q := good_pos hm
    have qa : res q c < q := Nat.mod_lt _ qp
    have hmul : Q / q * q = Q := Nat.div_mul_cancel hdiv
    have hterms : ∀ k ∈ range (Q / q),
        rData w (res q c + k * q) =
          packed w (256 * 2 ^ d) (fun i =>
            PrimePowerAP.BinTransfer.count Q HistTile.bound (BinTransfer.logBin (SmallModAP.rate q)) 1 (res q c + k * q) (SmallModAP.baseBin q + i)) := by
      intro k hk
      have hklt : res q c + k * q < Q := by
        have hk' : k + 1 ≤ Q / q := mem_range.mp hk
        have : (k + 1) * q ≤ Q / q * q := Nat.mul_le_mul_right q hk'
        nlinarith
      exact rCorrect w lo hi _ hklt
    rw [Finset.sum_congr rfl hterms, eval_of_vanish _ _ _ (fun i h => base_vanish30 hm hc (length.trans h))]
    simp only [packed, word, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← hist30_sum_divisor qp qa hdiv hQ]
    rw [fine_coeff30 (k := 1) hm hc i, one_mul]

structure Scalar30 (q k : ℕ) where
  data : ℕ
  correct : Exact 64 (SmallModAP.span q k) (SP30 q k) data
  fits : Fits (SmallModAP.width q) (SmallModAP.span q k) (SP30 q k).coeff

theorem span30_le {q a b : ℕ} (h : a ≤ b) : SmallModAP.span q b ≤ SmallModAP.span q a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

noncomputable def trimScalar30 {q q0 k : ℕ} (href : SmallModAP.refMod q = SmallModAP.refMod q0)
    (hcc : SmallModAP.cellCount q ≤ SmallModAP.cellCount q0) (s : Scalar30 q0 k) : Scalar30 q k where
  data := trim 64 (SmallModAP.span q k) s.data
  correct := by
    have hsp : SmallModAP.span q k ≤ SmallModAP.span q0 k := by
      unfold SmallModAP.span SmallModAP.nodeBin SmallModAP.startBin SmallModAP.baseBin
      rw [href]; exact Nat.sub_le_sub_right (by omega) _
    have hSP : SP30 q k = SP30 q0 k := by unfold SP30; rw [href]
    rw [hSP]
    have h := ScalarLayers.smaller s.correct hsp
    change trim 64 (SmallModAP.span q k) s.data = Nat.mod _ ((2 ^ 64) ^ (SmallModAP.span q k))
    rw [trim_eq] at h ⊢
    exact (Nat.mod_mod ..).symm.trans h
  fits i hi := by
    have hsp : SmallModAP.span q k ≤ SmallModAP.span q0 k := by
      unfold SmallModAP.span SmallModAP.nodeBin SmallModAP.startBin SmallModAP.baseBin
      rw [href]; exact Nat.sub_le_sub_right (by omega) _
    have hSP : SP30 q k = SP30 q0 k := by unfold SP30; rw [href]
    have hw : SmallModAP.width q = SmallModAP.width q0 := by unfold SmallModAP.width; rw [href]
    rw [hSP, hw]
    exact s.fits i (hi.trans_le hsp)

end SmallModAP.ScalarLayers30

namespace SmallModAP.ClassProduct30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ScalarLayers30

structure Rows30 (q k : ℕ) where
  data : ℕ → ℕ
  correct : ∀ c < size q, Exact (SmallModAP.width q) (SmallModAP.span q k) (CP30 q k c) (data c)

theorem first_exact30 {q c : ℕ} (hq : SmallModAP.Good q) (first : Rows30 q 1) (hc : c < size q) :
    first.data c = (CP30 q 1 c).eval (2 ^ (SmallModAP.width q)) := by
  have width16 : 16 ≤ SmallModAP.width q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have cap : SmallModAP.baseLength q ≤ SmallModAP.span q 1 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have bound : (CP30 q 1 c).eval (2 ^ (SmallModAP.width q)) < (2 ^ (SmallModAP.width q)) ^ (SmallModAP.span q 1) := by
    rw [eval_of_vanish _ _ (SmallModAP.span q 1) (fun i hi => base_vanish30 hq hc (cap.trans hi))]
    exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
      (byte_fit30 hq hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width16))
  exact (first.correct c hc).trans (Nat.mod_eq_of_lt bound)

noncomputable def startRows30 {q : ℕ} (hm : SmallModAP.Good q) (B : Input30 q)
    (v : ℕ → ℕ) (hv : ∀ c < size q, v c = B.data (SmallModAP.width q) c) : Rows30 q 1 where
  data := v
  correct c hc := by
    have wb : 16 ≤ SmallModAP.width q ∧ SmallModAP.width q ≤ 26 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have cap : SmallModAP.baseLength q ≤ SmallModAP.span q 1 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have bound : (CP30 q 1 c).eval (2 ^ (SmallModAP.width q)) < (2 ^ (SmallModAP.width q)) ^ (SmallModAP.span q 1) := by
      rw [eval_of_vanish _ _ (SmallModAP.span q 1) (fun i hi => base_vanish30 hm hc (cap.trans hi))]
      exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
        (byte_fit30 hm hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) wb.1))
    rw [hv c hc, B.sound _ wb.1 wb.2 _ hc]
    exact (Nat.mod_eq_of_lt bound).symm

theorem lanes30 {q k c : ℕ} (hm : SmallModAP.Good q) (rows : Rows30 q k) (scalar : Scalar30 q k)
    (hc : c < size q) : rows.data c = packed (SmallModAP.width q) (SmallModAP.span q k) (CP30 q k c).coeff :=
  exact_pack (rows.correct c hc) (fun i hi => (class_le_scalar30 hm hc k i).trans_lt (scalar.fits i hi))

end SmallModAP.ClassProduct30

namespace SmallModAP.NodeMoments30
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.BinTransfer PrimePowerAP.HistTile
open PrimePowerAP.AtomTuples
open SmallModAP.Group30 SmallModAP.PackedPower30 SmallModAP.ScalarLayers30 SmallModAP.ClassProduct30

def cut030 (q k : ℕ) (upper : Bool) := SmallModAP.startBin q + 1 - (k * SmallModAP.baseBin q + delta upper k)
def offset30 (q k : ℕ) (upper : Bool) := k * SmallModAP.baseBin q + beta upper k

def momentWord30 {q k : ℕ} (rows : Rows30 q k) (c : ℕ) (upper : Bool) :=
  sampleWord (SmallModAP.width q) (SmallModAP.gridDepth q) (SmallModAP.cellCount q)
    (cut030 q k upper) (offset30 q k upper) (rows.data c)

theorem dimensions30 {q k : ℕ} (hm : SmallModAP.Good q) (hk : k ≤ 7) (upper : Bool) :
    24 ≤ SmallModAP.width q ∧ SmallModAP.width q ≤ 26 ∧ offset30 q k upper ≤ 2 ^ 25 ∧
    SmallModAP.span q k ≤ 2 ^ 24 ∧ cut030 q k upper + 4 * SmallModAP.cellCount q ≤ SmallModAP.span q k ∧
    SmallModAP.cellCount q ≤ 2 ^ (SmallModAP.gridDepth q) ∧
    k * SmallModAP.baseBin q + k ≤ SmallModAP.startBin q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases upper <;> interval_cases k <;> decide

private theorem shifted_sum30 {q k c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) (n d : ℕ)
    (h : k * SmallModAP.baseBin q ≤ n) :
    (∑ i ∈ range n, (i + d) * count q HistTile.bound (logBin (SmallModAP.rate q)) k (res q c) i) =
      moment (k * SmallModAP.baseBin q + d) (CP30 q k c).coeff (n - k * SmallModAP.baseBin q) := by
  let b := k * SmallModAP.baseBin q
  have z : (∑ i ∈ range b, (i + d) * count q HistTile.bound (logBin (SmallModAP.rate q)) k (res q c) i) = 0 :=
    sum_eq_zero fun i hi => by rw [fine_zero30 hm (mem_range.mp hi), mul_zero]
  conv_lhs => rw [show n = b + (n - b) by dsimp [b]; omega, sum_range_add, z, zero_add]
  apply sum_congr rfl
  intro i _
  dsimp only [b]
  rw [fine_coeff30 hm hc i]
  ring

noncomputable def natRow30 (q k a j : ℕ) (upper : Bool) :=
  ∑ i ∈ range (j + 1 - delta upper k),
    (i + beta upper k) * count q HistTile.bound (logBin (SmallModAP.rate q)) k a i

theorem row_spec30 {q k c : ℕ} (hm : SmallModAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (i : ℕ) (upper : Bool) :
    moment (offset30 q k upper) (CP30 q k c).coeff (cut030 q k upper + 4 * i) =
      natRow30 q k (res q c) (SmallModAP.nodeBin q i) upper := by
  obtain ⟨_, _, _, _, _, _, h⟩ := dimensions30 hm hk upper
  have sub : delta upper k ≤ k := by cases upper <;> simp [delta]
  have enough : k * SmallModAP.baseBin q ≤ SmallModAP.nodeBin q i + 1 - delta upper k := by
    dsimp [SmallModAP.nodeBin]; omega
  rw [natRow30, shifted_sum30 hm hc _ _ enough]
  have e : cut030 q k upper + 4 * i = SmallModAP.nodeBin q i + 1 - delta upper k - k * SmallModAP.baseBin q := by
    unfold cut030 SmallModAP.nodeBin; omega
  rw [e]; rfl

theorem momentWord30_eq {q k c : ℕ} (hm : SmallModAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (rows : Rows30 q k) (scalar : Scalar30 q k) (upper : Bool) :
    momentWord30 rows c upper = packed (4 * SmallModAP.width q) (SmallModAP.cellCount q + 1)
      (fun i => natRow30 q k (res q c) (SmallModAP.nodeBin q i) upper) := by
  obtain ⟨fw, wf, ol, cap, lim, sz, _⟩ := dimensions30 hm hk upper
  have fit := fun i (hi : i < SmallModAP.span q k) =>
    (class_le_scalar30 hm hc k i).trans_lt (scalar.fits i hi)
  rw [momentWord30, lanes30 hm rows scalar hc, samples_eq fw wf ol lim cap sz _ fit]
  exact pack_congr _ _ fun i _ => row_spec30 hm hk hc i upper

theorem natRow30_bound {q k c i : ℕ} (hm : SmallModAP.Good q) (hk : k ≤ 7) (hc : c < size q)
    (hi : i ≤ SmallModAP.cellCount q) (scalar : Scalar30 q k) (upper : Bool) :
    natRow30 q k (res q c) (SmallModAP.nodeBin q i) upper ≤ rowCap := by
  obtain ⟨_, wf, ol, cap, lim, _, _⟩ := dimensions30 hm hk upper
  rw [← row_spec30 hm hk hc]
  exact moment_bound _ wf (fun j hj => (class_le_scalar30 hm hc k j).trans_lt (scalar.fits j hj))
    ol (by omega) cap

theorem natRow30_lo {q k a j : ℕ} (h : k ≤ j) :
    ((natRow30 q k a j false : ℕ) : ℤ) = (ShortInt.row (SmallModAP.rate q) q HistTile.bound k a j).lo := by
  have eqn : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  simp only [natRow30, delta, beta, Bool.false_eq_true, ite_false, Nat.add_zero, ShortInt.row, eqn]

theorem natRow30_hi (q k a j : ℕ) :
    ((natRow30 q k a j true : ℕ) : ℤ) = (ShortInt.row (SmallModAP.rate q) q HistTile.bound k a j).hi := by
  simp only [natRow30, delta, beta, ite_true, Nat.sub_zero, ShortInt.row]

end SmallModAP.NodeMoments30

namespace SmallModAP.SignedRows30
open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.SignedRows
open PrimePowerAP.NodeMoments PrimePowerAP.HistTile
open SmallModAP.Group30 SmallModAP.ScalarLayers30 SmallModAP.ClassProduct30 SmallModAP.NodeMoments30

structure Family30 (q : ℕ) where
  rows : (m : Fin 7) → Rows30 q (m.val + 1)
  scalar : (m : Fin 7) → Scalar30 q (m.val + 1)

def aggregate30 {q : ℕ} (F : Family30 q) (c : ℕ) (upper minus : Bool) :=
  part minus (fun m => momentWord30 (F.rows m) c (upper.xor minus))

noncomputable def atNode30 (q a i : ℕ) (upper minus : Bool) :=
  part minus fun m => natRow30 q (m.val + 1) a (SmallModAP.nodeBin q i) (upper.xor minus)

theorem aggregate30_eq {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q)
    (F : Family30 q) (upper minus : Bool) : aggregate30 F c upper minus =
    packed (4 * SmallModAP.width q) (SmallModAP.cellCount q + 1)
      (fun i => atNode30 q (res q c) i upper minus) := by
  have eqn (m : Fin 7) := momentWord30_eq hm (by omega : m.val + 1 ≤ 7) hc (F.rows m) (F.scalar m) (upper.xor minus)
  unfold aggregate30
  simp_rw [eqn]
  cases minus <;> simp only [part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    scale_pack, pack_add, atNode30]

theorem atNode30_le {q c i : ℕ} (hm : SmallModAP.Good q) (hc : c < size q) (hi : i ≤ SmallModAP.cellCount q)
    (F : Family30 q) (upper minus : Bool) : atNode30 q (res q c) i upper minus ≤ 1408 * rowCap := by
  have each (m : Fin 7) := natRow30_bound hm (by omega : m.val + 1 ≤ 7) hc hi (F.scalar m) (upper.xor minus)
  cases minus <;> simp only [atNode30, part, ite_true, ite_false, Bool.false_eq_true, positive, negative] <;>
    have a := each 0 <;> have b := each 1 <;> have c := each 2 <;> have d := each 3 <;>
    have e := each 4 <;> have f := each 5 <;> have g := each 6 <;> omega

private theorem expand30 (v : ℕ → Boxes.Box) :
    let b := Boxes.sum (Finset.range 7) (fun m => Boxes.times (ShortInt.coeff m) (v (m + 1)))
    b.lo = 840 * (v 1).lo + 280 * (v 3).lo + 168 * (v 5).lo + 120 * (v 7).lo -
      (420 * (v 2).hi + 210 * (v 4).hi + 140 * (v 6).hi) ∧
    b.hi = 840 * (v 1).hi + 280 * (v 3).hi + 168 * (v 5).hi + 120 * (v 7).hi -
      (420 * (v 2).lo + 210 * (v 4).lo + 140 * (v 6).lo) := by
  norm_num [Boxes.sum, Finset.sum_range_succ, ShortInt.coeff, Boxes.times] <;> constructor <;> ring

theorem signed30 {q : ℕ} (hm : SmallModAP.Good q) (a i : ℕ) (u : Bool) :
    (atNode30 q a i u false : ℤ) - (atNode30 q a i u true : ℤ) =
    (if u then (ShortInt.shortBox (SmallModAP.rate q) q HistTile.bound a (SmallModAP.nodeBin q i)).hi
      else (ShortInt.shortBox (SmallModAP.rate q) q HistTile.bound a (SmallModAP.nodeBin q i)).lo) := by
  have big : 7 ≤ SmallModAP.nodeBin q i := by
    have h : 7 ≤ SmallModAP.startBin q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold SmallModAP.nodeBin; omega
  have low (m : Fin 7) := natRow30_lo (q := q) (a := a) (j := SmallModAP.nodeBin q i) (k := m.val + 1) (by omega)
  have up (m : Fin 7) := natRow30_hi q (m.val + 1) a (SmallModAP.nodeBin q i)
  have eqn := expand30 (ShortInt.row (SmallModAP.rate q) q HistTile.bound · a (SmallModAP.nodeBin q i))
  cases u <;> simp only [atNode30, part, ite_false, ite_true, Bool.false_eq_true, positive, negative,
    Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up] <;>
    first | exact eqn.1.symm | exact eqn.2.symm

end SmallModAP.SignedRows30

