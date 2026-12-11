import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraCyclo

namespace SmallModAP.FactorCyclo30
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.ClassProduct PrimePowerAP.ComponentCyclo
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
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem period30_pos {q : ℕ} (hq : SmallModAP.Good q) (k : ℕ) : 0 < period30 q k :=
  Nat.mul_pos (size_pos hq) (Nat.two_pow_pos _)

noncomputable def initialWord30 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :=
  let A := table30 hq p1 p2 hp1 hp2 hd
  let pos := IntegerMixer.sumWords (fun c => (A.coord r c).toNat) first.data (Group30.size q) 0
  let neg := IntegerMixer.sumWords (fun c => (-(A.coord r c)).toNat) first.data (Group30.size q) 0
  TraceMachine.difference (Group30.size q) (bits30 q 1) pos neg

theorem initialWord30_eq {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :
    initialWord30 hq p1 p2 hp1 hp2 hd first r =
      FactorMixer.normalized (period30 q 1) (evaluation30 (table30 hq p1 p2 hp1 hp2 hd) 1 r) := by
  let z := (2 ^ (SmallModAP.width q) : ℕ)
  have base (c : ℕ) (hc : c < Group30.size q) :
      (first.data c : ℤ) = ((CP30 q 1 c).map (Nat.castRingHom ℤ)).eval (z : ℤ) := by
    rw [first_exact30 hq first hc]
    change (Nat.castRingHom ℤ) ((CP30 q 1 c).eval z) =
      ((CP30 q 1 c).map (Nat.castRingHom ℤ)).eval ((Nat.castRingHom ℤ) z)
    exact (Polynomial.eval_map_apply (p := CP30 q 1 c) (f := Nat.castRingHom ℤ) z).symm
  unfold initialWord30
  rw [TraceIdentities.difference_eq (size_pos hq)]
  change FactorMixer.normalized (period30 q 1) _ = _
  apply congrArg (FactorMixer.normalized (period30 q 1))
  rw [IntegerMixer.sumWords_eq, IntegerMixer.sumWords_eq, Nat.add_zero, Nat.add_zero,
    evaluation30, signedPoly30_forward hq]
  simp only [ClassProduct.weighted, Nat.cast_sum, Nat.cast_mul, ← sum_sub_distrib,
    eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply sum_congr rfl; intro c hc
  rw [← sub_mul, base c (mem_range.mp hc)]
  have signed (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega
  rw [signed]

private theorem reduced_valid30 {q d a k : ℕ} {p1 p2 : Bool} {A : Table30 q p1 p2 d} (x : Layer30 A a) (ha : a ≤ k)
    (j : ℕ) (hj : j < d.totient) :
    (FactorBasis.extend x.data j : ℤ) ≡ evaluation30 A a j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q a := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le ha)
  have div : period30 q k ∣ period30 q a := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  unfold FactorBasis.extend
  rw [dite_eq_left hj]
  exact (x.valid ⟨j, hj⟩).of_dvd (by exact_mod_cast div)

theorem eval30_add {q d r : ℕ} {p1 p2 : Bool} (hq : SmallModAP.Good q) (A : Table30 q p1 p2 d) (hr : r < d.totient) (a b : ℕ) :
    IntegerMixer.coordinate d.totient (baseCoord d) r (evaluation30 A a) (evaluation30 A b) =
      evaluation30 A (a + b) r := by
  unfold IntegerMixer.coordinate evaluation30
  rw [signedPoly30_add hq A hr a b]
  simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

def packFinAux (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : (k : ℕ) → k ≤ h → ℕ
  | 0, _ => 0
  | k + 1, hk => packFinAux s f k (by omega) + (f ⟨k, hk⟩ <<< (s * k))

def packFin (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : ℕ := packFinAux s f h (le_refl h)
def unpackFin (s r w : ℕ) : ℕ := (w >>> (s * r)) &&& ((1 <<< s) - 1)

theorem packFinAux_eq (s : ℕ) {h : ℕ} (f : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) :
    packFinAux s f k hk = packed s k (fun i => if hi : i < h then f ⟨i, hi⟩ else 0) := by
  induction k with
  | zero => simp [packFinAux, packed, word]
  | succ k ih =>
    rw [packFinAux, ih (by omega)]
    simp only [packed, word, Finset.sum_range_succ, dite_eq_left (by omega : k < h), Nat.shiftLeft_eq, pow_mul]

theorem unpackFin_packFin {s h : ℕ} (f : Fin h → ℕ)
    (hfit : ∀ r : Fin h, f r < 2 ^ s) (r : Fin h) :
    unpackFin s r.val (packFin s f) = f r := by
  rw [packFin, packFinAux_eq]
  have hf : ∀ i < h, (if hi : i < h then f ⟨i, hi⟩ else 0) < 2 ^ s := by
    intro i hi; simp only [dite_eq_left hi]; exact hfit ⟨i, hi⟩
  have h1 := Packing.lane_word s h _ hf r.isLt
  simp only [dite_eq_left r.isLt] at h1
  unfold unpackFin
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h1

private theorem collect_read {f : ℕ → ℕ} {h : ℕ} {α : Type} (next : (ℕ → ℕ) → α) :
    IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) h [] =
      next (fun i => if i < h then f i else 0) := by
  have hcoll (k : ℕ) (acc : List ℕ) :
      IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) k acc =
        next (IntegerMachine.read ((List.range k).map f ++ acc)) := by
    induction k generalizing acc with
    | zero => rfl
    | succ k ih =>
      rw [IntegerMachine.collect, IntegerMachine.force_eq, ih]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]
  rw [hcoll, List.append_nil]
  congr 1; funext i
  unfold IntegerMachine.read
  by_cases hi : i < h
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hi]

private theorem init_valid30 {q d k : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (hk : 1 ≤ k) (j : ℕ) (hj : j < d.totient) :
    ((if j < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first j else 0 : ℕ) : ℤ) ≡
      evaluation30 (table30 hq p1 p2 hp1 hp2 hd) 1 j [ZMOD (period30 q k : ℤ)] := by
  have small : bits30 q k ≤ bits30 q 1 := Nat.mul_le_mul_left (SmallModAP.width q) (span30_le hk)
  have div : period30 q k ∣ period30 q 1 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [if_pos hj, initialWord30_eq]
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
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period30 q 2 < 2 ^ (bits30 q 2 + 6) := by
      unfold period30 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits30 q 2)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hcoll := collect_read (f := initialWord30 hq p1 p2 hp1 hp2 hd first) (h := d.totient)
      (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q 2) true f f
        (packFin (bits30 q 2 + 6)))
    try dsimp only at hcoll
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q 2) g g (sq := true)
      (fun _ => rfl) (packFin (bits30 q 2 + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q 2))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ))) <
            2 ^ (bits30 q 2 + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq 2) _).trans hper
    rw [checked, packedOutputsFrom1, hcoll, hrun, unpackFin_packFin _ hfit r]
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
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period30 q (1 + b) < 2 ^ (bits30 q (1 + b) + 6) := by
      unfold period30 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits30 q (1 + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hcoll := collect_read (f := initialWord30 hq p1 p2 hp1 hp2 hd first) (h := d.totient)
      (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q (1 + b)) false f
        (FactorBasis.extend v.data) (packFin (bits30 q (1 + b) + 6)))
    try dsimp only at hcoll
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) (packFin (bits30 q (1 + b) + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q (1 + b)))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits30 q (1 + b) + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq (1 + b)) _).trans hper
    rw [checked, packedOutputs1With, hcoll, hrun, unpackFin_packFin _ hfit r]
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
    have hsz6 : Group30.size q < 2 ^ 6 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

instance instDecidableValidParity (s : ℕ) (p : Bool) : Decidable (ValidParity s p) := by
  unfold ValidParity; infer_instance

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
