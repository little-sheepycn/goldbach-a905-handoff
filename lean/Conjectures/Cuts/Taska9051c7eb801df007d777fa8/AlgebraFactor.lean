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

def listFinAux {h : ℕ} (f : Fin h → ℕ) : (k : ℕ) → k ≤ h → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, hk, acc =>
      IntegerMachine.force (f ⟨k, hk⟩) fun v =>
        listFinAux f k (by omega) (v :: acc)

def listFin {h : ℕ} (f : Fin h → ℕ) : List ℕ :=
  listFinAux f h (le_refl h) []

theorem listFinAux_eq {h : ℕ} (f : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) (acc : List ℕ) :
    listFinAux f k hk acc = (List.range k).map (fun i => if hi : i < h then f ⟨i, hi⟩ else 0) ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [listFinAux, IntegerMachine.force_eq, ih (by omega)]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, dite_eq_left (by omega : k < h)]

theorem read_listFin {h : ℕ} (f : Fin h → ℕ) (r : Fin h) :
    IntegerMachine.read (listFin f) r.val = f r := by
  rw [listFin, listFinAux_eq, List.append_nil]
  unfold IntegerMachine.read
  simp [r.isLt]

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
    (first : Rows30 q 1) : List ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q 2) true
      (IntegerMachine.read xs) (IntegerMachine.read xs) listFin) d.totient []

noncomputable def fromPackedFrom1 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (val : List ℕ) (checked : val = packedOutputsFrom1 hq p1 p2 hp1 hp2 hd first) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) 2 where
  data r := IntegerMachine.read val r.val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hcoll := collect_read (f := initialWord30 hq p1 p2 hp1 hp2 hd first) (h := d.totient)
      (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q 2) true f f
        listFin)
    try dsimp only at hcoll
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q 2) g g (sq := true)
      (fun _ => rfl) listFin
    rw [checked, packedOutputsFrom1, hcoll, hrun, read_listFin _ r]
    apply (FactorMixer.normalized_congr (period30_pos hq 2) _).trans
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← eval30_add hq A r.isLt 1 1, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid30 hq p1 p2 hp1 hp2 hd first (by decide))
      (init_valid30 hq p1 p2 hp1 hp2 hd first (by decide))

noncomputable def packedOutputs1With {q d b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b) : List ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (1 + b)) false
      (IntegerMachine.read xs) (FactorBasis.extend v.data) listFin) d.totient []

noncomputable def fromPacked1With {q d b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (val : List ℕ) (checked : val = packedOutputs1With hq hd first v) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (1 + b) where
  data r := IntegerMachine.read val r.val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord30 hq p1 p2 hp1 hp2 hd first i else 0
    have hcoll := collect_read (f := initialWord30 hq p1 p2 hp1 hp2 hd first) (h := d.totient)
      (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q (1 + b)) false f
        (FactorBasis.extend v.data) listFin)
    try dsimp only at hcoll
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) listFin
    rw [checked, packedOutputs1With, hcoll, hrun, read_listFin _ r]
    apply (FactorMixer.normalized_congr (period30_pos hq (1 + b)) _).trans
    rw [← eval30_add hq A r.isLt 1 b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid30 hq p1 p2 hp1 hp2 hd first (by omega)) (reduced_valid30 v (by omega))

private theorem collect_id_eq (f : ℕ → ℕ) (k : ℕ) (acc : List ℕ) :
    IntegerMachine.collect f id k acc = (List.range k).map f ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [IntegerMachine.collect, IntegerMachine.force_eq, ih]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem read_collect_id {f : ℕ → ℕ} {h : ℕ} (r : Fin h) :
    IntegerMachine.read (IntegerMachine.collect f id h []) r.val = f r.val := by
  rw [collect_id_eq, List.append_nil]
  unfold IntegerMachine.read
  simp [r.isLt]

noncomputable def packedLayer1 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) : List ℕ :=
  IntegerMachine.collect (initialWord30 hq p1 p2 hp1 hp2 hd first) id d.totient []

noncomputable def fromPackedLayer1 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (val : List ℕ) (checked : val = packedLayer1 hq p1 p2 hp1 hp2 hd first) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) 1 where
  data r := IntegerMachine.read val r.val
  valid r := by
    rw [checked, packedLayer1, read_collect_id r, initialWord30_eq]
    exact FactorMixer.normalized_congr (period30_pos hq 1) _

private theorem red_valid30 {q d c k : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (x : Layer30 (table30 hq p1 p2 hp1 hp2 hd) c) (hc : c ≤ k) (j : ℕ) (hj : j < d.totient) :
    ((if j < d.totient then TraceMachine.difference (Group30.size q) (bits30 q k) (FactorBasis.extend x.data j) 0 else 0 : ℕ) : ℤ) ≡
      evaluation30 (table30 hq p1 p2 hp1 hp2 hd) c j [ZMOD (period30 q k : ℤ)] := by
  rw [if_pos hj, TraceIdentities.difference_eq (size_pos hq)]
  apply (FactorMixer.normalized_congr (period30_pos hq k) _).trans
  simpa only [Nat.cast_zero, sub_zero] using reduced_valid30 x hc j hj

noncomputable def packedOutputs2 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) : List ℕ :=
  let h := Group30.size q
  let w := bits30 q (a + b)
  match sq with
  | true =>
    IntegerMachine.collect (fun i => TraceMachine.difference h w (FactorBasis.extend u.data i) 0) (fun us =>
      FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) h w true
        (IntegerMachine.read us) (IntegerMachine.read us) listFin) d.totient []
  | false =>
    IntegerMachine.collect (fun i => TraceMachine.difference h w (FactorBasis.extend u.data i) 0) (fun us =>
      IntegerMachine.collect (fun i => TraceMachine.difference h w (FactorBasis.extend v.data i) 0) (fun vs =>
        FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) h w false
          (IntegerMachine.read us) (IntegerMachine.read vs) listFin) d.totient []) d.totient []

noncomputable def fromPacked2 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a) (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (hsq : sq = true → FactorBasis.extend u.data = FactorBasis.extend v.data)
    (val : List ℕ) (checked : val = packedOutputs2 hq hd u v sq) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (a + b) where
  data r := IntegerMachine.read val r.val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let gu : ℕ → ℕ := fun i =>
      if i < d.totient then TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend u.data i) 0 else 0
    let gv : ℕ → ℕ := fun i =>
      if i < d.totient then TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend v.data i) 0 else 0
    cases sq
    · have hcoll1 := collect_read
        (f := fun i => TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend u.data i) 0)
        (h := d.totient)
        (next := fun fu => IntegerMachine.collect
          (fun i => TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend v.data i) 0)
          (fun vs => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q (a + b)) false
            fu (IntegerMachine.read vs) listFin) d.totient [])
      have hcoll2 := collect_read
        (f := fun i => TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend v.data i) 0)
        (h := d.totient)
        (next := fun fv => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q (a + b)) false
          gu fv listFin)
      have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (a + b)) gu gv (sq := false)
        (fun h => Bool.noConfusion h) listFin
      have hval := checked.trans (hcoll1.trans (hcoll2.trans hrun))
      rw [hval, read_listFin _ r]
      apply (FactorMixer.normalized_congr (period30_pos hq (a + b)) _).trans
      rw [← eval30_add hq A r.isLt a b, planOf_H hq hd]
      exact IntegerMixer.coordinate_congr _ _ (red_valid30 hq hd u (by omega)) (red_valid30 hq hd v (by omega))
    · have hcoll := collect_read
        (f := fun i => TraceMachine.difference (Group30.size q) (bits30 q (a + b)) (FactorBasis.extend u.data i) 0)
        (h := d.totient)
        (next := fun fu => FactorMachine.run (IntegerMachineProof.erase M) (Group30.size q) (bits30 q (a + b)) true
          fu fu listFin)
      have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (a + b)) gu gu (sq := true)
        (fun _ => rfl) listFin
      have hval := checked.trans (hcoll.trans hrun)
      rw [hval, read_listFin _ r]
      apply (FactorMixer.normalized_congr (period30_pos hq (a + b)) _).trans
      rw [← eval30_add hq A r.isLt a b, planOf_H hq hd]
      have hveq : FactorBasis.extend u.data = FactorBasis.extend v.data := hsq rfl
      have hgv : ∀ j, j < d.totient → (gu j : ℤ) ≡ evaluation30 A b j [ZMOD (period30 q (a + b) : ℤ)] := by
        intro j hj
        have hEq : gu j = gv j := by dsimp [gu, gv]; rw [hveq]
        rw [hEq]
        exact red_valid30 hq hd v (by omega) j hj
      exact IntegerMixer.coordinate_congr _ _ (red_valid30 hq hd u (by omega)) hgv

def polyEvalNat (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => polyEvalNat f t k (acc * t + f k)

private theorem polyEvalNat_eq (f : ℕ → ℕ) (t k acc : ℕ) :
    polyEvalNat f t k acc = acc * t ^ k + ∑ i ∈ range k, f i * t ^ i := by
  induction k generalizing acc with
  | zero => simp [polyEvalNat]
  | succ k ih =>
    rw [polyEvalNat, ih, sum_range_succ]
    ring

private theorem modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem modEq_div_of_mul {D P z : ℕ} {C : ℤ} (hD : 0 < D)
    (hz : (z : ℤ) ≡ (D : ℤ) * C [ZMOD ((D * P : ℕ) : ℤ)]) :
    ((z / D : ℕ) : ℤ) ≡ C [ZMOD (P : ℤ)] := by
  rw [Int.modEq_iff_dvd] at hz ⊢
  obtain ⟨k, hk⟩ := hz
  rw [Nat.cast_mul] at hk
  have hdvdZ : (D : ℤ) ∣ (z : ℤ) := ⟨C - (P : ℤ) * k, by linear_combination -hk⟩
  have hdvd : D ∣ z := Int.ofNat_dvd.mp hdvdZ
  have hdivZ : ((z / D : ℕ) : ℤ) * (D : ℤ) = (z : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hDne : (D : ℤ) ≠ 0 := by omega
  refine ⟨k, mul_left_cancel₀ hDne ?_⟩
  linear_combination hk - hdivZ

private theorem mixer_eval_eq {h' : ℕ} (M : IntegerMixer.Mixer h') (r : Fin h') (fu fv : ℕ → ℕ) :
    (∑ t ∈ range M.samples,
      ((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) *
        ((∑ i ∈ range h', (fu i : ℤ) * (t : ℤ) ^ i) * (∑ j ∈ range h', (fv j : ℤ) * (t : ℤ) ^ j))) =
    (M.den : ℤ) * IntegerMixer.coordinate h' M.H r.val (fun i => (fu i : ℤ)) (fun j => (fv j : ℤ)) := by
  have hprod (t : ℕ) :
      ((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) *
        ((∑ i ∈ range h', (fu i : ℤ) * (t : ℤ) ^ i) * (∑ j ∈ range h', (fv j : ℤ) * (t : ℤ) ^ j)) =
      ∑ i ∈ range h', ∑ j ∈ range h',
        (fu i : ℤ) * (fv j : ℤ) * (((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (t : ℤ) ^ (i + j)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [pow_add]; ring
  calc
    _ = ∑ t ∈ range M.samples, ∑ i ∈ range h', ∑ j ∈ range h',
          (fu i : ℤ) * (fv j : ℤ) * (((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (t : ℤ) ^ (i + j)) :=
        Finset.sum_congr rfl (fun t _ => hprod t)
    _ = ∑ i ∈ range h', ∑ t ∈ range M.samples, ∑ j ∈ range h',
          (fu i : ℤ) * (fv j : ℤ) * (((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (t : ℤ) ^ (i + j)) :=
        Finset.sum_comm
    _ = ∑ i ∈ range h', ∑ j ∈ range h', ∑ t ∈ range M.samples,
          (fu i : ℤ) * (fv j : ℤ) * (((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (t : ℤ) ^ (i + j)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = (M.den : ℤ) * IntegerMixer.coordinate h' M.H r.val (fun i => (fu i : ℤ)) (fun j => (fv j : ℤ)) := by
        unfold IntegerMixer.coordinate
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        rw [← Finset.mul_sum]
        have hij : i + j < 2 * h' - 1 := by
          have hi' := Finset.mem_range.mp hi
          have hj' := Finset.mem_range.mp hj
          omega
        have hbas := M.basis r.val r.isLt (i + j) hij
        have hsub :
            (∑ t ∈ range M.samples, ((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (t : ℤ) ^ (i + j)) =
            (ClassProduct.weighted M.samples (M.up r.val) (fun t => t ^ (i + j)) : ℤ) -
            (ClassProduct.weighted M.samples (M.down r.val) (fun t => t ^ (i + j)) : ℤ) := by
          simp only [ClassProduct.weighted, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
            ← Finset.sum_sub_distrib, sub_mul]
        rw [hsub, hbas]
        ring

noncomputable def sampleProd30 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a)
    (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (t : ℕ) : ℕ :=
  let h := Group30.size q
  let w := bits30 q (a + b)
  let M := planOf hq hd
  let fu := fun i => TraceMachine.difference h w (FactorBasis.extend u.data i) 0
  IntegerMachine.force (polyEvalNat fu t d.totient 0) fun pu =>
    let prod := if sq then pu * pu else
      let fv := fun i => TraceMachine.difference h w (FactorBasis.extend v.data i) 0
      pu * polyEvalNat fv t d.totient 0
    TraceMachine.difference (M.den * h) w prod 0

noncomputable def combineSamples30 {q d : ℕ}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q) (k : ℕ) (ps : List ℕ) : List ℕ :=
  let h := Group30.size q
  let w := bits30 q k
  let M := planOf hq hd
  listFin (h := d.totient) fun r =>
    let pos := IntegerMixer.sumWords (M.up r.val) (IntegerMachine.read ps) M.samples 0
    let neg := IntegerMixer.sumWords (M.down r.val) (IntegerMachine.read ps) M.samples 0
    (TraceMachine.difference (M.den * h) w pos neg) / M.den

noncomputable def fromSampleProds30 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a)
    (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (hsq : sq = true → FactorBasis.extend u.data = FactorBasis.extend v.data)
    (ps : List ℕ)
    (hps : ∀ t, t < (planOf hq hd).samples → IntegerMachine.read ps t = sampleProd30 hq hd u v sq t)
    (val : List ℕ) (checked : val = combineSamples30 hq hd (a + b) ps) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (a + b) where
  data r := IntegerMachine.read val r.val
  valid r := by
    let A := table30 hq p1 p2 hp1 hp2 hd
    let M := planOf hq hd
    let h := Group30.size q
    let w := bits30 q (a + b)
    let P := period30 q (a + b)
    let fu : ℕ → ℕ := fun i => TraceMachine.difference h w (FactorBasis.extend u.data i) 0
    let fv : ℕ → ℕ := fun i => TraceMachine.difference h w (FactorBasis.extend v.data i) 0
    have hDpos : 0 < M.den := M.positive
    have hDhpos : 0 < M.den * h := Nat.mul_pos hDpos (size_pos hq)
    have hDPpos : 0 < M.den * P := Nat.mul_pos hDpos (period30_pos hq (a + b))
    rw [checked, combineSamples30, read_listFin _ r]
    dsimp only
    have hsample (t : ℕ) (ht : t < M.samples) :
        (IntegerMachine.read ps t : ℤ) ≡
          (∑ i ∈ range d.totient, (fu i : ℤ) * (t : ℤ) ^ i) *
          (∑ j ∈ range d.totient, (fv j : ℤ) * (t : ℤ) ^ j) [ZMOD ((M.den * P : ℕ) : ℤ)] := by
      rw [hps t ht]
      unfold sampleProd30
      dsimp only
      rw [IntegerMachine.force_eq, TraceIdentities.difference_eq hDhpos, Nat.mul_assoc M.den h]
      apply (FactorMixer.normalized_congr hDPpos _).trans
      simp only [Nat.cast_zero, sub_zero]
      change ((if sq = true then polyEvalNat fu t d.totient 0 * polyEvalNat fu t d.totient 0
               else polyEvalNat fu t d.totient 0 * polyEvalNat fv t d.totient 0 : ℕ) : ℤ) ≡ _ [ZMOD _]
      have hprod_eq :
          (if sq = true then polyEvalNat fu t d.totient 0 * polyEvalNat fu t d.totient 0
           else polyEvalNat fu t d.totient 0 * polyEvalNat fv t d.totient 0) =
          polyEvalNat fu t d.totient 0 * polyEvalNat fv t d.totient 0 := by
        cases sq
        · rfl
        · have hveq : FactorBasis.extend u.data = FactorBasis.extend v.data := hsq rfl
          have hfuv : fu = fv := by funext i; dsimp [fu, fv]; rw [hveq]
          simp [hfuv]
      rw [hprod_eq]
      simp only [polyEvalNat_eq, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
      rfl
    let pos := IntegerMixer.sumWords (M.up r.val) (IntegerMachine.read ps) M.samples 0
    let neg := IntegerMixer.sumWords (M.down r.val) (IntegerMachine.read ps) M.samples 0
    have hdiff :
        (TraceMachine.difference (M.den * h) w pos neg : ℤ) ≡
          (M.den : ℤ) * IntegerMixer.coordinate d.totient M.H r.val (fun i => (fu i : ℤ)) (fun j => (fv j : ℤ))
          [ZMOD ((M.den * P : ℕ) : ℤ)] := by
      rw [TraceIdentities.difference_eq hDhpos, Nat.mul_assoc M.den h]
      apply (FactorMixer.normalized_congr hDPpos _).trans
      have hpn :
          ((pos : ℤ) - (neg : ℤ)) =
            ∑ t ∈ range M.samples, ((M.up r.val t : ℤ) - (M.down r.val t : ℤ)) * (IntegerMachine.read ps t : ℤ) := by
        dsimp only [pos, neg]
        rw [IntegerMixer.sumWords_eq, IntegerMixer.sumWords_eq, Nat.add_zero, Nat.add_zero]
        simp only [ClassProduct.weighted, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, sub_mul]
      rw [hpn, ← mixer_eval_eq M r fu fv]
      exact modEq_sum (fun t ht => (Int.ModEq.refl _).mul (hsample t (Finset.mem_range.mp ht)))
    have hdiv := modEq_div_of_mul hDpos hdiff
    apply hdiv.trans
    rw [← eval30_add hq A r.isLt a b, planOf_H hq hd]
    have hfu : ∀ j, j < d.totient → (fu j : ℤ) ≡ evaluation30 A a j [ZMOD (P : ℤ)] := by
      intro j hj
      have h1 := red_valid30 hq hd u (by omega : a ≤ a + b) j hj
      rwa [if_pos hj] at h1
    have hfv : ∀ j, j < d.totient → (fv j : ℤ) ≡ evaluation30 A b j [ZMOD (P : ℤ)] := by
      intro j hj
      have h1 := red_valid30 hq hd v (by omega : b ≤ a + b) j hj
      rwa [if_pos hj] at h1
    exact IntegerMixer.coordinate_congr _ _ hfu hfv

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
