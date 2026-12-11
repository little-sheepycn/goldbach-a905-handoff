import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraCyclo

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
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem period30_pos {q : ℕ} (hq : SmallModAP.Good q) (k : ℕ) : 0 < period30 q k :=
  Nat.mul_pos (size_pos hq) (Nat.two_pow_pos _)

noncomputable def initialWord30 {q d : ℕ} (hq : SmallModAP.Good q) (p1 p2 : Bool)
    (hp1 : ValidParity (s1 q) p1) (hp2 : ValidParity (s2 q) p2) (hd : d ∣ s3 q)
    (first : Rows30 q 1) (r : ℕ) :=
  let A := table30 hq p1 p2 hp1 hp2 hd
  let up := ∑ c ∈ range (size q), if A.coord r c = 1 then first.data c else 0
  let down := ∑ c ∈ range (size q), if A.coord r c = -1 then first.data c else 0
  TraceMachine.difference (size q) (bits30 q 1) up down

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
  rw [TraceMachine.difference_eq (size_pos hq), ← hev]; rfl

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
      (IntegerMachine.read xs) (IntegerMachine.read xs) (fun f => packFin (bits30 q 2 + 6) (List.ofFn f))) d.totient []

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
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q 2) g g (sq := true)
      (fun _ => rfl) (fun f => packFin (bits30 q 2 + 6) (List.ofFn f))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q 2))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ))) <
            2 ^ (bits30 q 2 + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq 2) _).trans hper
    rw [checked, packedOutputsFrom1,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q 2) true f f (fun f => packFin (bits30 q 2 + 6) (List.ofFn f))),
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
      (IntegerMachine.read xs) (FactorBasis.extend v.data) (fun f => packFin (bits30 q (1 + b) + 6) (List.ofFn f))) d.totient []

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
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits30 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) (fun f => packFin (bits30 q (1 + b) + 6) (List.ofFn f))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group30.size q) (bits30 q (1 + b)))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits30 q (1 + b) + 6) :=
      (FactorMixer.normalized_lt (period30_pos hq (1 + b)) _).trans hper
    rw [checked, packedOutputs1With,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group30.size q) (bits30 q (1 + b)) false f (FactorBasis.extend v.data) (fun f => packFin (bits30 q (1 + b) + 6) (List.ofFn f))),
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
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) (fun f => packFin (bits30 q (a + b) + 6) (List.ofFn f))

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
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) (sq := sq) hsq (fun f => packFin (bits30 q (a + b) + 6) (List.ofFn f))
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
