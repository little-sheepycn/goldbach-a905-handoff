import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll

namespace SmallModAP.SwarG2
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.SwarG

def km4 : ℕ → ℕ
  | 11 => 255
  | 13 => 255
  | 17 => 65535
  | 19 => 65535
  | 23 => 65535
  | 29 => 16777215
  | 31 => 16777215
  | 37 => 4294967295
  | 41 => 4294967295
  | _ => 0

def mm4 : ℕ → ℕ
  | 41 => 1095216660480
  | _ => 0

def km2 : ℕ → ℕ
  | 11 => 255
  | 13 => 255
  | 17 => 65535
  | 19 => 65535
  | 23 => 65535
  | 29 => 65535
  | 31 => 65535
  | 37 => 65535
  | 41 => 29526982755515629833010601177215416502583846089738343830061683922017848058249215
  | _ => 0

def mm2 : ℕ → ℕ
  | 29 => 16711680
  | 31 => 16711680
  | 37 => 4294901760
  | 41 => 4294901760
  | _ => 0

def km1 : ℕ → ℕ
  | 11 => 255
  | 13 => 255
  | 17 => 255
  | 19 => 255
  | 23 => 255
  | 29 => 86772003564839308183160524895100893921535
  | 31 => 86772003564839308183160524895100893921535
  | 37 => 86772003564839308183160524895100893921535
  | 41 => 29526982755515629833010601177215416502670618093303183138244844446912948952105215
  | _ => 0

def mm1 : ℕ → ℕ
  | 17 => 65280
  | 19 => 65280
  | 23 => 65280
  | 29 => 65280
  | 31 => 65280
  | 37 => 22213632912598862894889094373145828843912960
  | 41 => 22213632912598862894889094373145828843912960
  | _ => 0

def step2 (s km mm x : ℕ) := (x &&& km) ||| ((x &&& mm) <<< s)

def scatter2 (q ak am bk bm ck cm x : ℕ) :=
  let z := if 4 < (q - 1) / 8 then step2 224 ak am x else x
  let y := if 2 < (q - 1) / 8 then step2 112 bk bm z else z
  if 1 < (q - 1) / 8 then step2 56 ck cm y else y

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) := if Nat.beq x 0 then f 0 else f x
private def groupWord2 (q w b hits out x r : ℕ) :=
  (repeatBits q b ((x >>> r) &&& hits) >>> (w - q)) &&& out

def emit2 (q ak am bk bm ck cm : ℕ) (load : ℕ → ℕ) (r : ℕ) :=
  scatter2 q ak am bk bm ck cm (load r) <<< (8 * (r + 1))

def residueTail30 (q w b op pat x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    project q w b op pat (8 * ((q - 1) / 8) + k) x <<< (8 * Nat.mod (8 * ((q - 1) / 8) + k + 1) q) +
      residueTail30 q w b op pat x k

def raw2 (q w b n op pat x : ℕ) :=
  forceNat (op * km4 q) fun ak => forceNat (op * mm4 q) fun am =>
  forceNat (op * km2 q) fun bk => forceNat (op * mm2 q) fun bm =>
  forceNat (op * km1 q) fun ck => forceNat (op * mm1 q) fun cm =>
  gather (emit2 q ak am bk bm ck cm (fun r => GroupCounts.collect q b n r ((q - 1) / 8) pat x)) 8 +
    residueTail30 q w b op pat x (q - 8 * ((q - 1) / 8))

def ready2 (q w b _n op pat x : ℕ) :=
  forceNat x fun x => forceNat op fun op => forceNat pat fun pat =>
  forceNat (op * km4 q) fun ak => forceNat (op * mm4 q) fun am =>
  forceNat (op * km2 q) fun bk => forceNat (op * mm2 q) fun bm =>
  forceNat (op * km1 q) fun ck => forceNat (op * mm1 q) fun cm =>
  forceNat (pat * ones 8 ((q - 1) / 8)) fun hits => forceNat (op * ((1 <<< (8 * ((q - 1) / 8))) - 1)) fun finish =>
  gather (emit2 q ak am bk bm ck cm (groupWord2 q w b hits finish x)) 8 +
    residueTail30 q w b op pat x (q - 8 * ((q - 1) / 8))

private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  unfold forceNat; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

private theorem dist_shl (x y s : ℕ) : (x ||| y) <<< s = (x <<< s) ||| (y <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem step2_or (s km mm x y : ℕ) : step2 s km mm (x ||| y) = step2 s km mm x ||| step2 s km mm y := by
  unfold step2
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, dist_shl]
  ac_rfl

private theorem scatter2_or (q ak am bk bm ck cm x y : ℕ) :
    scatter2 q ak am bk bm ck cm (x ||| y) = scatter2 q ak am bk bm ck cm x ||| scatter2 q ak am bk bm ck cm y := by
  unfold scatter2
  split_ifs <;> simp only [step2_or]

private theorem append_bits2 {s : ℕ} (lo hi : ℕ) (fit : lo < 2 ^ s) : lo + (hi <<< s) = lo ||| (hi <<< s) := by
  rw [show lo + (hi <<< s) = 2 ^ s * hi + lo by rw [Nat.shiftLeft_eq]; ring]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_two_pow_mul_add _ fit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases small : j < s
  · simp [small, show ¬s ≤ j by omega]
  · have z : lo.testBit j = false :=
      Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ j)))
    simp [small, z, show s ≤ j by omega]

private theorem append_byte30 (w k : ℕ) (v : ℕ → ℕ) (fit : Fits w k v) :
    packed w (k + 1) v = packed w k v ||| (v k <<< (w * k)) := by
  apply Eq.trans _ (append_bits2 (packed w k v) (v k) (packed_lt _ _ _ fit))
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem unit_byte30 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ j : Fin ((q - 1) / 8), ∀ a : Fin 256,
    scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (a.val <<< (8 * j.val)) = a.val <<< (64 * j.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scatter2_zero (q ak am bk bm ck cm : ℕ) : scatter2 q ak am bk bm ck cm 0 = 0 := by
  unfold scatter2 step2; split_ifs <;> simp

theorem scatter2_bytes {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (k : ℕ) (hk : k ≤ (q - 1) / 8)
    (f : ℕ → ℕ) (hf : Fits 8 k f) :
    scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (packed 8 k f) = packed 64 k f := by
  induction k with
  | zero => simp [packed, word, scatter2_zero]
  | succ k ih =>
    have smaller : Fits 8 k f := fun i hi => hf i (by omega)
    rw [append_byte30 8 k f smaller, scatter2_or, ih (by omega) smaller,
      append_byte30 64 k f (fun i hi => (smaller i hi).trans_le (by decide : 2 ^ 8 ≤ 2 ^ 64))]
    exact congrArg (fun z => packed 64 k f ||| z) (unit_byte30 hm ⟨k, by omega⟩ ⟨f k, hf k (by omega)⟩)

private theorem step2_lt {w s km mm x : ℕ} (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) :
    step2 s km mm x < 2 ^ w :=
  Nat.or_lt_two_pow (Nat.and_le_right.trans_lt hkm)
    (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm)

private theorem step2_fields {w n s km mm : ℕ} (wp : 0 < w)
    (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) (f : ℕ → ℕ) (fit : Fits w n f) :
    step2 s (ones w n * km) (ones w n * mm) (packed w n f) =
      packed w n (fun i => step2 s km mm (f i)) := by
  have hmml : mm < 2 ^ w := (Nat.le_mul_of_pos_right mm (Nat.two_pow_pos s)).trans_lt hmm
  have fk : Fits w n (fun i => f i &&& km) := fun _ _ => Nat.and_le_right.trans_lt hkm
  have fs : Fits w n (fun i => (f i &&& mm) <<< s) := fun _ _ => by
    dsimp only; rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm
  have ek : packed w n f &&& (ones w n * km) = packed w n (fun i => f i &&& km) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hkm)]
  have em : (packed w n f &&& (ones w n * mm)) <<< s = packed w n (fun i => (f i &&& mm) <<< s) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hmml), Nat.shiftLeft_eq, pack_scale]
    exact pack_congr _ _ (fun _ _ => (Nat.shiftLeft_eq ..).symm)
  rw [step2, ek, em, packed_or wp fk fs]
  rfl

theorem scatter2_fields {q w n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (shape : 8 * q ≤ w)
    (f : ℕ → ℕ) (fit : Fits (8 * ((q - 1) / 8)) n f) :
    scatter2 q (ones w n * km4 q) (ones w n * mm4 q) (ones w n * km2 q) (ones w n * mm2 q)
      (ones w n * km1 q) (ones w n * mm1 q) (packed w n f) =
      packed w n (fun i => scatter2 q (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (f i)) := by
  have bounds : km4 q < 2 ^ (8 * q) ∧ mm4 q * 2 ^ 224 < 2 ^ (8 * q) ∧
      km2 q < 2 ^ (8 * q) ∧ mm2 q * 2 ^ 112 < 2 ^ (8 * q) ∧
      km1 q < 2 ^ (8 * q) ∧ mm1 q * 2 ^ 56 < 2 ^ (8 * q) ∧
      8 * ((q - 1) / 8) ≤ 8 * q ∧ 0 < q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hk4, hm4, hk2, hm2, hk1, hm1, hle, qp⟩ := bounds
  have wp : 0 < w := by omega
  have hw : 2 ^ (8 * q) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) shape
  have hk4w := hk4.trans_le hw; have hm4w := hm4.trans_le hw
  have hk2w := hk2.trans_le hw; have hm2w := hm2.trans_le hw
  have hk1w := hk1.trans_le hw; have hm1w := hm1.trans_le hw
  have fit0 : Fits w n f := fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) (hle.trans shape))
  let f1 := fun i => if 4 < (q - 1) / 8 then step2 224 (km4 q) (mm4 q) (f i) else f i
  have fit1 : Fits w n f1 := fun i hi => by
    dsimp only [f1]; split_ifs
    · exact step2_lt hk4w hm4w
    · exact fit0 i hi
  have e1 : (if 4 < (q - 1) / 8 then step2 224 (ones w n * km4 q) (ones w n * mm4 q) (packed w n f) else packed w n f) =
      packed w n f1 := by
    by_cases a : 4 < (q - 1) / 8
    · simp only [a, ite_true, f1]; exact step2_fields wp hk4w hm4w _ fit0
    · simp only [a, ite_false, f1]
  let f2 := fun i => if 2 < (q - 1) / 8 then step2 112 (km2 q) (mm2 q) (f1 i) else f1 i
  have fit2 : Fits w n f2 := fun i hi => by
    dsimp only [f2]; split_ifs
    · exact step2_lt hk2w hm2w
    · exact fit1 i hi
  have e2 : (if 2 < (q - 1) / 8 then step2 112 (ones w n * km2 q) (ones w n * mm2 q) (packed w n f1) else packed w n f1) =
      packed w n f2 := by
    by_cases a : 2 < (q - 1) / 8
    · simp only [a, ite_true, f2]; exact step2_fields wp hk2w hm2w _ fit1
    · simp only [a, ite_false, f2]
  have e3 : (if 1 < (q - 1) / 8 then step2 56 (ones w n * km1 q) (ones w n * mm1 q) (packed w n f2) else packed w n f2) =
      packed w n (fun i => if 1 < (q - 1) / 8 then step2 56 (km1 q) (mm1 q) (f2 i) else f2 i) := by
    by_cases a : 1 < (q - 1) / 8
    · simp only [a, ite_true]; exact step2_fields wp hk1w hm1w _ fit2
    · simp only [a, ite_false]
  unfold scatter2
  dsimp only
  rw [e1, e2, e3]

private theorem gather_sum2 (f : ℕ → ℕ) (k : ℕ) : gather f k = ∑ r ∈ range k, f r := by
  induction k with
  | zero => simp [gather]
  | succ k ih => rw [gather, ih, sum_range_succ, Nat.add_comm (f k)]

private theorem sum_rows2 (w n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ range k, packed w n (f r)) = packed w n (fun i => ∑ r ∈ range k, f r i) := by
  unfold packed word; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_mul]

private theorem blocks2 (K : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, ∑ j ∈ range K, f (r + 8 * j)) = ∑ r ∈ range (8 * K), f r := by
  rw [sum_comm]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    exact congrArg (fun t => (∑ r ∈ range (8 * k), f r) + t) (sum_congr rfl (fun r _ => by rw [Nat.add_comm r]))

private theorem inverses2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) :
    (∀ r : Fin q, residue q (Nat.mod (r.val + 1) q) = r.val) ∧
    (∀ c : Fin q, Nat.mod (residue q c.val + 1) q = c.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem arranged2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, (packed 64 ((q - 1) / 8) (fun j => f (r + 8 * j))) <<< (8 * (r + 1))) +
    (∑ j ∈ range (q - 8 * ((q - 1) / 8)), f (8 * ((q - 1) / 8) + j) <<< (8 * Nat.mod (8 * ((q - 1) / 8) + j + 1) q)) =
      packed 8 q (fun c => f (residue q c)) := by
  let K := (q - 1) / 8
  let F := fun r => f r * 2 ^ (8 * Nat.mod (r + 1) q)
  have rest : 8 * K < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have loop (r : ℕ) (hr : r < 8) :
      packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1)) = ∑ j ∈ range K, F (r + 8 * j) := by
    rw [Nat.shiftLeft_eq, packed, word, sum_mul]
    apply sum_congr rfl; intro j hj
    have lt := mem_range.mp hj
    have reduced : Nat.mod (r + 8 * j + 1) q = r + 8 * j + 1 := Nat.mod_eq_of_lt (by omega)
    change f (r + 8 * j) * (2 ^ 64) ^ j * 2 ^ (8 * (r + 1)) = f (r + 8 * j) * 2 ^ (8 * Nat.mod (r + 8 * j + 1) q)
    rw [reduced, Nat.mul_assoc, ← pow_mul, ← pow_add]; congr 2; ring
  have first : (∑ r ∈ range 8, packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1))) = ∑ v ∈ range (8 * K), F v :=
    (sum_congr rfl (fun r hr => loop r (mem_range.mp hr))).trans (blocks2 K F)
  rw [first]; simp only [Nat.shiftLeft_eq]
  change (∑ r ∈ range (8 * K), F r) + (∑ j ∈ range (q - 8 * K), F (8 * K + j)) = _
  rw [← sum_range_add, Nat.add_sub_of_le rest.le]
  unfold packed word
  apply sum_bij (fun r _ => Nat.mod (r + 1) q)
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ qp)
  · intro i hi j hj equ
    have h := congrArg (residue q) equ
    exact ((inverses2 hm).1 ⟨i, mem_range.mp hi⟩).symm.trans (h.trans ((inverses2 hm).1 ⟨j, mem_range.mp hj⟩))
  · intro c hc; exact ⟨residue q c, mem_range.mpr (Nat.mod_lt _ qp), (inverses2 hm).2 ⟨c, mem_range.mp hc⟩⟩
  · intro r hr
    rw [← pow_mul]
    exact congrArg (fun a => f a * 2 ^ (8 * Nat.mod (r + 1) q)) ((inverses2 hm).1 ⟨r, mem_range.mp hr⟩).symm

theorem ready2_eq {q b n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (bp : 0 < b) (bc : b ≤ 256)
    (shape : 8 * q ≤ q * b) (f : ℕ → ℕ) (fit : Fits (q * b) n f)
    (ok : ∀ c < q, ∀ i < n, window q b (residue q c) (f i) < 256) :
    ready2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      packed (q * b) n (fun i => packed 8 q (fun c => window q b (residue q c) (f i))) := by
  have he : ready2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      raw2 q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) := by
    simp only [ready2, raw2, force_eq]; rfl
  rw [he]
  let K := (q - 1) / 8; let w := q * b; let x := packed w n f
  let op := ones w n; let pat := ones q (n * b)
  let win := fun i r => window q b r (f i)
  let col := fun r => GroupCounts.collect q b n r K pat x
  have qbig : 9 ≤ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have sz : 8 * K ≤ q := by omega
  have num : 256 * ones 8 K < 2 ^ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have carry := (Nat.mul_le_mul_right (ones 8 K) bc).trans_lt num
  have cap (r : ℕ) (hr : r < q) (i : ℕ) (hi : i < n) : win i r < 256 := by
    have h := ok (Nat.mod (r + 1) q) (Nat.mod_lt _ qp) i hi
    have same : residue q (Nat.mod (r + 1) q) = r := (inverses2 hm).1 ⟨r, hr⟩
    rwa [same] at h
  have plane (r : ℕ) (hr : r < 8) :
      emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col r =
        packed w n (fun i => (packed 64 K (fun j => win i (r + 8 * j))) <<< (8 * (r + 1))) := by
    have key (j : ℕ) (hj : j < K) : r + 8 * j < q := by omega
    have bounded (j : ℕ) (hj : j < K) (i : ℕ) (hi : i < n) : win i (r + 8 * j) < 256 := cap _ (key j hj) i hi
    have eqn : col r = packed w n (fun i => packed 8 K (fun j => win i (r + 8 * j))) :=
      GroupCounts.collect_eq qp bp sz key carry f fit bounded
    have sc : scatter2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) (col r) =
        packed w n (fun i => packed 64 K (fun j => win i (r + 8 * j))) := by
      rw [eqn, scatter2_fields hm shape _ (fun i hi => packed_lt _ _ _ (fun j hj => bounded j hj i hi))]
      exact pack_congr _ _ (fun i hi => scatter2_bytes hm _ le_rfl _ (fun j hj => bounded j hj i hi))
    rw [emit2, sc]; simp only [Nat.shiftLeft_eq]; exact pack_scale w n _ _
  have first : gather (emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 =
      packed w n (fun i => ∑ r ∈ range 8, packed 64 K (fun j => win i (r + 8 * j)) <<< (8 * (r + 1))) := by
    rw [gather_sum2]
    exact (sum_congr rfl (fun r hr => plane r (mem_range.mp hr))).trans (sum_rows2 w n 8 _)
  have tail (k : ℕ) (hk : k ≤ q - 8 * K) :
      residueTail30 q w b op pat x k = packed w n (fun i => ∑ j ∈ range k,
        win i (8 * K + j) <<< (8 * Nat.mod (8 * K + j + 1) q)) := by
    induction k with
    | zero => simp [residueTail30, packed, word]
    | succ j ih =>
      have hr : 8 * K + j < q := by omega
      have proj : project q w b op pat (8 * K + j) x = packed w n (fun i => win i (8 * K + j)) :=
        project_eq qbig bp bc hr f fit (cap _ hr)
      rw [residueTail30, proj, ih (by omega), Nat.shiftLeft_eq, pack_scale, pack_add]
      apply pack_congr; intro i _; rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
  simp only [raw2, force_eq]
  change gather (emit2 q (op * km4 q) (op * mm4 q) (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 +
    residueTail30 q w b op pat x (q - 8 * K) = _
  rw [first, tail _ le_rfl, pack_add]
  exact pack_congr _ _ (fun i _ => arranged2 hm (win i))

end SmallModAP.SwarG2

namespace SmallModAP.CompositeBand
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.HistSieve PrimePowerAP.SharedBand
open PrimePowerAP.RotateRows PrimePowerAP.SwapCore PrimePowerAP.Transpose PrimePowerAP.FastRows
open PrimePowerAP.SingleGap PrimePowerAP.SmallWindow
open SmallModAP.HistBank30 SmallModAP.SwarG2

-- 4a. RotateRows30 (general late block projector for all 7 moduli)
def projected2 {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let b := tightCycles q a.width
  let w := q * b
  let p := 8 * q
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let addr := RotateRows.resize g 96 p r
  let v := RotateRows.resize g a.width w a.data
  let counts := ready2 q w b n (ones w n) (ones q (n * b)) v
  let rows := RotateRows.resize g w p counts
  load addr fun o => load (ones p n) fun op => orbitReady p op o (Nat.log2 q + 1) rows

theorem projected2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (cap : ncycles q a.width ≤ 256) (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 250 * q) :
    projected2 q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let b := tightCycles q a.width; let w := q * b; let p := 8 * q
  let delta := fun i => f (i + 1) - f i
  let rem := fun i => Nat.mod (f i) q
  let pay := fun i => payload a.width (f i) 0 (delta i)
  let rel := fun i c => window q b (residue q c) (pay i)
  let row := fun i => packed 8 q (rel i)
  have limits : 9 ≤ q ∧ q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  obtain ⟨ww, pw, bound⟩ := tight_shape qp a.width
  change a.width ≤ w at ww; change p ≤ w at pw
  have bc : b ≤ 256 := bound.trans cap
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 8) (le_max_left ..)
  have pp : 0 < p := by dsimp [p]; omega
  have wp : 0 < w := by omega
  have iw := a.minWidth
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (limits.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (rl i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q ≤ p)))
  have ff : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [delta]; omega)
  have wf : Fits w n pay := fun i hi => (ff i hi).trans_le (Nat.pow_le_pow_right (by decide) ww)
  have absolute (i c : ℕ) (hi : i < n) : rel i c = countCell q (f i) (delta i) (Nat.mod (f i + c) q) :=
    window_at qp (by have := a.span i hi; change _ ≤ w; dsimp [delta]; omega) (a.span i hi)
  have ok (i : ℕ) (hi : i < n) : Fits 8 q (rel i) := by
    intro c hc; rw [absolute i c hi]; exact (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have rp0 : Fits p n row := fun i hi => packed_lt 8 q _ (ok i hi)
  have rw0 : Fits w n row := fun i hi => (rp0 i hi).trans_le (Nat.pow_le_pow_right (by decide) pw)
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000000 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n := n) (fun i hi => a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 n) (packed 96 n f) = packed 96 n rem at rword
  have collected := ready2_eq hm bp bc pw pay wf (fun c hc i hi => ok i hi c hc)
  have turned := orbit_eq qp rem (fun i _ => rl i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans (Nat.log2_self_le qp.ne')) rel ok
  have cfinal (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (rel i) c = countCell q (f i) (delta i) c := by
    rw [small_mod ((rl i).trans Nat.lt_log2_self), cycle, absolute i _ hi, absolute_class qp hc]
  simp only [projected2, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [a.edges_eq, rword, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay ff wf, collected, RotateRows.resize_eq wp g row rw0 rp0, turned]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => cfinal i c hi hc))

-- 4b. SingleGap2 (for early blocks with max gap <= 1)
private theorem sg_cell {q s n c : ℕ} (hn : n ≤ 1) :
    countCell q s n c = if (n = 1 ∧ (s + 1).Coprime LogShort.wheel) ∧ Nat.mod (s + 1) q = c then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [countCell, active]
  · simp only [countCell, active, Finset.filter_filter, Finset.range_one, Finset.card_filter,
      Finset.sum_singleton, Nat.add_zero]; simp

private theorem sg_row {q w s n : ℕ} (qp : 0 < q) (hn : n ≤ 1) (cap : n + 49 ≤ w) :
    payload w s 0 n * 2 ^ (Nat.mod (s + 1) q * 8) = packed 8 q (countCell q s n) := by
  let z := Nat.mod (s + 1) q
  have hz : z < q := Nat.mod_lt _ qp
  rw [SingleGap.flag hn cap]
  by_cases keep : n = 1 ∧ (s + 1).Coprime LogShort.wheel
  · rw [ite_eq_left keep, one_mul]; unfold packed word
    rw [sum_eq_single z]
    · rw [sg_cell hn, ite_eq_left ⟨keep, rfl⟩, one_mul, ← pow_mul, Nat.mul_comm 8]
    · intro b _ ne; rw [sg_cell hn, ite_eq_right (fun v => ne v.2.symm), zero_mul]
    · intro bad; exact (bad (mem_range.mpr hz)).elim
  · rw [ite_eq_right keep, zero_mul]; symm; apply sum_eq_zero; intro b _
    rw [sg_cell hn, ite_eq_right (fun h => keep h.1), zero_mul]

theorem singleGap2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 1) :
    SingleGap.project q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let w := 8 * q; let p := max 96 w
  let rem := fun i => Nat.mod (f i + 1) q
  let addr := fun i => rem i * 8
  let pay := fun i => payload a.width (f i) 0 (f (i + 1) - f i)
  let out := fun i => pay i * 2 ^ (addr i)
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have wp : 0 < w := Nat.mul_pos (by decide) qp
  have wp' : w ≤ p := le_max_right ..
  have p96 : 96 ≤ p := le_max_left ..
  have pp : 0 < p := wp.trans_le wp'
  have qmax : q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have input : a.edges + pattern 96 1 g = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, pattern_eq, pack_add]
  have residue : remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g) = packed 96 n rem := by
    rw [input, pat_eq 96 g (by decide)]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i (by omega); omega
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qmax.trans (by decide))
  have rf' : Fits p n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) p96)
  have al (i : ℕ) : addr i < w := by
    change rem i * 8 < 8 * q; rw [Nat.mul_comm 8 q]; exact Nat.mul_lt_mul_of_pos_right (rl i) (by decide)
  have af : Fits p n addr := fun i _ => (al i).trans_le (wp'.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have sized (i : ℕ) (hi : i < n) : pay i ≤ 1 := by
    have e := SingleGap.flag (s := f i) (gap i hi) (a.span i hi)
    change payload a.width (f i) 0 (f (i + 1) - f i) ≤ 1; rw [e]; split <;> decide
  have fit (u : ℕ) (pos : 0 < u) : Fits u n pay := fun i hi =>
    (sized i hi).trans_lt (Nat.one_lt_two_pow_iff.mpr pos.ne')
  have ofit : Fits w n out := fun i hi =>
    ((Nat.mul_le_mul_right (2 ^ (addr i)) (sized i hi)).trans_eq (Nat.one_mul _)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (al i))
  have cnt (i : ℕ) : Nat.mod (addr i) (2 ^ (Nat.log2 w + 1)) = addr i :=
    Nat.mod_eq_of_lt ((al i).trans Nat.lt_log2_self)
  have steps : Nat.log2 w + 1 ≤ p := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have first : SingleGap.resize g 96 p (packed 96 n rem) <<< 3 = packed p n addr := by
    rw [SingleGap.resize_eq (by decide) g rem rf rf', Nat.shiftLeft_eq, pack_scale]
  have validMove : ∀ i < n, pay i * 2 ^ (Nat.mod (addr i) (2 ^ (Nat.log2 w + 1))) < 2 ^ p := by
    intro i hi; rw [cnt]; exact (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')
  have moved := (reach_eq pp addr af (Nat.log2 w + 1) steps pay validMove).trans
    (pack_congr p n (fun i _ => by rw [cnt i]))
  rw [SingleGap.project]
  change SingleGap.resize g p w (reach p (pattern p 1 g)
    (SingleGap.resize g 96 p (remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g)) <<< 3)
    (Nat.log2 w + 1) (SingleGap.resize g a.width p a.data)) = _
  rw [residue, first, a.data_eq, SingleGap.resize_eq (by have := a.minWidth; omega) g pay
    (fit _ (by have := a.minWidth; omega)) (fit _ pp), pat_eq p g pp, moved]
  change SingleGap.resize g p w (packed p n out) = _
  rw [SingleGap.resize_eq pp g out (fun i hi => (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')) ofit]
  exact pack_congr w n (fun i hi => sg_row qp (gap i hi) (a.span i hi))

noncomputable def restoreSingleGap2 {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : SmallModAP.HistBank30.DirectMod q)
    (a : SharedBand.Block g f) (ok : atMostOne a = true) (cap : ncycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (SingleGap.project q a))) : SharedBand.Cache (F (projected2 q a)) := by
  have h := gaps_le_one a ok
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have same : SingleGap.project q a = projected2 q a :=
    (singleGap2_eq hm a h).trans (projected2_eq hm a cap (fun i hi => by have := h i hi; omega)).symm
  exact ⟨v.val, v.property.trans (congrArg (fun z => Nat.mul (F z) 1) same)⟩

-- 4c. SmallWindow2 (disjoint keepMask + moveMask, zero cross-lane overflow for all 8 moduli!)
def km32 : ℕ → ℕ
  | 37 => 0xffffffff
  | 41 => 0xffffffff
  | _ => 0
def mm32 : ℕ → ℕ
  | 37 => 0x1f00000000
  | 41 => 0x1ff00000000
  | _ => 0
def km16 : ℕ → ℕ
  | 17 => 0xffff
  | 19 => 0xffff
  | 23 => 0xffff
  | 29 => 0xffff
  | 31 => 0xffff
  | 37 => 0x1f000000000000000000000000000000000000000000000000000000000000ffff
  | 41 => 0x1ff000000000000000000000000000000000000000000000000000000000000ffff
  | _ => 0
def mm16 : ℕ → ℕ
  | 17 => 0x10000
  | 19 => 0x70000
  | 23 => 0x7f0000
  | 29 => 0x1fff0000
  | 31 => 0x7fff0000
  | 37 => 0xffff0000
  | 41 => 0xffff0000
  | _ => 0
def km8 : ℕ → ℕ
  | 11 => 0xff
  | 13 => 0xff
  | 17 => 0x1000000000000000000000000000000ff
  | 19 => 0x7000000000000000000000000000000ff
  | 23 => 0x7f000000000000000000000000000000ff
  | 29 => 0xff000000000000000000000000000000ff
  | 31 => 0xff000000000000000000000000000000ff
  | 37 => 0x1f000000000000000000000000000000ff000000000000000000000000000000ff
  | 41 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | _ => 0
def mm8 : ℕ → ℕ
  | 11 => 0x700
  | 13 => 0x1f00
  | 17 => 0xff00
  | 19 => 0xff00
  | 23 => 0xff00
  | 29 => 0x1f000000000000000000000000000000ff00
  | 31 => 0x7f000000000000000000000000000000ff00
  | 37 => 0xff000000000000000000000000000000ff00
  | 41 => 0x1000000000000000000000000000000ff000000000000000000000000000000ff00
  | _ => 0
def km4 : ℕ → ℕ
  | 11 => 0x7000000000000000f
  | 13 => 0xf000000000000000f
  | 17 => 0x1000000000000000f000000000000000f
  | 19 => 0x7000000000000000f000000000000000f
  | 23 => 0xf000000000000000f000000000000000f
  | 29 => 0xf000000000000000f000000000000000f000000000000000f
  | 31 => 0xf000000000000000f000000000000000f000000000000000f
  | 37 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f
  | 41 => 0x1000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | _ => 0
def mm4 : ℕ → ℕ
  | 11 => 0xf0
  | 13 => 0x1000000000000000f0
  | 17 => 0xf000000000000000f0
  | 19 => 0xf000000000000000f0
  | 23 => 0x7000000000000000f000000000000000f0
  | 29 => 0x1000000000000000f000000000000000f000000000000000f0
  | 31 => 0x7000000000000000f000000000000000f000000000000000f0
  | 37 => 0x1000000000000000f000000000000000f000000000000000f000000000000000f0
  | 41 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f0
  | _ => 0
def km2 : ℕ → ℕ
  | 11 => 0x30000000300000003
  | 13 => 0x1000000030000000300000003
  | 17 => 0x100000003000000030000000300000003
  | 19 => 0x300000003000000030000000300000003
  | 23 => 0x30000000300000003000000030000000300000003
  | 29 => 0x100000003000000030000000300000003000000030000000300000003
  | 31 => 0x300000003000000030000000300000003000000030000000300000003
  | 37 => 0x1000000030000000300000003000000030000000300000003000000030000000300000003
  | 41 => 0x100000003000000030000000300000003000000030000000300000003000000030000000300000003
  | _ => 0
def mm2 : ℕ → ℕ
  | 11 => 0x40000000c0000000c
  | 13 => 0xc0000000c0000000c
  | 17 => 0xc0000000c0000000c0000000c
  | 19 => 0x40000000c0000000c0000000c0000000c
  | 23 => 0x40000000c0000000c0000000c0000000c0000000c
  | 29 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c
  | 31 => 0x40000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 37 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 41 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | _ => 0
def km1 : ℕ → ℕ
  | 11 => 0x100010001000100010001
  | 13 => 0x1000100010001000100010001
  | 17 => 0x100010001000100010001000100010001
  | 19 => 0x1000100010001000100010001000100010001
  | 23 => 0x100010001000100010001000100010001000100010001
  | 29 => 0x100010001000100010001000100010001000100010001000100010001
  | 31 => 0x1000100010001000100010001000100010001000100010001000100010001
  | 37 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001
  | 41 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | _ => 0
def mm1 : ℕ → ℕ
  | 11 => 0x20002000200020002
  | 13 => 0x200020002000200020002
  | 17 => 0x20002000200020002000200020002
  | 19 => 0x200020002000200020002000200020002
  | 23 => 0x20002000200020002000200020002000200020002
  | 29 => 0x20002000200020002000200020002000200020002000200020002
  | 31 => 0x200020002000200020002000200020002000200020002000200020002
  | 37 => 0x200020002000200020002000200020002000200020002000200020002000200020002
  | 41 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002
  | _ => 0

def applyStep2 (q op j value km mm : ℕ) :=
  if j < q then (value &&& (op * km)) ||| (((value &&& (op * mm)) <<< (7 * j))) else value

def swBits2 (q op value : ℕ) :=
  let u := applyStep2 q op 32 value (km32 q) (mm32 q)
  let v := applyStep2 q op 16 u (km16 q) (mm16 q)
  let w := applyStep2 q op 8 v (km8 q) (mm8 q)
  let x := applyStep2 q op 4 w (km4 q) (mm4 q)
  let y := applyStep2 q op 2 x (km2 q) (mm2 q)
  applyStep2 q op 1 y (km1 q) (mm1 q)

def swProject2 {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let p := 8 * q
  let op0 := ones 96 n
  let r := remainder q (SieveBank.mu q) op0 (a.edges + op0)
  let o := RotateRows.resize g 96 p r
  let flags := RotateRows.resize g a.width p a.data
  load o fun org => load (ones p n) fun op =>
    let row := swBits2 q op flags
    orbitReady p op org (Nat.log2 q + 1) row

abbrev Route30 (q k km mm j : ℕ) : Prop :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  a < p ∧ b < p ∧ km < 2 ^ p ∧ mm < 2 ^ p ∧
    (k < q →
      ((b = a ∧ km.testBit a = true ∧ mm.testBit a = false) ∨
       (b = a + 7 * k ∧ km.testBit a = false ∧ mm.testBit a = true))) ∧
    (¬k < q → b = a)

def route2Bool (q k km mm j : ℕ) : Bool :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  decide (a < p) && decide (b < p) && decide (km < 2 ^ p) && decide (mm < 2 ^ p) &&
    (if k < q then
      ((decide (b = a) && km.testBit a && !(mm.testBit a)) ||
       (decide (b = a + 7 * k) && !(km.testBit a) && mm.testBit a))
     else decide (b = a))

private theorem route2_of_bool {q k km mm j : ℕ} (h : route2Bool q k km mm j = true) :
    Route30 q k km mm j := by
  unfold route2Bool at h; unfold Route30
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_, ?_⟩
  · intro hk; have h2 := h.2; rw [ite_eq_left hk] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hba, hk1⟩, hm0⟩ | ⟨⟨hba, hk0⟩, hm1⟩
    · exact Or.inl ⟨hba, hk1, hm0⟩
    · exact Or.inr ⟨hba, hk0, hm1⟩
  · intro hk; have h2 := h.2; rw [ite_eq_right hk, decide_eq_true_eq] at h2; exact h2

set_option maxHeartbeats 0 in
private theorem routes2_bool {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) :
    (List.range q).all (fun j =>
      route2Bool q 32 (km32 q) (mm32 q) j && route2Bool q 16 (km16 q) (mm16 q) j &&
      route2Bool q 8 (km8 q) (mm8 q) j && route2Bool q 4 (km4 q) (mm4 q) j &&
      route2Bool q 2 (km2 q) (mm2 q) j && route2Bool q 1 (km1 q) (mm1 q) j) = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem routes2 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ j : Fin q,
    Route30 q 32 (km32 q) (mm32 q) j.val ∧ Route30 q 16 (km16 q) (mm16 q) j.val ∧
    Route30 q 8 (km8 q) (mm8 q) j.val ∧ Route30 q 4 (km4 q) (mm4 q) j.val ∧
    Route30 q 2 (km2 q) (mm2 q) j.val ∧ Route30 q 1 (km1 q) (mm1 q) j.val := by
  intro j
  have h := List.all_eq_true.mp (routes2_bool hm) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at h
  exact ⟨route2_of_bool h.1.1.1.1.1, route2_of_bool h.1.1.1.1.2, route2_of_bool h.1.1.1.2,
    route2_of_bool h.1.1.2, route2_of_bool h.1.2, route2_of_bool h.2⟩

private theorem pick_pow2 (m j : ℕ) : 2 ^ j &&& m = if m.testBit j then 2 ^ j else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases eqn : j = t
  · subst t; cases m.testBit j <;> simp
  · cases m.testBit j <;> simp [eqn]

private theorem fullbit2 {p n m i j : ℕ} (pp : 0 < p) (mm : m < 2 ^ p) (hi : i < n) (hj : j < p) :
    (ones p n * m).testBit (p * i + j) = m.testBit j := by
  rw [constant_eq _ _ _ pp, word_testBit _ (fun _ _ => mm) hi hj]

private theorem stage_power2 {q k km mm j n i : ℕ} (qp : 0 < q) (hi : i < n) (h : Route30 q k km mm j) :
    applyStep2 q (ones (8 * q) n) k (2 ^ (8 * q * i + position (2 * k) j)) km mm =
      2 ^ (8 * q * i + position k j) := by
  let p := 8 * q; let a := position (2 * k) j; let b := position k j
  have pp : 0 < p := by dsimp [p]; omega
  obtain ⟨ha, hb, hkm, hmm, hact, hno⟩ := h
  change applyStep2 q (ones p n) k (2 ^ (p * i + a)) km mm = 2 ^ (p * i + b)
  by_cases act : k < q
  · rw [applyStep2, ite_eq_left act, pick_pow2, pick_pow2, fullbit2 pp hkm hi ha, fullbit2 pp hmm hi ha]
    rcases hact act with ⟨same, hk1, hm0⟩ | ⟨same, hk0, hm1⟩
    · simp only [hk1, hm0, Bool.false_eq_true, ite_true, ite_false, Nat.zero_shiftLeft, Nat.or_zero]
      exact congrArg (fun t => 2 ^ (p * i + t)) same.symm
    · simp only [hk0, hm1, Bool.false_eq_true, ite_false, ite_true, Nat.zero_or, Nat.shiftLeft_eq, ← pow_add, Nat.add_assoc]
      exact congrArg (fun t => 2 ^ (p * i + t)) same.symm
  · rw [applyStep2, ite_eq_right act]
    exact congrArg (fun t => 2 ^ (p * i + t)) (hno act).symm

private theorem sw_basis2 {q n i j : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hi : i < n) (hj : j < q) :
    swBits2 q (ones (8 * q) n) (2 ^ (8 * q * i + j)) = 2 ^ (8 * q * i + 8 * j) := by
  have qp : 0 < q := by omega
  have small : j < 64 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, b, c, d, e, f⟩ := routes2 hm ⟨j, hj⟩
  have first : position 64 j = j := by rw [position, Nat.div_eq_of_lt small, small_mod small]; omega
  have last : position 1 j = 8 * j := by have z : Nat.mod j 1 = 0 := Nat.mod_one _; simp [position, z]
  rw [swBits2, ← first, stage_power2 qp hi a, stage_power2 qp hi b, stage_power2 qp hi c,
    stage_power2 qp hi d, stage_power2 qp hi e, stage_power2 qp hi f, last, first]

private theorem sw_shl_or (u v s : ℕ) : (u ||| v) <<< s = (u <<< s) ||| (v <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem applyStep2_or (q op k km mm u v : ℕ) :
    applyStep2 q op k (u ||| v) km mm = applyStep2 q op k u km mm ||| applyStep2 q op k v km mm := by
  by_cases h : k < q
  · simp only [applyStep2, ite_eq_left h, Nat.and_or_distrib_right, sw_shl_or]
    ac_rfl
  · simp [applyStep2, h]

private theorem swBits2_or (q op u v : ℕ) : swBits2 q op (u ||| v) = swBits2 q op u ||| swBits2 q op v := by
  simp only [swBits2, applyStep2_or]

private theorem swBits2_zero (q op : ℕ) : swBits2 q op 0 = 0 := by
  have az (k km mm : ℕ) : applyStep2 q op k 0 km mm = 0 := by by_cases h : k < q <;> simp [applyStep2, h]
  simp only [swBits2, az]

private theorem append_or2 {w k : ℕ} (f : ℕ → ℕ) (fit : Fits w k f) :
    packed w (k + 1) f = packed w k f ||| (f k <<< (w * k)) := by
  have low := packed_lt _ _ _ fit
  have plus : packed w k f + (f k <<< (w * k)) = packed w k f ||| (f k <<< (w * k)) := by
    rw [show packed w k f + (f k <<< (w * k)) = 2 ^ (w * k) * f k + packed w k f by rw [Nat.shiftLeft_eq]; ring]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_mul_add _ low, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < w * k
    · simp [h, show ¬w * k ≤ j by omega]
    · have z := Nat.testBit_lt_two_pow (low.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w * k ≤ j)))
      simp [h, z, show w * k ≤ j by omega]
  apply Eq.trans _ plus
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

private theorem sw_matrix2 {q n : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (f : ℕ → ℕ → ℕ) (fit : ∀ i < n, Fits 1 q (f i)) :
    swBits2 q (ones (8 * q) n) (packed (8 * q) n (fun i => packed 1 q (f i))) =
      packed (8 * q) n (fun i => packed 8 q (f i)) := by
  let p := 8 * q; let op := ones p n
  have wide (i : ℕ) (hi : i < n) : Fits 8 q (f i) := fun c hc => (fit i hi c hc).trans_le (by decide)
  have row (i t : ℕ) (hi : i < n) (ht : t ≤ q) :
      swBits2 q op ((packed 1 t (f i)) <<< (p * i)) = (packed 8 t (f i)) <<< (p * i) := by
    induction t with
    | zero => simp [packed, word, swBits2_zero]
    | succ t ih =>
      rw [append_or2 _ (fun c hc => fit i hi c (by omega)), append_or2 _ (fun c hc => wide i hi c (by omega)),
        sw_shl_or, sw_shl_or, swBits2_or, ih (by omega)]
      apply congrArg (fun x => (packed 8 t (f i) <<< (p * i)) ||| x)
      have bound : f i t < 2 := fit i hi t (by omega)
      rcases (show f i t = 0 ∨ f i t = 1 by omega) with hu | hu
      · simp [hu, swBits2_zero]
      · simpa only [hu, Nat.one_mul, Nat.one_shiftLeft, Nat.shiftLeft_eq, ← pow_add, Nat.add_comm t (p * i),
          Nat.add_comm (8 * t) (p * i)] using sw_basis2 (n := n) (i := i) (j := t) hm hi (by omega)
  have low (i : ℕ) (hi : i < n) : packed 1 q (f i) < 2 ^ p :=
    (packed_lt 1 q _ (fit i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have out (i : ℕ) (hi : i < n) : packed 8 q (f i) < 2 ^ p := packed_lt 8 q _ (wide i hi)
  have all (t : ℕ) (cap : t ≤ n) :
      swBits2 q op (packed p t (fun i => packed 1 q (f i))) = packed p t (fun i => packed 8 q (f i)) := by
    induction t with
    | zero => simp [packed, word, swBits2_zero]
    | succ t ih =>
      rw [append_or2 _ (fun i hi => low i (by omega)), append_or2 _ (fun i hi => out i (by omega)),
        swBits2_or, ih (by omega), row t q (by omega) le_rfl]
  exact all n le_rfl

private theorem sw_cap_le {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (ok : SmallWindow.cap q a = true) : ∀ i < 2 ^ g, f (i + 1) - f i ≤ q := by
  let n := 2 ^ g; let gap := fun i => f (i + 1) - f i
  have delta := SingleGap.gap_word a
  have ql : q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change SieveBank.fitsBand g (q + 49) (SieveBank.nextCuts g a.edges a.last - a.edges) = true at ok
  rw [delta] at ok
  simp only [SieveBank.fitsBand, Nat.one_shiftLeft, beq_iff_eq, Nat.add_sub_cancel] at ok
  change (ones 96 n * 2 ^ 95 + ones 96 n * q - packed 96 n gap) &&& _ = _ at ok
  rw [constant_eq 96 n q (by decide)] at ok
  intro i hi
  exact tagged_le (by decide : 0 < 96) gap (fun _ => q)
    (fun j hj => (Nat.sub_le ..).trans_lt ((a.bound (j + 1) (by omega)).trans_lt (by decide)))
    (fun _ _ => ql.trans_lt (by decide)) ok hi

private theorem sw_binary {q v : ℕ} (fit : v < 2 ^ q) : packed 1 q (SmallWindow.digit v) = v := by
  have df : Fits 1 q (SmallWindow.digit v) := fun j _ => by unfold SmallWindow.digit indicator; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < q
  · have eqn := word_testBit (SmallWindow.digit v) df hj (by decide : 0 < 1)
    simp only [Nat.one_mul, Nat.add_zero] at eqn; rw [eqn]
    cases e : v.testBit j <;> simp [SmallWindow.digit, indicator, e]
  · have bound := packed_lt 1 q _ df; rw [Nat.one_mul] at bound
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ j)
    rw [Nat.testBit_lt_two_pow (bound.trans_le pow), Nat.testBit_lt_two_pow (fit.trans_le pow)]

private theorem sw_assign {q w s d j : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (qp : 0 < q) (hj : j < q)
    (len : d ≤ q) (wide : d + 49 ≤ w) :
    SmallWindow.digit (payload w s 0 d) j = countCell q s d (Nat.mod ((s + 1) + j) q) := by
  have res_idx : residue q (Nat.mod (j + 1) q) = j := by
    have h : ∀ t : Fin q, residue q (Nat.mod (t.val + 1) q) = t.val := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact h ⟨j, hj⟩
  have actual := RotateRows.window_at (s := s) (b := 1) (a := Nat.mod (j + 1) q) qp (by omega) wide
  have ow : window q 1 j (payload w s 0 d) = SmallWindow.digit (payload w s 0 d) j := by
    rw [window, card_filter, sum_range_one]
    cases h : (payload w s 0 d).testBit j <;> simp [window, SmallWindow.digit, indicator, h]
  rw [res_idx, ow] at actual
  have e : Nat.mod (s + Nat.mod (j + 1) q) q = Nat.mod (s + (j + 1)) q := Nat.add_mod_mod ..
  simpa only [e, show s + (j + 1) = s + 1 + j by omega] using actual

theorem swProject2_eq {q g : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (a : SharedBand.Block g f)
    (checked : SmallWindow.cap q a = true) :
    swProject2 q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let p := 8 * q
  let gap := fun i => f (i + 1) - f i
  let pay := fun i => payload a.width (f i) 0 (gap i)
  let rem := fun i => Nat.mod (f i + 1) q
  let flags := fun i => SmallWindow.digit (pay i)
  have ql : 0 < q ∧ q ≤ 51 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp := ql.1; have pp : 0 < p := by dsimp [p]; omega
  have l := sw_cap_le hm a checked
  have width := a.minWidth
  have small (i : ℕ) (hi : i < n) : pay i < 2 ^ q :=
    (payload_lt (Nat.zero_le _) (a.span i hi)).trans_le (Nat.pow_le_pow_right (by decide) (l i hi))
  have input_fit : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [gap]; omega)
  have out_fit : Fits p n pay := fun i hi => (small i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have ro (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (ro i).trans_le (ql.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (ro i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q ≤ p)))
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have inc : a.edges + ones 96 n = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, ones_eq _ _ (by decide), pack_add]
  have addr : remainder q (SieveBank.mu q) (ones 96 n) (a.edges + ones 96 n) = packed 96 n rem := by
    rw [inc]; apply SingleGap.next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i hi.le; omega
  have lift : packed p n pay = packed p n (fun i => packed 1 q (flags i)) :=
    pack_congr _ _ (fun i hi => (sw_binary (small i hi)).symm)
  have vf : ∀ i < n, Fits 1 q (flags i) := fun i _ j _ => by unfold flags SmallWindow.digit indicator; split <;> decide
  have wide : ∀ i < n, Fits 8 q (flags i) := fun i hi c hc => (vf i hi c hc).trans_le (by decide)
  have rot := orbit_eq qp rem (fun i _ => ro i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans
      (Nat.log2_self_le qp.ne')) flags wide
  have answer (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (flags i) c = countCell q (f i) (gap i) c := by
    rw [small_mod ((ro i).trans Nat.lt_log2_self), cycle]
    exact (sw_assign hm qp (Nat.mod_lt _ qp) (l i hi) (a.span i hi)).trans
      (congrArg (countCell q (f i) (gap i)) (absolute_class qp hc (f i + 1)))
  simp only [swProject2, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [addr, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay input_fit out_fit, lift, sw_matrix2 hm flags vf, rot]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => answer i c hi hc))

noncomputable def restoreSmallWindow2 {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : SmallModAP.HistBank30.DirectMod q)
    (a : SharedBand.Block g f) (checked : SmallWindow.cap q a = true) (hc : ncycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (swProject2 q a))) : SharedBand.Cache (F (projected2 q a)) := by
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ok := sw_cap_le hm a checked
  have same := (swProject2_eq hm a checked).trans
    (projected2_eq hm a hc (fun i hi => by have := ok i hi; omega)).symm
  exact ⟨v.val, v.property.trans (congrArg (fun x => Nat.mul (F x) 1) same)⟩

-- 4d. FastRows30 (reusing PrimePowerAP.FastRows.swaps and Transpose!)
def degree30 (q : ℕ) := if q = 15 then 4 else if q = 21 then 5 else 6

set_option maxHeartbeats 0 in
private theorem swaps_table30 {q : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) : ∀ k < 8,
    ValidL (3 + degree30 q + (8 + k)) (swaps (degree30 q) (8 + k)) ∧
    ∀ i < 3 + degree30 q + (8 + k), rho (swaps (degree30 q) (8 + k)) i = target (8 + k) (degree30 q) i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ValidL <;> decide +kernel

def permute30 (q k x : ℕ) := Transpose.matrix (8 + k) (degree30 q) q (swaps (degree30 q) (8 + k)) x
def classWord2 (q k w a x : ℕ) := spread (8 + k) 8 w (Transpose.row (8 + k) a x) (8 + k)

private theorem class2_eq {q k c w : ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hk : k < 8) (hc : c < q) (lw : 8 ≤ w)
    (f : ℕ → ℕ → ℕ) (fit : ∀ i < 2 ^ (8 + k), Fits 8 q (f i)) :
    classWord2 q k w c (permute30 q k (packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (f i)))) =
      packed w (2 ^ (8 + k)) (fun i => f i c) := by
  have cap : q ≤ 2 ^ (degree30 q) := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨valid, perm⟩ := swaps_table30 hm k hk
  rw [classWord2, permute30, Transpose.column (by omega : 0 < q) cap hc _ valid perm f fit,
    spread_eq (by decide : 0 < 8) lw _ _ (fun i hi => fit i hi c hc)]

noncomputable def fromBand2 {q k t : ℕ} {f : ℕ → ℕ} (hm : SmallModAP.HistBank30.DirectMod q) (hk : k < 8)
    (a : SharedBand.Block (8 + k) f) (h : ∀ i, f i = e30 q (startBinAt30 q t + i))
    (mat : SharedBand.Cache (permute30 q k (projected2 q a)))
    (cap : ncycles q a.width ≤ 256) : Block30 q k t where
  data w r := classWord2 q k w r mat.val
  correct w lo _ c hc := by
    let j := startBinAt30 q t
    have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have first : SmallModAP.baseBin q ≤ j := by dsimp [j, startBinAt30]; omega
    have small (i : ℕ) : f (i + 1) - f i ≤ 250 * q := by
      rw [h, h]; simpa only [Nat.add_assoc] using gap30_direct hm (j + i)
    let entries := fun i => countCell q (f i) (f (i + 1) - f i)
    have rawEq : projected2 q a = packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (entries i)) :=
      projected2_eq hm a cap (fun i _ => small i)
    have fit (i : ℕ) (_ : i < 2 ^ (8 + k)) : Fits 8 q (entries i) := fun c _ =>
      (count_cap qp (small i) (f i) c).trans_lt (by decide)
    have size : 2 ^ (8 + k) = 256 * 2 ^ k := by rw [pow_add]; rfl
    rw [SharedBand.value mat, rawEq, class2_eq hm hk hc lo entries fit, ← size]
    apply pack_congr; intro i _
    dsimp only [entries]
    rw [h, h, hist30_eq hc (edge_gt_one30 (direct_good hm) (show SmallModAP.baseBin q ≤ j + i by omega))]
    simp only [j, Nat.add_assoc]

theorem e_group2 {q r : ℕ} (rpos : 0 < r) (hr : (Mesh.rate 9 : ℕ) = r * (SmallModAP.rate q : ℕ))
    (hb : Mesh.baseBin 9 = r * SmallModAP.baseBin q) (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (r * t) + r * i) = e30 q (startBinAt30 q t + i) :=
  SharedBand.e_group (p := 9) (q := SmallModAP.refMod q) (r := r) rpos hr hb t i

end SmallModAP.CompositeBand
