import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgePages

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

