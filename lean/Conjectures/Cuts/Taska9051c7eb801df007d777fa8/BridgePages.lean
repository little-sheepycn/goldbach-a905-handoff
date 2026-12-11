import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeNode

-- ============================================================================
-- 2. CellPages2, CubicEnvelope2, RangeEnvelope2, KnotGrid2
-- ============================================================================
namespace SmallModAP.CellPages2
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.Thresholds PrimePowerAP.CellPages
open PrimePowerAP.KnotGrid PrimePowerAP.CubicEnvelope PrimePowerAP.GridTree PrimePowerAP.AffineEdges
open PrimePowerAP.RangeEnvelope PrimePowerAP.DistinctRegisters PrimePowerAP.FastEnd
open SmallModAP.Group30 SmallModAP.SignedRows30 SmallModAP.NodeCert2 SmallModAP.CellCheck2

def staticPart2 {q : ℕ} (t : Table (SmallModAP.refMod q)) (x j : ℕ) :=
  let s := t.data (x / cap)
  enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)

private theorem splitBox2 {q a x j : ℕ} (hm : SmallModAP.Good q)
    (t : Table (SmallModAP.refMod q)) (hx : x ≤ 9500000000000) (hj : logBin (SmallModAP.rate q) x = j) :
    (box2 q a x).lo = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).lo + (staticPart2 t x j).lo ∧
    (box2 q a x).hi = (SmallModAP.fac q : ℤ) * (ShortInt.shortBox (SmallModAP.rate q) q cap a j).hi + (staticPart2 t x j).hi := by
  have hb : x / cap ≤ 9500 := Nat.div_le_div_right hx
  have bc := (SmallModAP.pin_constants hm).2.1
  let s := record (SmallModAP.rate q) (x / cap)
  have cen : centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s = Center.center (SmallModAP.rate q) cap x := by
    rw [← hj, ← bc]; exact center_use (SmallModAP.rate q) cap x
  have nz : s.nz = (Long.nonzeroDivs cap x).card := nz_use (SmallModAP.rate q) cap x
  simp only [box2, hj, staticPart2]
  have tc : t.data (x / cap) = s := t.correct _ hb
  rw [tc]
  change _ = _ + (enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)).lo ∧
    _ = _ + (enclosure30 q j s.nz ⟨0, 0⟩ (centerUse (SmallModAP.rate q) cap x j (SmallModAP.capBin q) s)).hi
  rw [cen, nz]
  simp only [enclosure30, mul_zero, zero_add]
  constructor <;> ring

structure Certificate30 (q i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low : ℤ) - bias ≤ (ShortInt.shortBox (SmallModAP.rate q) q cap a (SmallModAP.nodeBin q i)).lo) →
    ((ShortInt.shortBox (SmallModAP.rate q) q cap a (SmallModAP.nodeBin q (i + 1))).hi ≤ (high : ℤ) - bias) →
    checked2 q a i

private theorem test_mono2 {h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ 3361 * (j + 1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : CellCheck.test h d r j l u (f * a + cl) (f * b + cu) = true) :
    CellCheck.test h d r j l u (f * sl + cl) (f * su + cu) = true := by
  simp only [CellCheck.test, decide_eq_true_eq] at ok ⊢
  have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hf) hh
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hf) hh
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p1]) hj).trans ok.1
  · exact (mul_le_mul_of_nonneg_right (by linarith only [p2]) hj).trans ok.2

structure Entry2 (q i : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_lt : lo < limit
  hi_lt : hi < limit
  correct : Certificate30 q i lo hi

structure Grid2 (q s n : ℕ) where
  lo : ℕ
  hi : ℕ
  entry : (i : ℕ) → i < n → Entry2 q (s + i)
  lowfun : ℕ → ℕ
  highfun : ℕ → ℕ
  low_ok : ∀ i (h : i < n), lowfun i = (entry i h).lo
  high_ok : ∀ i (h : i < n), highfun i = (entry i h).hi
  lo_eq : lo = packed (4 * SmallModAP.width q) n lowfun
  hi_eq : hi = packed (4 * SmallModAP.width q) n highfun

def check2 {q : ℕ} (G : Grid2 q 0 (SmallModAP.cellCount q)) (F : Family30 q) (c : ℕ) :=
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  let b := ones w n * bias
  pageTest w n (G.lo + cut w n 0 (aggregate30 F c false true))
    (b + cut w n 0 (aggregate30 F c false false)) &&
  pageTest w n (b + cut w n 1 (aggregate30 F c true false))
    (G.hi + cut w n 1 (aggregate30 F c true true))

theorem sound2 {q c : ℕ} (hm : SmallModAP.Good q) (hc : c < size q)
    (G : Grid2 q 0 (SmallModAP.cellCount q)) (F : Family30 q)
    (ok : check2 G F c = true) (i : ℕ) (hi : i < SmallModAP.cellCount q) :
    checked2 q (res q c) i := by
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  let a := res q c
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have pos : 0 < w := by omega
  have maxv : limit + 1408 * NodeMoments.rowCap < 2 ^ (w - 1) :=
    lt_of_lt_of_le (by decide : limit + 1408 * NodeMoments.rowCap < 2 ^ 95)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have bsmall : bias ≤ limit := by decide
  have cap' (j : ℕ) (hj : j ≤ n) (u m : Bool) := atNode30_le hm hc hj F u m
  have ww : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have fit (u m : Bool) : Fits w (n + 1) (fun j => atNode30 q a j u m) :=
    fun j hj => lt_of_le_of_lt (cap' j (by omega) u m) (by omega)
  have clip (s : ℕ) (hs : s ≤ 1) (u m : Bool) :
      cut w n s (aggregate30 F c u m) = packed w n (fun j => atNode30 q a (s + j) u m) := by
    rw [aggregate30_eq hm hc, cut_eq _ (fit u m) (by omega)]
  have boundsA (j : ℕ) (hj : j < n) : G.lowfun j < limit := (G.low_ok j hj) ▸ (G.entry j hj).lo_lt
  have boundsB (j : ℕ) (hj : j < n) : G.highfun j < limit := (G.high_ok j hj) ▸ (G.entry j hj).hi_lt
  change (CellPages.pageTest w n _ _ && CellPages.pageTest w n _ _) = true at ok
  rw [Bool.and_eq_true_iff] at ok
  obtain ⟨left, right⟩ := ok
  simp only [CellPages.pageTest, beq_iff_eq, Nat.one_shiftLeft] at left right
  change ((ones w n * 2 ^ (w - 1) + (ones w n * bias + cut w n 0 (aggregate30 F c false false)) -
    (G.lo + cut w n 0 (aggregate30 F c false true))) &&& _) = _ at left
  change ((ones w n * 2 ^ (w - 1) + (G.hi + cut w n 1 (aggregate30 F c true true)) -
    (ones w n * bias + cut w n 1 (aggregate30 F c true false))) &&& _) = _ at right
  rw [G.lo_eq, clip 0 (by decide), clip 0 (by decide), constant_eq w n bias pos, pack_add, pack_add] at left
  rw [G.hi_eq, clip 1 (by decide), clip 1 (by decide), constant_eq w n bias pos, pack_add, pack_add] at right
  have l := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add (boundsA j hj).le (cap' (0 + j) (by omega) false true)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add bsmall (cap' (0 + j) (by omega) false false)).trans_lt maxv) left hi
  have u := tagged_le pos _ _
    (fun j hj => (Nat.add_le_add bsmall (cap' (1 + j) (by omega) true false)).trans_lt maxv)
    (fun j hj => (Nat.add_le_add (boundsB j hj).le (cap' (1 + j) (by omega) true true)).trans_lt maxv) right hi
  simp only [G.low_ok i hi, G.high_ok i hi, Nat.zero_add, Nat.add_comm 1] at l u
  have transport {j k lo up : ℕ} (h : j = k) (c : Certificate30 q j lo up) : Certificate30 q k lo up := h ▸ c
  have cert := transport (Nat.zero_add i) (G.entry i hi).correct
  apply cert.valid a
  · have S := signed30 hm a i false
    simp only [Bool.false_eq_true, ite_false] at S; rw [← S]; dsimp only [a]; omega
  · have S := signed30 hm a (i + 1) true
    simp only [ite_true] at S; rw [← S]; dsimp only [a]; omega

def baseline30 (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  CubicEnvelope.baseline (SmallModAP.refMod q) s upper

def model2 (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (SmallModAP.rate q : ℕ)
  let f : ℤ := SmallModAP.fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := SmallModAP.allowance q
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baseline30 q s true) + 840 * f * (s.nz * d + 13) * (j + 1)
    else f * sh + 840 * h * (x * (s.il * (j - r)) - baseline30 q s false) - 840 * f * s.nz * d * (j + 1)

theorem model2_eq {q x j : ℕ} (t : Table (SmallModAP.refMod q)) (s : Reg) (which : Bool) (sh : ℤ)
    (eqn : t.data (x / cap) = s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model2 q s which x j sh = (SmallModAP.fac q : ℤ) * sh +
      (if which then (staticPart2 t x j).hi else (staticPart2 t x j).lo) := by
  have pos : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0 : ℤ) ≤ (cap : ℤ) * Center.F := by decide
  cases which <;>
    simp only [model2, staticPart2, eqn, enclosure30, centerUse, baseline30, CubicEnvelope.baseline,
      SmallModAP.rate, SmallModAP.capBin, sub, add, neg, point, posProd, times,
      il, iu, cp, pos, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add] <;> ring

theorem model2_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((SmallModAP.rate q : ℕ) : ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model2 q s upper x j sh ≤ model2 q s upper y j sh := by
  have h : (0 : ℤ) ≤ 840 * Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j + 1 - ((SmallModAP.rate q : ℕ) : ℤ) by omega))
  cases upper <;> simp only [model2, Bool.false_eq_true, ite_false, ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline30 q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline30 q s true)) h]

def margin2 (q : ℕ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := SmallModAP.den q
  let h : ℤ := q.totient
  let r : ℤ := (SmallModAP.rate q : ℕ)
  let j := start + 4 * i
  let cost := 3361 * (j + 5)
  let budget := d * h * val l i * r
  if upper then budget - (h * model2 q s true (val u i) (j + 4) (val short i) - val l i * d) * cost
    else budget - (val u i * d - h * model2 q s false (val l i) j (val short i)) * cost

theorem margin2_poly (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    polynomial (coefficients (margin2 q s upper l u sh start)) i = 6 * margin2 q s upper l u sh start i := by
  cases upper <;> simp only [polynomial, coefficients, margin2, model2, val, Bool.false_eq_true, ite_false, ite_true] <;> ring

def nodeTerms2 (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := SmallModAP.fac q
  let H : ℤ := 840 * Rank.numerator
  let R : ℤ := (SmallModAP.rate q : ℕ)
  let offset : ℤ := if upper then start + 5 else start + 1
  let j := if upper then start + 5 - R else start - R
  let w := H * (if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840 * f * (s.nz * (SmallModAP.allowance q : ℤ) + 13)
    else -(840 * f * s.nz * (SmallModAP.allowance q))
  ⟨f * sh.first + w * x.first * j - H * baseline30 q s upper + correction * offset,
   f * sh.step + w * (4 * x.first + x.step * j) + 4 * correction,
   4 * w * x.step⟩

def coefficientsAt2 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := SmallModAP.den q
  let h : ℤ := q.totient
  let budget := d * h * ((SmallModAP.rate q : ℕ) : ℤ)
  let j := start + 5
  let v := nodeTerms2 q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h * v.a - l.first * d, h * v.b - l.step * d, h * v.c⟩ : Quad)
    else ⟨u.first * d - h * v.a, u.step * d - h * v.b, -(h * v.c)⟩
  ⟨6 * (budget * l.first - 3361 * j * r.a),
   6 * (budget * l.step - 3361 * (j * r.b + 4 * r.a)),
   -(6 * 3361 * (j * r.c + 4 * r.b)),
   -(6 * 3361 * 4 * r.c)⟩

theorem coefficientsAt2_eq (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (j : ℤ) :
    coefficientsAt2 q s upper l u sh j = coefficients (margin2 q s upper l u sh j) := by
  cases upper <;>
    simp only [coefficientsAt2, nodeTerms2, coefficients, margin2, model2, val, ite_true, ite_false, Bool.false_eq_true] <;>
    congr 1 <;> ring

def cubicTest2 (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt2 q s upper l u sh start) n)

theorem cubicTest2_ok {q n i : ℕ} (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : cubicTest2 q s u l h sh j n = true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin2 q s u l h sh j i := by
  obtain ⟨small, big, v⟩ := of_decide_eq_true ok
  rw [coefficientsAt2_eq] at v
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [margin2_poly] at z
  exact ⟨small, big, by omega⟩

private theorem extremal2 {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d * h * l * r - (u * d - h * lo) * k) (b : 0 ≤ d * h * l * r - (h * hi - l * d) * k) :
    (y * d - h * actL) * k ≤ d * h * x * r ∧ (h * actU - x * d) * k ≤ d * h * x * r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost), riskU.trans ((sub_nonneg.mp b).trans cost)⟩

def rangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :=
  let rq := SmallModAP.refMod q
  let lo := RangeEnvelope.first rq s
  let up := RangeEnvelope.last rq s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 9500000000000 ∧ (SmallModAP.rate q : ℕ) ≤ SmallModAP.nodeBin q s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      let v := t.data (start + i)
      cubicTest2 q v false (lowerLine rq s) (upperLine rq s n) (shortLine K s false) (SmallModAP.nodeBin q s) (n - 1) &&
      cubicTest2 q v true (lowerLine rq s) (upperLine rq s n) (shortLine K s true) (SmallModAP.nodeBin q s) (n - 1))

def fastRangeTests2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :=
  let rq := SmallModAP.refMod q
  ClassProduct.force (FastEnd.value rq (SmallModAP.nodeBin q s)) fun a =>
  ClassProduct.force (FastEnd.value rq (SmallModAP.nodeBin q (s + n))) fun b =>
  ClassProduct.force (downStep rq a) fun d =>
  ClassProduct.force (upStep rq b) fun e =>
  ClassProduct.force (K (s / 64)) fun v =>
  let lo := a - 1
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := SmallModAP.nodeBin q s
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ 9500000000000 ∧ (SmallModAP.rate q : ℕ) ≤ j) &&
    DistinctRegisters.rows t start (stop + 1 - start) (fun reg =>
      cubicTest2 q reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTest2 q reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTests2_eq (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (s n : ℕ) :
    fastRangeTests2 q K t s n = rangeTests2 q K t s n := by
  simp only [fastRangeTests2, DistinctRegisters.rows_eq, ClassProduct.force_eq, FastEnd.value_eq]
  rfl

def extent2 (q p : ℕ) := min 64 (SmallModAP.cellCount q - 64 * p)

def pageTest2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (p n : ℕ) :=
  (List.range n).all fun j => fastRangeTests2 q K t (64 * (p + j)) (extent2 q (p + j))

abbrev PageOK2 (q : ℕ) (K : ℕ → ℕ) (t : Table (SmallModAP.refMod q)) (p n : ℕ) :=
  ∀ j, p ≤ j → j < p + n → rangeTests2 q K t (64 * j) (extent2 q j) = true

theorem page_ok2 {q p n : ℕ} {K : ℕ → ℕ} {t : Table (SmallModAP.refMod q)}
    (ok : pageTest2 q K t p n = true) : PageOK2 q K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTests2_eq, Nat.add_sub_of_le lo] using v

theorem page_join2 {q s n m : ℕ} {K : ℕ → ℕ} {t : Table (SmallModAP.refMod q)}
    (l : PageOK2 q K t s n) (r : PageOK2 q K t (s + n) m) : PageOK2 q K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

private theorem rangeTests2_sound {q s n i : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : Table (SmallModAP.refMod q))
    (facts : ∀ k ≤ n, EdgeFacts (SmallModAP.refMod q) (SmallModAP.nodeBin q (s + k)))
    (ok : rangeTests2 q K t s n = true) (hi : i < n) :
    Certificate30 q (s + i) (level K false (s + i)) (level K true (s + i)) := by
  have hrq := SmallModAP.refGood hm
  simp only [rangeTests2, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := Mesh.node (SmallModAP.refMod q) (s + i)
  let y := Mesh.node (SmallModAP.refMod q) (s + (i + 1))
  let jl := SmallModAP.nodeBin q (s + i)
  let ju := SmallModAP.nodeBin q (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := AffineEdges.bounds hrq facts k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : RangeEnvelope.first (SmallModAP.refMod q) s ≤ Mesh.node (SmallModAP.refMod q) (s + k) ∧
      Mesh.node (SmallModAP.refMod q) (s + k) ≤ RangeEnvelope.last (SmallModAP.refMod q) s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : RangeEnvelope.first (SmallModAP.refMod q) s ≤ z ∧ z ≤ RangeEnvelope.last (SmallModAP.refMod q) s n) :=
    List.all_eq_true.mp table (z / cap - RangeEnvelope.first (SmallModAP.refMod q) s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : RangeEnvelope.first (SmallModAP.refMod q) s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : RangeEnvelope.first (SmallModAP.refMod q) s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTest2_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTest2_ok _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (SmallModAP.nodeBin q s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, SmallModAP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, SmallModAP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [margin2, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, shortLine_eq _ _ inside hi] at lo up
  have lower : val (lowerLine (SmallModAP.refMod q) s) i ≤ (x : ℤ) := by
    simpa only [lowerLine, RangeEnvelope.first, val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using
      (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ val (upperLine (SmallModAP.refMod q) s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [upperLine, val, y]; linarith only [z]
  have rl : ((SmallModAP.rate q : ℕ) : ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show SmallModAP.nodeBin q s ≤ jl by dsimp [jl, SmallModAP.nodeBin]; omega)
  have ru : ((SmallModAP.rate q : ℕ) : ℤ) ≤ ju := by omega
  have l := model2_mono (t.data (x / cap)) false _ _ _ ((level K false (s + i) : ℤ) - bias) lower rl la lb
  have u := model2_mono (t.data (y / cap)) true _ _ _ ((level K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [model2_eq t _ false _ rfl la lb] at l
  rw [model2_eq t _ true _ rfl ua ub] at u
  have finals := extremal2 (h := (q.totient : ℤ)) (d := (SmallModAP.den q : ℤ)) (r := ((SmallModAP.rate q : ℕ) : ℤ))
    (k := 3361 * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) (by positivity) lower upper l u lo up
  have pl := facts i hi.le
  have pu := facts (i + 1) hi
  have el : endAt (SmallModAP.refMod q) jl = x := posNode_eq (SmallModAP.refMod q) (s + i)
  have eu : endAt (SmallModAP.refMod q) ju = y := posNode_eq (SmallModAP.refMod q) (s + (i + 1))
  have bl : logBin (SmallModAP.rate q) x = jl := by rw [← el]; exact pl.bin
  have bu : logBin (SmallModAP.rate q) y = ju := by rw [← eu]; exact pu.bin
  have xy : x ≤ y := by
    rw [← el, ← eu, pl.edge, pu.edge]
    exact TileEdges.ideal_mono _ (by dsimp [jl, ju, SmallModAP.nodeBin]; omega)
  have htest : CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) ju x y
      ((SmallModAP.fac q : ℤ) * ((level K false (s + i) : ℤ) - bias) + (staticPart2 t x jl).lo)
      ((SmallModAP.fac q : ℤ) * ((level K true (s + i) : ℤ) - bias) + (staticPart2 t y ju).hi) = true := by
    simp only [CellCheck.test, decide_eq_true_eq]; exact finals
  constructor
  intro a hlo hhi
  have hx_le : x ≤ 9500000000000 := xy.trans (B.2.trans top)
  have hy_le : y ≤ 9500000000000 := B.2.trans top
  have sbl := (splitBox2 (a := a) hm t hx_le bl).1
  have sbu := (splitBox2 (a := a) hm t hy_le bu).2
  have hok := test_mono2 (by positivity : (0 : ℤ) ≤ SmallModAP.fac q)
    (by positivity : (0 : ℤ) ≤ q.totient) (by positivity : (0 : ℤ) ≤ 3361 * ((ju : ℤ) + 1))
    hlo hhi htest
  unfold checked2
  rw [SmallModAP.node_eq_ref hm, SmallModAP.node_eq_ref hm]
  have hsi : s + i + 1 = s + (i + 1) := by omega
  rw [hsi]
  refine ⟨ge.trans A.1, xy, hy_le, ?_⟩
  change CellCheck.test q.totient (SmallModAP.den q) (SmallModAP.rate q : ℕ) (logBin (SmallModAP.rate q) y) x y
    (box2 q a x).lo (box2 q a y).hi = true
  rw [bu, sbl, sbu]
  exact hok

noncomputable def knotGrid2 {q : ℕ} (hm : SmallModAP.Good q) (K : ℕ → ℕ)
    (t : Table (SmallModAP.refMod q))
    (pins : Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1))
    (all : PageOK2 q K t 0 ((SmallModAP.cellCount q + 63) / 64)) :
    Grid2 q 0 (SmallModAP.cellCount q) := by
  let w := 4 * SmallModAP.width q
  let n := SmallModAP.cellCount q
  have wp : 96 ≤ w := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have length : n ≤ 64 * 2 ^ 13 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let count := (n + 63) / 64
  have pages : count ≤ 2 ^ 13 := by dsimp [count]; omega
  have cells : n ≤ 64 * count := by dsimp [count]; omega
  let value := fun u => cut w n 0 (prefixWords w K u 13 0 count)
  have word (u : Bool) : value u = packed w n (level K u) := by
    dsimp only [value]
    rw [prefixWords_eq (by omega : 0 < w) K u 13 0 count pages, cut_eq]
    · simp
    · intro i _
      exact (bounded K u _).trans_le (le_trans (by decide : limit ≤ 2 ^ 96) (Nat.pow_le_pow_right (by decide) wp))
    · omega
  have idx (k : ℕ) : 4 * (KnotGrid.origin (SmallModAP.refMod q) + k) + KnotGrid.phase (SmallModAP.refMod q) = SmallModAP.nodeBin q k := by
    have d : 4 * (Mesh.startBin (SmallModAP.refMod q) / 4) + Nat.mod (Mesh.startBin (SmallModAP.refMod q)) 4 = Mesh.startBin (SmallModAP.refMod q) := Nat.div_add_mod _ _
    dsimp only [KnotGrid.origin, KnotGrid.phase, SmallModAP.nodeBin, SmallModAP.startBin]
    rw [Nat.mul_add]; omega
  have ok (i : ℕ) (hi : i < n) : Certificate30 q i (level K false i) (level K true i) := by
    let p := i / 64
    let r := Nat.mod i 64
    have hp : p < count := by dsimp [p, count]; omega
    have hrm : r < 64 := Nat.mod_lt i (by decide)
    have hdm : 64 * p + r = i := Nat.div_add_mod i 64
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr : r < extent2 q p := by dsimp [r, p, extent2]; omega
    have hfacts (k : ℕ) (hk : k ≤ extent2 q p) : EdgeFacts (SmallModAP.refMod q) (SmallModAP.nodeBin q (64 * p + k)) := by
      rw [← idx]
      have hcap : 64 * p + k ≤ n := by dsimp [p, extent2] at hk ⊢; omega
      exact pins (KnotGrid.origin (SmallModAP.refMod q) + (64 * p + k)) (by omega) (by omega)
    have hc := rangeTests2_sound hm K t hfacts gate hr
    simpa only [hdm] using hc
  let e : (i : ℕ) → i < n → Entry2 q (0 + i) := fun i h =>
    ⟨level K false i, level K true i, bounded _ _ _, bounded _ _ _, by simpa only [Nat.zero_add] using ok i h⟩
  exact ⟨value false, value true, e, level K false, level K true,
    fun _ _ => rfl, fun _ _ => rfl, word false, word true⟩

end SmallModAP.CellPages2
