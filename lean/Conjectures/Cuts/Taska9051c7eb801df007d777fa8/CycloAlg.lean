import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra

namespace SmallModAP.CycloAlg
open Finset Polynomial

abbrev Supported (d : ℕ) := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 18 ∨ d = 20 ∨ d = 28 ∨ d = 36 ∨ d = 40

def height : ℕ→ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 4
  | 6 => 2
  | 7 => 6
  | 8 => 4
  | 9 => 6
  | 10 => 4
  | 11 => 10
  | 12 => 4
  | 14 => 6
  | 15 => 8
  | 16 => 8
  | 18 => 6
  | 20 => 8
  | 28 => 12
  | 36 => 12
  | 40 => 16
  | _ => 0

def coordinateWord : ℕ→ℕ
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

def lowerCoeff : ℕ→ℕ→ℤ
  | 1,0 => -1
  | 2,0 => 1
  | 3,0 => 1
  | 3,1 => 1
  | 4,0 => 1
  | 5,0 => 1
  | 5,1 => 1
  | 5,2 => 1
  | 5,3 => 1
  | 6,0 => 1
  | 6,1 => -1
  | 7,0 => 1
  | 7,1 => 1
  | 7,2 => 1
  | 7,3 => 1
  | 7,4 => 1
  | 7,5 => 1
  | 8,0 => 1
  | 9,0 => 1
  | 9,3 => 1
  | 10,0 => 1
  | 10,1 => -1
  | 10,2 => 1
  | 10,3 => -1
  | 11,0 => 1
  | 11,1 => 1
  | 11,2 => 1
  | 11,3 => 1
  | 11,4 => 1
  | 11,5 => 1
  | 11,6 => 1
  | 11,7 => 1
  | 11,8 => 1
  | 11,9 => 1
  | 12,0 => 1
  | 12,2 => -1
  | 14,0 => 1
  | 14,1 => -1
  | 14,2 => 1
  | 14,3 => -1
  | 14,4 => 1
  | 14,5 => -1
  | 15,0 => 1
  | 15,1 => -1
  | 15,3 => 1
  | 15,4 => -1
  | 15,5 => 1
  | 15,7 => -1
  | 16,0 => 1
  | 18,0 => 1
  | 18,3 => -1
  | 20,0 => 1
  | 20,2 => -1
  | 20,4 => 1
  | 20,6 => -1
  | 28,0 => 1
  | 28,2 => -1
  | 28,4 => 1
  | 28,6 => -1
  | 28,8 => 1
  | 28,10 => -1
  | 36,0 => 1
  | 36,6 => -1
  | 40,0 => 1
  | 40,4 => -1
  | 40,8 => 1
  | 40,12 => -1
  | _,_ => 0

def digit (w k : ℕ) : ℤ :=
  (((w >>> (2*k)) &&& 1 : ℕ):ℤ)-(((w >>> (2*k+1)) &&& 1 : ℕ):ℤ)

def coord (d r e : ℕ) := digit (coordinateWord d) (r*d+Nat.mod e d)

def shifted (v : ℕ→ℤ) (r : ℕ) := if r=0 then 0 else v (r-1)

private def Recurrence (d : ℕ) : Prop :=
  (0 < d ∧ 0 < height d ∧ height d=d.totient) ∧
  (∀ t ∈ d.divisors, Supported t) ∧
  (∀ r : Fin (height d), coord d r.val 0=if r.val=0 then 1 else 0) ∧
  (∀ e : Fin d, ∀ r : Fin (height d), coord d r.val (e.val+1)=
    shifted (fun j=>coord d j e.val) r.val-lowerCoeff d r.val*coord d (height d-1) e.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem recurrence {d : ℕ} (hd : Supported d) : Recurrence d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Recurrence <;> decide +kernel

theorem order_facts {d : ℕ} (hd : Supported d) : 0 < d ∧ 0 < height d ∧ height d=d.totient :=
  (recurrence hd).1

theorem supported_divisor {d e : ℕ} (hd : Supported d) (he : e ∈ d.divisors) : Supported e :=
  (recurrence hd).2.1 e he

theorem start_coord {d r : ℕ} (hd : Supported d) (hr : r < height d) :
    coord d r 0=if r=0 then 1 else 0 := (recurrence hd).2.2.1 ⟨r,hr⟩

theorem coord_mod {m d : ℕ} (hd : d ∣ m) (r e : ℕ) : coord d r (Nat.mod e m)=coord d r e := by
  have h : Nat.mod (Nat.mod e m) d=Nat.mod e d := Nat.mod_mod_of_dvd _ hd
  rw [coord,coord,h]

theorem next_coord {d r : ℕ} (hd : Supported d) (hr : r < height d) (e : ℕ) :
    coord d r (e+1)=shifted (fun j=>coord d j e) r-lowerCoeff d r*coord d (height d-1) e := by
  let a := Nat.mod e d
  have mod_step : Nat.mod (a+1) d=Nat.mod (e+1) d := (Nat.mod_modEq e d).add_right 1
  have eqn : coord d r (a+1)=coord d r (e+1) := by unfold coord; rw [mod_step]
  have h := (recurrence hd).2.2.2 ⟨a,Nat.mod_lt _ (order_facts hd).1⟩ ⟨r,hr⟩
  change coord d r (a+1)=shifted (fun j=>coord d j a) r-lowerCoeff d r*coord d (height d-1) a at h
  have old (j : ℕ) : coord d j a=coord d j e := coord_mod (dvd_refl d) j e
  simpa only [eqn,old] using h


open Finset Polynomial

noncomputable def vector (h : ℕ) (v : ℕ→ℤ) : ℤ[X] := ∑ r ∈ range h, C (v r)*X^r

noncomputable def phi (d : ℕ) : ℤ[X] := X^(height d)+vector (height d) (lowerCoeff d)

private noncomputable def evalList : List ℤ→ℤ[X]
  | [] => 0
  | a::t => C a+X*evalList t

private def addList : List ℤ→List ℤ→List ℤ
  | [],q => q
  | a::t,[] => a::t
  | a::t,b::s => (a+b)::addList t s

private def mulList : List ℤ→List ℤ→List ℤ
  | [],_ => []
  | a::t,q => addList (q.map (fun b=>a*b)) (0::mulList t q)

private theorem eval_add (p q : List ℤ) : evalList (addList p q)=evalList p+evalList q := by
  induction p generalizing q with
  | nil => simp [addList,evalList]
  | cons a t ih =>
    cases q with
    | nil => simp [addList,evalList]
    | cons b s => simp only [addList,evalList,map_add,ih]; ring

private theorem eval_scale (a : ℤ) (p : List ℤ) :
    evalList (p.map (fun b=>a*b))=C a*evalList p := by
  induction p with
  | nil => simp [evalList]
  | cons b t ih => simp only [List.map_cons,evalList,map_mul,ih]; ring

private theorem eval_mul (p q : List ℤ) : evalList (mulList p q)=evalList p*evalList q := by
  induction p with
  | nil => simp [mulList,evalList]
  | cons a t ih =>
    rw [mulList,eval_add,eval_scale]
    simp only [evalList,map_zero,zero_add,ih]
    ring

private theorem eval_append (p q : List ℤ) :
    evalList (p++q)=evalList p+X^p.length*evalList q := by
  induction p with
  | nil => simp [evalList]
  | cons a t ih => simp only [List.cons_append,evalList,List.length_cons,ih,pow_succ]; ring

private theorem eval_range (n : ℕ) (f : ℕ→ℤ) :
    evalList ((List.range n).map f)=vector n f := by
  induction n with
  | zero => simp [vector,evalList]
  | succ n ih =>
    rw [List.range_succ,List.map_append,eval_append,ih]
    simp only [vector,Finset.sum_range_succ,List.map_cons,List.map_nil,evalList,List.length_map,
      List.length_range,mul_zero,add_zero]
    ring

private theorem eval_zeros (k : ℕ) : evalList (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,evalList,ih]

private def source (d : ℕ) := (List.range (height d)).map (lowerCoeff d)++[1]
private def factors : List ℕ→List ℤ
  | [] => [1]
  | d::t => mulList (source d) (factors t)
private def divisorsList (d : ℕ) := (List.range (d+1)).filter (fun e=>decide (0 < e ∧ e ∣ d))
private def target (d : ℕ) : List ℤ := (-1)::(List.replicate (d-1) 0++[1])

private theorem eval_source (d : ℕ) : evalList (source d)=phi d := by
  simp [source,eval_append,eval_range,evalList,phi,add_comm]

private theorem eval_factors (l : List ℕ) : evalList (factors l)=(l.map phi).prod := by
  induction l with
  | nil => simp [factors,evalList]
  | cons a t ih => simp only [factors,eval_mul,eval_source,ih,List.map_cons,List.prod_cons]

private theorem eval_target {d : ℕ} (hd : 0 < d) : evalList (target d)=(X^d-1:ℤ[X]) := by
  have eqn : d-1+1=d := by omega
  simp only [target,evalList,eval_append,eval_zeros,List.length_replicate,map_one,map_neg,mul_zero,add_zero,
    mul_one,zero_add]
  rw [←pow_succ',eqn]
  ring

private def Check (d : ℕ) : Prop :=
  (divisorsList d).Nodup ∧ (divisorsList d).toFinset=d.divisors ∧ factors (divisorsList d)=target d

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem exact_factors {d : ℕ} (hd : Supported d) : Check d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Check <;> decide +kernel

private theorem factorization {d : ℕ} (hd : Supported d) :
    (∏ e ∈ d.divisors, phi e)=(X^d-1:ℤ[X]) := by
  obtain ⟨nodup,divs,fact⟩ := exact_factors hd
  rw [←divs,List.prod_toFinset phi nodup,←eval_factors,fact,eval_target (order_facts hd).1]

theorem phi_eq_cyclotomic {d : ℕ} (hd : Supported d) : phi d=cyclotomic d ℤ := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have pos := (order_facts hd).1
    have smaller : (∏ e ∈ d.properDivisors, phi e)=∏ e ∈ d.properDivisors, cyclotomic e ℤ :=
      prod_congr rfl fun e he=>ih e (Nat.mem_properDivisors.mp he).2
        (supported_divisor hd (Nat.properDivisors_subset_divisors he))
    have a := factorization hd
    have b := prod_cyclotomic_eq_X_pow_sub_one pos ℤ
    rw [← Nat.cons_self_properDivisors pos.ne',Finset.prod_cons,smaller] at a
    rw [← Nat.cons_self_properDivisors pos.ne',Finset.prod_cons] at b
    apply mul_right_cancel₀ _ (a.trans b.symm)
    exact Finset.prod_ne_zero_iff.mpr (fun e _=>cyclotomic_ne_zero e ℤ)


theorem vector_coeff (h : ℕ) (f : ℕ→ℤ) (r : ℕ) :
    (vector h f).coeff r=if r < h then f r else 0 := by
  simp [vector]

private theorem initial {d : ℕ} (hd : Supported d) : vector (height d) (fun r=>coord d r 0)=1 := by
  ext r
  have pos := (order_facts hd).2.1
  rw [vector_coeff]
  by_cases zero : r=0
  · subst r; simp [pos,start_coord hd pos]
  · by_cases small : r < height d <;> simp [small,zero,coeff_one]
    rw [start_coord hd small,ite_eq_right zero]

private theorem multiply_X {d : ℕ} (hd : Supported d) (e : ℕ) :
    vector (height d) (fun r=>coord d r e)*X=
      vector (height d) (fun r=>coord d r (e+1))+C (coord d (height d-1) e)*phi d := by
  ext r
  have pos := (order_facts hd).2.1
  cases r with
  | zero =>
    simp only [coeff_mul_X_zero,phi,coeff_add,coeff_C_mul,vector_coeff,coeff_X_pow,
      ite_eq_left pos,ite_eq_right (Nat.ne_of_lt pos),zero_add]
    rw [next_coord hd pos]
    simp only [shifted,ite_true]
    ring
  | succ j =>
    simp only [coeff_mul_X,phi,coeff_add,coeff_C_mul,vector_coeff,coeff_X_pow]
    by_cases small : j+1 < height d
    · rw [ite_eq_left (by omega : j < height d),ite_eq_left small,ite_eq_left small,ite_eq_right (Nat.ne_of_lt small),zero_add,
        next_coord hd small]
      simp only [shifted,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      ring
    · by_cases same : j+1=height d
      · simp [same,show j < height d by omega,show height d-1=j by omega]
      · simp [small,same,show ¬j < height d by omega]

private theorem divides_difference {d : ℕ} (hd : Supported d) (e : ℕ) :
    phi d ∣ (X^e-vector (height d) (fun r=>coord d r e) : ℤ[X]) := by
  induction e with
  | zero => rw [pow_zero,initial hd,sub_self]; exact dvd_zero _
  | succ e ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*X+C (coord d (height d-1) e),?_⟩
    calc
      _ = (X^e-vector (height d) (fun r=>coord d r e))*X+
           (vector (height d) (fun r=>coord d r e)*X-vector (height d) (fun r=>coord d r (e+1))) := by
        rw [pow_succ]; ring
      _ = _ := by rw [hk,multiply_X hd e]; ring

theorem remainder {d : ℕ} (hd : Supported d) (e : ℕ) :
    (X^e:ℤ[X]).modByMonic (cyclotomic d ℤ)=vector (height d) (fun r=>coord d r e) := by
  have dv := divides_difference hd e
  rw [phi_eq_cyclotomic hd] at dv
  have hn : (vector (height d) (fun r=>coord d r e)).degree < (cyclotomic d ℤ).degree := by
    rw [degree_cyclotomic,← (order_facts hd).2.2,degree_lt_iff_coeff_zero]
    intro r hr
    rw [vector_coeff,ite_eq_right (by omega)]
  exact (modByMonic_eq_of_dvd_sub (cyclotomic.monic d ℤ) dv).trans
    ((modByMonic_eq_self_iff (cyclotomic.monic d ℤ)).mpr hn)

theorem coord_correct {d r : ℕ} (hd : Supported d) (hr : r < d.totient) (e : ℕ) :
    coord d r e=((X^e:ℤ[X]).modByMonic (cyclotomic d ℤ)).coeff r := by
  rw [remainder hd,vector_coeff,ite_eq_left (by rwa [(order_facts hd).2.2])]

private theorem vector_product (P : ℤ[X]) (h : ℕ) (f g : ℕ→ℤ) :
    (vector h f*vector h g).modByMonic P=
      ∑ i ∈ range h, ∑ j ∈ range h, C (f i*g j)*((X^(i+j):ℤ[X]).modByMonic P) := by
  have expand : vector h f*vector h g=∑ i ∈ range h, ∑ j ∈ range h, (f i*g j) • (X^(i+j):ℤ[X]) := by
    unfold vector
    rw [sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [smul_eq_C_mul,map_mul,pow_add]
    ring
  change modByMonicHom P (vector h f*vector h g)=_
  rw [expand]
  simp only [map_sum,map_smul]
  simp only [smul_eq_C_mul,modByMonicHom_apply]

theorem coordinate_mul {d m r : ℕ} (hd : Supported d) (dm : d ∣ m) (hr : r < d.totient) (a b : ℕ) :
    coord d r (Nat.mod (a+b) m)=∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
      coord d r (i+j)*coord d i a*coord d j b := by
  let P := cyclotomic d ℤ
  have rem (n : ℕ) : (X^n:ℤ[X]).modByMonic P=vector (height d) (fun j=>coord d j n) := remainder hd n
  have eqn : vector (height d) (fun j=>coord d j (a+b))=
      ∑ i ∈ range (height d), ∑ j ∈ range (height d),
        C (coord d i a*coord d j b)*vector (height d) (fun z=>coord d z (i+j)) := by
    rw [←rem (a+b),pow_add,mul_modByMonic,rem a,rem b,vector_product]
    simp only [rem]
  have co := congrArg (fun p : ℤ[X]=>p.coeff r) eqn
  rw [coord_mod dm]
  simpa only [finsetSum_coeff,coeff_C_mul,vector_coeff,(order_facts hd).2.2,ite_eq_left hr,
    mul_assoc,mul_left_comm,mul_comm] using co

end SmallModAP.CycloAlg
