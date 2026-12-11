import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Parameters

namespace SmallModAP

def errNum : ℕ → ℕ
  | 11 => 39674904214776600
  | 13 => 54034176951604080
  | 17 => 70099930567497600
  | 19 => 166851514369150380
  | 23 => 79227438473313900
  | 29 => 185715030707837400
  | 31 => 188757533343109500
  | 37 => 205187047573578840
  | 41 => 191800035978381600
  | _ => 0

noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / PrimePowerAP.Rank.denominator q

noncomputable def uniform : ℕ → ℝ
  | 11 => 26931648 / 85085
  | 13 => 5105664 / 17017
  | 17 => 5785408 / 17017
  | 19 => 88399712 / 323323
  | 23 => 84999136 / 391391
  | 29 => 125639968 / 493493
  | 31 => 144632352 / 527527
  | 37 => 135175136 / 629629
  | 41 => 193308032 / 697697
  | _ => 0

end SmallModAP

namespace SmallModAP.Rank30
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Rank

def checked30 (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + SmallModAP.errNum q ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + SmallModAP.errNum q)

private theorem endpoint_of_rank {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel ^ 4) (hW : LogShort.wheel ∣ w ^ 4)
    (hd : 0 < denominator q) (ok : checked30 q f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (SmallModAP.endpointError q) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => (h.pow_right 4).coprime_dvd_right hw, fun h => (h.pow_right 4).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n; simp only [points, mem_filter, hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator * 1000000000 + (SmallModAP.errNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ) * 1000000000 ≤ (denominator q : ℝ) * (f a 1000000000 : ℝ) + (SmallModAP.errNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank, abs_le]
  unfold rho SmallModAP.endpointError
  constructor <;> field_simp <;> linarith only [l, u]

def rank11 := (step 11 41 7 (step 11 37 3 (step 11 31 5 (step 11 29 8 (step 11 23 1 (step 11 19 7 (step 11 17 2 (step 11 13 6 (step 11 7 8 (step 11 5 9 (step 11 3 4 (step 11 2 6 (rank0 11)))))))))))))
theorem correct11 : RankCorrect 11 304250263527210 rank11 := by
  have h0 := initial (q := 11) (by decide)
  have h1 := extend (p := 2) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint11 : SharpLong.AtEndpoint 11 LogShort.wheel (rho 11) 1000000000 (SmallModAP.endpointError 11) :=
  endpoint_of_rank correct11 (by decide) (by decide) (by decide) (by decide +kernel)

def rank13 := (step 13 41 7 (step 13 37 6 (step 13 31 8 (step 13 29 9 (step 13 23 4 (step 13 19 11 (step 13 17 10 (step 13 11 6 (step 13 7 2 (step 13 5 8 (step 13 3 9 (step 13 2 7 (rank0 13)))))))))))))
theorem correct13 : RankCorrect 13 304250263527210 rank13 := by
  have h0 := initial (q := 13) (by decide)
  have h1 := extend (p := 2) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint13 : SharpLong.AtEndpoint 13 LogShort.wheel (rho 13) 1000000000 (SmallModAP.endpointError 13) :=
  endpoint_of_rank correct13 (by decide) (by decide) (by decide) (by decide +kernel)

def rank17 := (step 17 41 5 (step 17 37 6 (step 17 31 11 (step 17 29 10 (step 17 23 3 (step 17 19 9 (step 17 13 4 (step 17 11 14 (step 17 7 5 (step 17 5 7 (step 17 3 6 (step 17 2 9 (rank0 17)))))))))))))
theorem correct17 : RankCorrect 17 304250263527210 rank17 := by
  have h0 := initial (q := 17) (by decide)
  have h1 := extend (p := 2) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint17 : SharpLong.AtEndpoint 17 LogShort.wheel (rho 17) 1000000000 (SmallModAP.endpointError 17) :=
  endpoint_of_rank correct17 (by decide) (by decide) (by decide) (by decide +kernel)

def rank19 := (step 19 41 13 (step 19 37 18 (step 19 31 8 (step 19 29 2 (step 19 23 5 (step 19 17 9 (step 19 13 3 (step 19 11 7 (step 19 7 11 (step 19 5 4 (step 19 3 13 (step 19 2 10 (rank0 19)))))))))))))
theorem correct19 : RankCorrect 19 304250263527210 rank19 := by
  have h0 := initial (q := 19) (by decide)
  have h1 := extend (p := 2) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint19 : SharpLong.AtEndpoint 19 LogShort.wheel (rho 19) 1000000000 (SmallModAP.endpointError 19) :=
  endpoint_of_rank correct19 (by decide) (by decide) (by decide) (by decide +kernel)

def rank23 := (step 23 41 9 (step 23 37 5 (step 23 31 3 (step 23 29 4 (step 23 19 17 (step 23 17 19 (step 23 13 16 (step 23 11 21 (step 23 7 10 (step 23 5 14 (step 23 3 8 (step 23 2 12 (rank0 23)))))))))))))
theorem correct23 : RankCorrect 23 304250263527210 rank23 := by
  have h0 := initial (q := 23) (by decide)
  have h1 := extend (p := 2) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint23 : SharpLong.AtEndpoint 23 LogShort.wheel (rho 23) 1000000000 (SmallModAP.endpointError 23) :=
  endpoint_of_rank correct23 (by decide) (by decide) (by decide) (by decide +kernel)

def rank29 := (step 29 41 17 (step 29 37 11 (step 29 31 15 (step 29 23 24 (step 29 19 26 (step 29 17 12 (step 29 13 9 (step 29 11 8 (step 29 7 25 (step 29 5 6 (step 29 3 10 (step 29 2 15 (rank0 29)))))))))))))
theorem correct29 : RankCorrect 29 304250263527210 rank29 := by
  have h0 := initial (q := 29) (by decide)
  have h1 := extend (p := 2) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint29 : SharpLong.AtEndpoint 29 LogShort.wheel (rho 29) 1000000000 (SmallModAP.endpointError 29) :=
  endpoint_of_rank correct29 (by decide) (by decide) (by decide) (by decide +kernel)

def rank31 := (step 31 41 28 (step 31 37 26 (step 31 29 15 (step 31 23 27 (step 31 19 18 (step 31 17 11 (step 31 13 12 (step 31 11 17 (step 31 7 9 (step 31 5 25 (step 31 3 21 (step 31 2 16 (rank0 31)))))))))))))
theorem correct31 : RankCorrect 31 304250263527210 rank31 := by
  have h0 := initial (q := 31) (by decide)
  have h1 := extend (p := 2) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint31 : SharpLong.AtEndpoint 31 LogShort.wheel (rho 31) 1000000000 (SmallModAP.endpointError 31) :=
  endpoint_of_rank correct31 (by decide) (by decide) (by decide) (by decide +kernel)

def rank37 := (step 37 41 28 (step 37 31 6 (step 37 29 23 (step 37 23 29 (step 37 19 2 (step 37 17 24 (step 37 13 20 (step 37 11 27 (step 37 7 16 (step 37 5 15 (step 37 3 25 (step 37 2 19 (rank0 37)))))))))))))
theorem correct37 : RankCorrect 37 304250263527210 rank37 := by
  have h0 := initial (q := 37) (by decide)
  have h1 := extend (p := 2) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint37 : SharpLong.AtEndpoint 37 LogShort.wheel (rho 37) 1000000000 (SmallModAP.endpointError 37) :=
  endpoint_of_rank correct37 (by decide) (by decide) (by decide) (by decide +kernel)

def rank41 := (step 41 37 10 (step 41 31 4 (step 41 29 17 (step 41 23 25 (step 41 19 13 (step 41 17 29 (step 41 13 19 (step 41 11 15 (step 41 7 6 (step 41 5 33 (step 41 3 14 (step 41 2 21 (rank0 41)))))))))))))
theorem correct41 : RankCorrect 41 304250263527210 rank41 := by
  have h0 := initial (q := 41) (by decide)
  have h1 := extend (p := 2) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint41 : SharpLong.AtEndpoint 41 LogShort.wheel (rho 41) 1000000000 (SmallModAP.endpointError 41) :=
  endpoint_of_rank correct41 (by decide) (by decide) (by decide) (by decide +kernel)

end SmallModAP.Rank30

namespace SmallModAP

theorem endpoint {q : ℕ} (hm : Good q) :
    PrimePowerAP.SharpLong.AtEndpoint q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rank30.endpoint11
  · exact Rank30.endpoint13
  · exact Rank30.endpoint17
  · exact Rank30.endpoint19
  · exact Rank30.endpoint23
  · exact Rank30.endpoint29
  · exact Rank30.endpoint31
  · exact Rank30.endpoint37
  · exact Rank30.endpoint41

end SmallModAP

-- ============================================================================
-- Uniform Discrepancy bounds
-- ============================================================================
namespace SmallModAP.Period30
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Rank PrimePowerAP.Period

private def PrefixCorrect (V : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ n, prefixCount V n = g n

private def prefix0 (n : ℕ) : ℕ := n

private def prefixStep (p : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ := g n - g (n / p)

private theorem prefix_initial : PrefixCorrect 1 prefix0 := by
  intro n
  simp [prefixCount, total, flag, prefix0]

private theorem prefix_extend {V p : ℕ} {g : ℕ → ℕ}
    (hp : Nat.Prime p) (hvp : ¬ p ∣ V) (hg : PrefixCorrect V g) :
    PrefixCorrect (V * p) (prefixStep p g) := by
  intro n
  have hpc : V.Coprime p := (hp.coprime_iff_not_dvd.mpr hvp).symm
  let S := (range n).filter (fun i => (i + 1).Coprime V)
  let S1 := S.filter (fun i => (i + 1).Coprime p)
  let S2 := S.filter (fun i => ¬ (i + 1).Coprime p)
  have hS : S.card = prefixCount V n := by simp only [S, card_filter, prefixCount, total, flag]
  have hS1 : S1.card = prefixCount (V * p) n := by
    have eqS1 : S1 = (range n).filter (fun i => (i + 1).Coprime (V * p)) := by
      ext i; simp only [S1, S, mem_filter, Nat.coprime_mul_iff_right, and_assoc]
    rw [eqS1]; simp only [card_filter, prefixCount, total, flag]
  have hS2 : S2.card = prefixCount V (n / p) := by
    let T := (range (n / p)).filter (fun j => (j + 1).Coprime V)
    have hT : T.card = prefixCount V (n / p) := by simp only [T, card_filter, prefixCount, total, flag]
    rw [← hT]
    apply card_bij (fun i _ => (i + 1) / p - 1)
    · intro i hi
      obtain ⟨hiS, hnc⟩ := mem_filter.mp hi
      obtain ⟨hir, hcpV⟩ := mem_filter.mp hiS
      have hdvd : p ∣ i + 1 := by
        by_contra hnd
        exact hnc (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hpos : 0 < (i + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) hp.pos
      have hlt : (i + 1) / p - 1 < n / p := by
        have hle : i + 1 ≤ n := mem_range.mp hir
        have hdiv : (i + 1) / p ≤ n / p := Nat.div_le_div_right hle
        omega
      have heq : (i + 1) / p - 1 + 1 = (i + 1) / p := by omega
      have hmul : p * ((i + 1) / p) = i + 1 := Nat.mul_div_cancel' hdvd
      have hcp' : ((i + 1) / p).Coprime V := by
        rw [← hmul, Nat.coprime_mul_iff_left] at hcpV
        exact hcpV.2
      exact mem_filter.mpr ⟨mem_range.mpr hlt, heq ▸ hcp'⟩
    · intro i hi j hj heq
      have hdvd_i : p ∣ i + 1 := by
        by_contra hnd; exact (mem_filter.mp hi).2 (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hdvd_j : p ∣ j + 1 := by
        by_contra hnd; exact (mem_filter.mp hj).2 (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hpi : 0 < (i + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd_i) hp.pos
      have hpj : 0 < (j + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd_j) hp.pos
      have hdiv : (i + 1) / p = (j + 1) / p := by omega
      have hi1 := Nat.mul_div_cancel' hdvd_i
      have hj1 := Nat.mul_div_cancel' hdvd_j
      have heqij : i + 1 = j + 1 := by rw [← hi1, ← hj1, hdiv]
      omega
    · intro j hj
      obtain ⟨hjr, hcpV⟩ := mem_filter.mp hj
      have hlt := mem_range.mp hjr
      have hmul_le : p * (j + 1) ≤ n := by
        calc p * (j + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hlt
          _ ≤ n := Nat.mul_div_le n p
      have hpos : 0 < p * (j + 1) := Nat.mul_pos hp.pos (Nat.succ_pos j)
      refine ⟨p * (j + 1) - 1, ?_, ?_⟩
      · have heq : p * (j + 1) - 1 + 1 = p * (j + 1) := by omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
        · rw [heq]; exact Nat.coprime_mul_iff_left.mpr ⟨hpc.symm, hcpV⟩
        · rw [heq]; intro hc
          have h1 : p ∣ p * (j + 1) := dvd_mul_right p (j + 1)
          have h2 : p ∣ 1 := hc.symm.dvd_of_dvd_mul_right (by simpa using h1)
          exact hp.not_dvd_one h2
      · have heq : p * (j + 1) - 1 + 1 = p * (j + 1) := by omega
        rw [heq, Nat.mul_div_right _ hp.pos]; omega
  have hsplit : S1.card + S2.card = S.card := card_filter_add_card_filter_not (fun i => (i + 1).Coprime p)
  rw [hS1, hS2, hS, hg n, hg (n / p)] at hsplit
  unfold prefixStep; omega

private theorem origins_prefix {q V ph A B e z : ℕ} {g : ℕ → ℕ}
    (hg : PrefixCorrect V g) (ok : originCheck q V ph A B e z (fun _ => g) = true) :
    ∀ a < q, a.Coprime q → ∃ s, (q * (s + 1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz, low, up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a, hz, ?_⟩
  unfold OriginOK
  rw [hg]
  exact ⟨low, up⟩

private theorem wheel_transfer {q w : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ LogShort.wheel ^ 4) (dvd2 : LogShort.wheel ∣ w ^ 4) :
    ErrorBound q LogShort.wheel ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => (h.pow_right 4).coprime_dvd_right dvd1, fun h => (h.pow_right 4).coprime_dvd_right dvd2⟩
  have sets : points q LogShort.wheel a t = points q w a t := by ext n; simp only [points, mem_filter, cop]
  have cnt := congrArg Finset.card sets
  exact (show count q LogShort.wheel a t = count q w a t from cnt) ▸ prev a ha hc t ht

private def ps_11 : List ℕ := [2, 3, 5, 7, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_11 : Bounds 46410 9216 169686 178902 :=
  test_sound (ps := ps_11) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_11 := (prefixStep 17 (prefixStep 13 (prefixStep 7 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0))))))
private theorem r_11 : PrefixCorrect 46410 g_11 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 7) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 13) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

private def ps_13 : List ℕ := [2, 3, 5, 7, 11, 17]
set_option maxHeartbeats 0 in
private theorem profile_13 : Bounds 39270 7680 143190 150870 :=
  test_sound (ps := ps_13) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_13 := (prefixStep 17 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0))))))
private theorem r_13 : PrefixCorrect 39270 g_13 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 7) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 11) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

private def ps_17 : List ℕ := [2, 3, 5, 7, 11, 13]
set_option maxHeartbeats 0 in
private theorem profile_17 : Bounds 30030 5760 100770 106530 :=
  test_sound (ps := ps_17) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_17 := (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0))))))
private theorem r_17 : PrefixCorrect 30030 g_17 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 7) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 11) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 13) (by decide) (by decide) a5
  exact a6

private def ps_19 : List ℕ := [2, 3, 5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_19 : Bounds 510510 92160 2684400 2776560 :=
  test_sound (ps := ps_19) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_19 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0)))))))
private theorem r_19 : PrefixCorrect 510510 g_19 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 7) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 11) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 13) (by decide) (by decide) a5
  have a7 := prefix_extend (p := 17) (by decide) (by decide) a6
  exact a7

theorem bound11 : ErrorBound 11 LogShort.wheel (rho 11) (SmallModAP.uniform 11) := by
  have t0 := base_of_bounds (q := 11) (by decide) (by decide) (by decide) profile_11
    (origins_prefix (e := 2524842) (z := 42191) r_11 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 11 = 10 by decide] at z ⊢
  exact z

theorem bound13 : ErrorBound 13 LogShort.wheel (rho 13) (SmallModAP.uniform 13) := by
  have t0 := base_of_bounds (q := 13) (by decide) (by decide) (by decide) profile_13
    (origins_prefix (e := 2393280) (z := 27187) r_13 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 13 = 12 by decide] at z ⊢
  exact z

theorem bound17 : ErrorBound 17 LogShort.wheel (rho 17) (SmallModAP.uniform 17) := by
  have t0 := base_of_bounds (q := 17) (by decide) (by decide) (by decide) profile_17
    (origins_prefix (e := 2711910) (z := 3533) r_17 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 17 = 16 by decide] at z ⊢
  exact z

theorem bound19 : ErrorBound 19 LogShort.wheel (rho 19) (SmallModAP.uniform 19) := by
  have t0 := base_of_bounds (q := 19) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 82874730) (z := 26869) r_19 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 19 = 18 by decide] at z ⊢
  exact z

theorem bound23 : ErrorBound 23 LogShort.wheel (rho 23) (SmallModAP.uniform 23) := by
  have t0 := base_of_bounds (q := 23) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 79686690) (z := 244157) r_19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 23 = 22 by decide] at z ⊢
  exact z

theorem bound29 : ErrorBound 29 LogShort.wheel (rho 29) (SmallModAP.uniform 29) := by
  have t0 := base_of_bounds (q := 29) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 117787470) (z := 88019) r_19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 29 = 28 by decide] at z ⊢
  exact z

theorem bound31 : ErrorBound 31 LogShort.wheel (rho 31) (SmallModAP.uniform 31) := by
  have t0 := base_of_bounds (q := 31) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 135592830) (z := 247021) r_19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 31 = 30 by decide] at z ⊢
  exact z

theorem bound37 : ErrorBound 37 LogShort.wheel (rho 37) (SmallModAP.uniform 37) := by
  have t0 := base_of_bounds (q := 37) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 126726690) (z := 96583) r_19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 37 = 36 by decide] at z ⊢
  exact z

theorem bound41 : ErrorBound 41 LogShort.wheel (rho 41) (SmallModAP.uniform 41) := by
  have t0 := base_of_bounds (q := 41) (by decide) (by decide) (by decide) profile_19
    (origins_prefix (e := 181226280) (z := 348641) r_19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 41 = 40 by decide] at z ⊢
  exact z

end SmallModAP.Period30

namespace SmallModAP

theorem uniform_bounds (q : ℕ) (hm : Good q) :
    PrimePowerAP.Density.ErrorBound q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) (uniform q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Period30.bound11
  · exact Period30.bound13
  · exact Period30.bound17
  · exact Period30.bound19
  · exact Period30.bound23
  · exact Period30.bound29
  · exact Period30.bound31
  · exact Period30.bound37
  · exact Period30.bound41

end SmallModAP
