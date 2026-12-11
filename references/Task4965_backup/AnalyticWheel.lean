import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Parameters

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

def rank3 := (step 3 41 2 (step 3 37 1 (step 3 31 1 (step 3 29 2 (step 3 23 2 (step 3 19 1 (step 3 17 2 (step 3 13 1 (step 3 11 2 (step 3 7 1 (step 3 5 2 (step 3 2 2 (rank0 3)))))))))))))
theorem correct3 : RankCorrect 3 304250263527210 rank3 := by
  have h0 := initial (q := 3) (by decide)
  have h1 := extend (p := 2) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint3 : SharpLong.AtEndpoint 3 LogShort.wheel (rho 3) 1000000000 (SmallModAP.endpointError 3) :=
  endpoint_of_rank correct3 (by decide) (by decide) (by decide) (by decide +kernel)

def rank4 := (step 4 41 1 (step 4 37 1 (step 4 31 3 (step 4 29 1 (step 4 23 3 (step 4 19 3 (step 4 17 1 (step 4 13 1 (step 4 11 3 (step 4 7 3 (step 4 5 1 (step 4 3 3 (rank0 4)))))))))))))
theorem correct4 : RankCorrect 4 608500527054420 rank4 := by
  have h0 := initial (q := 4) (by decide)
  have h1 := extend (p := 3) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint4 : SharpLong.AtEndpoint 4 LogShort.wheel (rho 4) 1000000000 (SmallModAP.endpointError 4) :=
  endpoint_of_rank correct4 (by decide) (by decide) (by decide) (by decide +kernel)

def rank5 := (step 5 41 1 (step 5 37 3 (step 5 31 1 (step 5 29 4 (step 5 23 2 (step 5 19 4 (step 5 17 3 (step 5 13 2 (step 5 11 1 (step 5 7 3 (step 5 3 2 (step 5 2 3 (rank0 5)))))))))))))
theorem correct5 : RankCorrect 5 304250263527210 rank5 := by
  have h0 := initial (q := 5) (by decide)
  have h1 := extend (p := 2) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint5 : SharpLong.AtEndpoint 5 LogShort.wheel (rho 5) 1000000000 (SmallModAP.endpointError 5) :=
  endpoint_of_rank correct5 (by decide) (by decide) (by decide) (by decide +kernel)

def rank7 := (step 7 41 6 (step 7 37 4 (step 7 31 5 (step 7 29 1 (step 7 23 4 (step 7 19 3 (step 7 17 5 (step 7 13 6 (step 7 11 2 (step 7 5 3 (step 7 3 5 (step 7 2 4 (rank0 7)))))))))))))
theorem correct7 : RankCorrect 7 304250263527210 rank7 := by
  have h0 := initial (q := 7) (by decide)
  have h1 := extend (p := 2) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint7 : SharpLong.AtEndpoint 7 LogShort.wheel (rho 7) 1000000000 (SmallModAP.endpointError 7) :=
  endpoint_of_rank correct7 (by decide) (by decide) (by decide) (by decide +kernel)

def rank8 := (step 8 41 1 (step 8 37 5 (step 8 31 7 (step 8 29 5 (step 8 23 7 (step 8 19 3 (step 8 17 1 (step 8 13 5 (step 8 11 3 (step 8 7 7 (step 8 5 5 (step 8 3 3 (rank0 8)))))))))))))
theorem correct8 : RankCorrect 8 1217001054108840 rank8 := by
  have h0 := initial (q := 8) (by decide)
  have h1 := extend (p := 3) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint8 : SharpLong.AtEndpoint 8 LogShort.wheel (rho 8) 1000000000 (SmallModAP.endpointError 8) :=
  endpoint_of_rank correct8 (by decide) (by decide) (by decide) (by decide +kernel)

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

def rank12 := (step 12 41 5 (step 12 37 1 (step 12 31 7 (step 12 29 5 (step 12 23 11 (step 12 19 7 (step 12 17 5 (step 12 13 1 (step 12 11 11 (step 12 7 7 (step 12 5 5 (rank0 12))))))))))))
theorem correct12 : RankCorrect 12 608500527054420 rank12 := by
  have h0 := initial (q := 12) (by decide)
  have h1 := extend (p := 5) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint12 : SharpLong.AtEndpoint 12 LogShort.wheel (rho 12) 1000000000 (SmallModAP.endpointError 12) :=
  endpoint_of_rank correct12 (by decide) (by decide) (by decide) (by decide +kernel)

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

def rank16 := (step 16 41 9 (step 16 37 13 (step 16 31 15 (step 16 29 5 (step 16 23 7 (step 16 19 11 (step 16 17 1 (step 16 13 5 (step 16 11 3 (step 16 7 7 (step 16 5 13 (step 16 3 11 (rank0 16)))))))))))))
theorem correct16 : RankCorrect 16 2434002108217680 rank16 := by
  have h0 := initial (q := 16) (by decide)
  have h1 := extend (p := 3) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint16 : SharpLong.AtEndpoint 16 LogShort.wheel (rho 16) 1000000000 (SmallModAP.endpointError 16) :=
  endpoint_of_rank correct16 (by decide) (by decide) (by decide) (by decide +kernel)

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

def rank20 := (step 20 41 1 (step 20 37 13 (step 20 31 11 (step 20 29 9 (step 20 23 7 (step 20 19 19 (step 20 17 13 (step 20 13 17 (step 20 11 11 (step 20 7 3 (step 20 3 7 (rank0 20))))))))))))
theorem correct20 : RankCorrect 20 608500527054420 rank20 := by
  have h0 := initial (q := 20) (by decide)
  have h1 := extend (p := 3) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint20 : SharpLong.AtEndpoint 20 LogShort.wheel (rho 20) 1000000000 (SmallModAP.endpointError 20) :=
  endpoint_of_rank correct20 (by decide) (by decide) (by decide) (by decide +kernel)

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

def rank24 := (step 24 41 17 (step 24 37 13 (step 24 31 7 (step 24 29 5 (step 24 23 23 (step 24 19 19 (step 24 17 17 (step 24 13 13 (step 24 11 11 (step 24 7 7 (step 24 5 5 (rank0 24))))))))))))
theorem correct24 : RankCorrect 24 1217001054108840 rank24 := by
  have h0 := initial (q := 24) (by decide)
  have h1 := extend (p := 5) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint24 : SharpLong.AtEndpoint 24 LogShort.wheel (rho 24) 1000000000 (SmallModAP.endpointError 24) :=
  endpoint_of_rank correct24 (by decide) (by decide) (by decide) (by decide +kernel)

def rank28 := (step 28 41 13 (step 28 37 25 (step 28 31 19 (step 28 29 1 (step 28 23 11 (step 28 19 3 (step 28 17 5 (step 28 13 13 (step 28 11 23 (step 28 5 17 (step 28 3 19 (rank0 28))))))))))))
theorem correct28 : RankCorrect 28 608500527054420 rank28 := by
  have h0 := initial (q := 28) (by decide)
  have h1 := extend (p := 3) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint28 : SharpLong.AtEndpoint 28 LogShort.wheel (rho 28) 1000000000 (SmallModAP.endpointError 28) :=
  endpoint_of_rank correct28 (by decide) (by decide) (by decide) (by decide +kernel)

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

end SmallModAP.Rank30

namespace SmallModAP

theorem endpoint {q : ℕ} (hm : Good q) :
    PrimePowerAP.SharpLong.AtEndpoint q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rank30.endpoint3
  · exact Rank30.endpoint4
  · exact Rank30.endpoint5
  · exact Rank30.endpoint7
  · exact Rank30.endpoint8
  · exact Rank30.endpoint11
  · exact Rank30.endpoint12
  · exact Rank30.endpoint13
  · exact Rank30.endpoint16
  · exact Rank30.endpoint17
  · exact Rank30.endpoint19
  · exact Rank30.endpoint20
  · exact Rank30.endpoint23
  · exact Rank30.endpoint24
  · exact Rank30.endpoint28
  · exact Rank30.endpoint29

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
      rw [hdiv] at hi1; omega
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
  have hsum : prefixCount (V * p) n + g (n / p) = g n := by
    rw [← hS1, ← hg (n / p), ← hS2, ← hg n, ← hS]; exact hsplit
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

private def ps_3 : List ℕ := [2, 5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_3 : Bounds 170170 46080 709800 755880 :=
  test_sound (ps := ps_3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_3 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 2 prefix0))))))
private theorem r_3 : PrefixCorrect 170170 g_3 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 5) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 7) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 11) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 13) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

private def ps_4 : List ℕ := [3, 5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_4 : Bounds 255255 92160 1296120 1388280 :=
  test_sound (ps := ps_4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_4 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 3 prefix0))))))
private theorem r_4 : PrefixCorrect 255255 g_4 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 3) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 5) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 7) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 11) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 13) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

private def ps_5 : List ℕ := [2, 3, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_5 : Bounds 102102 23040 425742 448782 :=
  test_sound (ps := ps_5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_5 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 3 (prefixStep 2 prefix0))))))
private theorem r_5 : PrefixCorrect 102102 g_5 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 7) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 11) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 13) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

private def ps_7 : List ℕ := [2, 3, 5, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_7 : Bounds 72930 15360 308820 324180 :=
  test_sound (ps := ps_7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_7 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0))))))
private theorem r_7 : PrefixCorrect 72930 g_7 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 11) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 13) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 17) (by decide) (by decide) a5
  exact a6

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

private def ps_12 : List ℕ := [5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_12 : Bounds 85085 46080 331860 377940 :=
  test_sound (ps := ps_12) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_12 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 prefix0)))))
private theorem r_12 : PrefixCorrect 85085 g_12 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 5) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 7) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 11) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 13) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 17) (by decide) (by decide) a4
  exact a5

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

private def ps_17 : List ℕ := [2, 3, 5, 7, 11, 13, 19]
set_option maxHeartbeats 0 in
private theorem profile_17 : Bounds 570570 103680 3634920 3738600 :=
  test_sound (ps := ps_17) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_17 := (prefixStep 19 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 5 (prefixStep 3 (prefixStep 2 prefix0)))))))
private theorem r_17 : PrefixCorrect 570570 g_17 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 2) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 3) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 5) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 7) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 11) (by decide) (by decide) a4
  have a6 := prefix_extend (p := 13) (by decide) (by decide) a5
  have a7 := prefix_extend (p := 19) (by decide) (by decide) a6
  exact a7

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

private def ps_20 : List ℕ := [3, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_20 : Bounds 51051 23040 201351 224391 :=
  test_sound (ps := ps_20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_20 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 7 (prefixStep 3 prefix0)))))
private theorem r_20 : PrefixCorrect 51051 g_20 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 3) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 7) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 11) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 13) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 17) (by decide) (by decide) a4
  exact a5

private def ps_28 : List ℕ := [3, 5, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile_28 : Bounds 36465 15360 146730 162090 :=
  test_sound (ps := ps_28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def g_28 := (prefixStep 17 (prefixStep 13 (prefixStep 11 (prefixStep 5 (prefixStep 3 prefix0)))))
private theorem r_28 : PrefixCorrect 36465 g_28 := by
  have a0 := prefix_initial
  have a1 := prefix_extend (p := 3) (by decide) (by decide) a0
  have a2 := prefix_extend (p := 5) (by decide) (by decide) a1
  have a3 := prefix_extend (p := 11) (by decide) (by decide) a2
  have a4 := prefix_extend (p := 13) (by decide) (by decide) a3
  have a5 := prefix_extend (p := 17) (by decide) (by decide) a4
  exact a5

theorem bound3 : ErrorBound 3 LogShort.wheel (rho 3) (SmallModAP.uniform 3) := by
  have t0 := base_of_bounds (q := 3) (by decide) (by decide) (by decide) profile_3
    (origins_prefix (e := 2267640) (z := 113447) r_3 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 3 = 2 by decide] at z ⊢
  exact z

theorem bound4 : ErrorBound 4 LogShort.wheel (rho 4) (SmallModAP.uniform 4) := by
  have t0 := base_of_bounds (q := 4) (by decide) (by decide) (by decide) profile_4
    (origins_prefix (e := 5553120) (z := 63814) r_4 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 4 = 2 by decide] at z ⊢
  exact z

theorem bound5 : ErrorBound 5 LogShort.wheel (rho 5) (SmallModAP.uniform 5) := by
  have t0 := base_of_bounds (q := 5) (by decide) (by decide) (by decide) profile_5
    (origins_prefix (e := 2243910) (z := 40841) r_5 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 5 = 4 by decide] at z ⊢
  exact z

theorem bound7 : ErrorBound 7 LogShort.wheel (rho 7) (SmallModAP.uniform 7) := by
  have t0 := base_of_bounds (q := 7) (by decide) (by decide) (by decide) profile_7
    (origins_prefix (e := 2998560) (z := 52093) r_7 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 7 = 6 by decide] at z ⊢
  exact z

theorem bound8 : ErrorBound 8 LogShort.wheel (rho 8) (SmallModAP.uniform 8) := by
  have t0 := base_of_bounds (q := 8) (by decide) (by decide) (by decide) profile_4
    (origins_prefix (e := 11106240) (z := 31907) r_4 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 8 = 4 by decide] at z ⊢
  exact z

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

theorem bound12 : ErrorBound 12 LogShort.wheel (rho 12) (SmallModAP.uniform 12) := by
  have t0 := base_of_bounds (q := 12) (by decide) (by decide) (by decide) profile_12
    (origins_prefix (e := 4535280) (z := 49633) r_12 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 12 = 4 by decide] at z ⊢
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

theorem bound16 : ErrorBound 16 LogShort.wheel (rho 16) (SmallModAP.uniform 16) := by
  have t0 := base_of_bounds (q := 16) (by decide) (by decide) (by decide) profile_4
    (origins_prefix (e := 22212480) (z := 143581) r_4 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 16 = 8 by decide] at z ⊢
  exact z

theorem bound17 : ErrorBound 17 LogShort.wheel (rho 17) (SmallModAP.uniform 17) := by
  have t0 := base_of_bounds (q := 17) (by decide) (by decide) (by decide) profile_17
    (origins_prefix (e := 90943560) (z := 33563) r_17 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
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

theorem bound20 : ErrorBound 20 LogShort.wheel (rho 20) (SmallModAP.uniform 20) := by
  have t0 := base_of_bounds (q := 20) (by decide) (by decide) (by decide) profile_20
    (origins_prefix (e := 4487820) (z := 22973) r_20 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 20 = 8 by decide] at z ⊢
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

theorem bound24 : ErrorBound 24 LogShort.wheel (rho 24) (SmallModAP.uniform 24) := by
  have t0 := base_of_bounds (q := 24) (by decide) (by decide) (by decide) profile_12
    (origins_prefix (e := 9070560) (z := 67359) r_12 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 24 = 8 by decide] at z ⊢
  exact z

theorem bound28 : ErrorBound 28 LogShort.wheel (rho 28) (SmallModAP.uniform 28) := by
  have t0 := base_of_bounds (q := 28) (by decide) (by decide) (by decide) profile_28
    (origins_prefix (e := 5267820) (z := 3907) r_28 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, SmallModAP.uniform, show Nat.totient 28 = 12 by decide] at z ⊢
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

end SmallModAP.Period30

namespace SmallModAP

theorem uniform_bounds (q : ℕ) (hm : Good q) :
    PrimePowerAP.Density.ErrorBound q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) (uniform q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Period30.bound3
  · exact Period30.bound4
  · exact Period30.bound5
  · exact Period30.bound7
  · exact Period30.bound8
  · exact Period30.bound11
  · exact Period30.bound12
  · exact Period30.bound13
  · exact Period30.bound16
  · exact Period30.bound17
  · exact Period30.bound19
  · exact Period30.bound20
  · exact Period30.bound23
  · exact Period30.bound24
  · exact Period30.bound28
  · exact Period30.bound29

end SmallModAP
