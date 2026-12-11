import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Composites
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticHigh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d
import Conjectures.Cuts.Task1e6f865cb896baafce502f88

namespace SmallModAP.AllNonPrime
open PrimePowerAP PrimePowerAP.FiniteBand

/-! # The 11 non-prime moduli at the 3361 target -/

theorem allNonPrime {q a n : ℕ}
    (hq : q = 9 ∨ q = 15 ∨ q = 21 ∨ q = 25 ∨ q = 27 ∨ q = 33 ∨ q = 35 ∨ q = 39 ∨ q = 45 ∨ q = 49 ∨ q = 51)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |FiniteBand.psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h : n ≤ PrimePowerAP.threshold 9
    · exact Composites.lowPrimePower (q := 9) (by decide) hn h (fun i hi =>
        PrimePowerAP.CellCheck.cell (q := 9) (by decide) ha hc
          (PrimePowerAP.uniform_bounds 9 (by decide)) (PrimePowerAP.Q9Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 9) (by decide) hc ?_
      change 9430000000000 ≤ n
      have h' : ¬ n ≤ 9430000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 15
    · exact Composites.Composites.lowComposite (q := 15) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 15) (by decide) ha hc
          (CompositeAP.uniform_bounds 15 (by decide)) (CompositeAP.Q15Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 15) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 21
    · exact Composites.Composites.lowComposite (q := 21) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 21) (by decide) ha hc
          (CompositeAP.uniform_bounds 21 (by decide)) (CompositeAP.Q21Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 21) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ PrimePowerAP.threshold 25
    · exact Composites.lowPrimePower (q := 25) (by decide) hn h (fun i hi =>
        PrimePowerAP.CellCheck.cell (q := 25) (by decide) ha hc
          (PrimePowerAP.uniform_bounds 25 (by decide)) (PrimePowerAP.Q25Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 25) (by decide) hc ?_
      change 9090000000000 ≤ n
      have h' : ¬ n ≤ 9090000000000 := h
      omega
  · by_cases h : n ≤ PrimePowerAP.threshold 27
    · exact Composites.lowPrimePower (q := 27) (by decide) hn h (fun i hi =>
        PrimePowerAP.CellCheck.cell (q := 27) (by decide) ha hc
          (PrimePowerAP.uniform_bounds 27 (by decide)) (PrimePowerAP.Q27Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 27) (by decide) hc ?_
      change 9210000000000 ≤ n
      have h' : ¬ n ≤ 9210000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 33
    · exact Composites.Composites.lowComposite (q := 33) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 33) (by decide) ha hc
          (CompositeAP.uniform_bounds 33 (by decide)) (CompositeAP.Q33Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 33) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 35
    · exact Composites.Composites.lowComposite (q := 35) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 35) (by decide) ha hc
          (CompositeAP.uniform_bounds 35 (by decide)) (CompositeAP.Q35Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 35) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 39
    · exact Composites.Composites.lowComposite (q := 39) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 39) (by decide) ha hc
          (CompositeAP.uniform_bounds 39 (by decide)) (CompositeAP.Q39Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 39) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 45
    · exact Composites.Composites.lowComposite (q := 45) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 45) (by decide) ha hc
          (CompositeAP.uniform_bounds 45 (by decide)) (CompositeAP.Q45Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 45) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega
  · by_cases h : n ≤ PrimePowerAP.threshold 49
    · exact Composites.lowPrimePower (q := 49) (by decide) hn h (fun i hi =>
        PrimePowerAP.CellCheck.cell (q := 49) (by decide) ha hc
          (PrimePowerAP.uniform_bounds 49 (by decide)) (PrimePowerAP.Q49Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 49) (by decide) hc ?_
      change 9040000000000 ≤ n
      have h' : ¬ n ≤ 9040000000000 := h
      omega
  · by_cases h : n ≤ CompositeAP.threshold 51
    · exact Composites.Composites.lowComposite (q := 51) (by decide) hn h (fun i hi =>
        CompositeAP.CellCheck2.cell2 (q := 51) (by decide) ha hc
          (CompositeAP.uniform_bounds 51 (by decide)) (CompositeAP.Q51Checks.finite_checks a ha hc i hi))
    · refine AnalyticHigh.high3361
        (fun N _ chi s hre hne => LFunction_ne_zero_of_half_lt_re N chi s hre hne)
        (q := 51) (by decide) hc ?_
      change 9000000000000 ≤ n
      have h' : ¬ n ≤ 9000000000000 := h
      omega

end SmallModAP.AllNonPrime
