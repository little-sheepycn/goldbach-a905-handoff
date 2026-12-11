import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q15Blocks
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Q5Base

noncomputable def base : ScalarLayers30.Input30 5 :=
  ScalarLayers30.of_divisor30 (q := 5) (Q := 15) (d := 16) (by decide) (by decide) (by decide)
    (CompositeAP.Q15Hist.root.data)
    (fun w lo hi A hA => by
      have h := CompositeAP.Q15Hist.root.correct w (by omega) (by omega) A hA
      convert h using 2; rfl)
    (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = base.data (SmallModAP.width 5) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = base.data (SmallModAP.width 5) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = base.data (SmallModAP.width 5) 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = base.data (SmallModAP.width 5) 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | 2 => c1Word2.val
  | 3 => c1Word3.val
  | _ => 0

noncomputable def c1 : ClassProduct30.Rows30 5 1 :=
  ClassProduct30.startRows30 (by decide) base c1Val (by
    intro c hc
    change c < 4 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
    · exact c1Word2.property
    · exact c1Word3.property
  )

end SmallModAP.Q5Base
