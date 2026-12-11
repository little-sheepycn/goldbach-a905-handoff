import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q21Blocks
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Q7Base

noncomputable def base : ScalarLayers30.Input30 7 :=
  ScalarLayers30.of_divisor30 (q := 7) (Q := 21) (d := 15) (by decide) (by decide) (by decide)
    (CompositeAP.Q21Hist.root.data)
    (fun w lo hi A hA => by
      have h := CompositeAP.Q21Hist.root.correct w (by omega) (by omega) A hA
      convert h using 2; rfl)
    (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = base.data (SmallModAP.width 7) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = base.data (SmallModAP.width 7) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = base.data (SmallModAP.width 7) 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = base.data (SmallModAP.width 7) 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word4 : {v : ℕ // v = base.data (SmallModAP.width 7) 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word5 : {v : ℕ // v = base.data (SmallModAP.width 7) 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | 2 => c1Word2.val
  | 3 => c1Word3.val
  | 4 => c1Word4.val
  | 5 => c1Word5.val
  | _ => 0

noncomputable def c1 : ClassProduct30.Rows30 7 1 :=
  ClassProduct30.startRows30 (by decide) base c1Val (by
    intro c hc
    change c < 6 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
    · exact c1Word2.property
    · exact c1Word3.property
    · exact c1Word4.property
    · exact c1Word5.property
  )

end SmallModAP.Q7Base
