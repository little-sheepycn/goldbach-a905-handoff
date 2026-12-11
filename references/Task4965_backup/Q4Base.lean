import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q12Blocks
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Q4Base

noncomputable def base : ScalarLayers30.Input30 4 :=
  ScalarLayers30.of_divisor30 (q := 4) (Q := 12) (d := 16) (by decide) (by decide) (by decide)
    (SmallModAP.Q12Hist.root.data)
    (fun w lo hi A hA => by
      have h := SmallModAP.Q12Hist.root.correct w (by omega) (by omega) A hA
      convert h using 2; rfl)
    (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = base.data (SmallModAP.width 4) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = base.data (SmallModAP.width 4) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | _ => 0

noncomputable def c1 : ClassProduct30.Rows30 4 1 :=
  ClassProduct30.startRows30 (by decide) base c1Val (by
    intro c hc
    change c < 2 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
  )

end SmallModAP.Q4Base
