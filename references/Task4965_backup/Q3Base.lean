import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Q3Base

noncomputable def base : ScalarLayers30.Input30 3 :=
  ScalarLayers30.of_divisor30 (q := 3) (Q := 9) (d := 16) (by decide) (by decide) (by decide)
    (PrimePowerAP.Q9Hist.root.data)
    (fun w lo hi A hA => by
      have h := PrimePowerAP.Q9Hist.root.correct w (by omega) (by omega) A hA
      convert h using 2; rfl)
    (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = base.data (SmallModAP.width 3) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = base.data (SmallModAP.width 3) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | _ => 0

noncomputable def c1 : ClassProduct30.Rows30 3 1 :=
  ClassProduct30.startRows30 (by decide) base c1Val (by
    intro c hc
    change c < 2 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
  )

end SmallModAP.Q3Base
