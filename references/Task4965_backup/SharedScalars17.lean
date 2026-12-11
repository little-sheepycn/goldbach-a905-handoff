import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcB
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalarsCore

namespace SmallModAP.SharedScalars30
-- Reference 49 (max cellCount = 73180 at q = 17)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def box17_1 : {v : ℕ // v = scalarInput30 (q := 17) Q49Base.base} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s17_1 : Scalar30 17 1 :=
  initial30 (by decide) (by decide) rfl Q49Base.base box17_1.val box17_1.property (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard17 : {_u : PUnit // checks30 17 s17_1.data 1 6 s17_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref17 : (m : Fin 7) → Scalar30 17 (m.val + 1)
  | ⟨0, _⟩ => s17_1
  | ⟨1, _⟩ => atOrder30 (by decide) s17_1 guard17.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s17_1 guard17.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s17_1 guard17.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s17_1 guard17.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s17_1 guard17.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s17_1 guard17.property 7 (by decide) (by decide)


end SmallModAP.SharedScalars30
