import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalarsCore

namespace SmallModAP.SharedScalars30
-- Reference 9 (max cellCount = 315839 at q = 4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def box4_1 : {v : ℕ // v = scalarInput30 (q := 4) Q9Base.base} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s4_1 : Scalar30 4 1 :=
  initial30 (by decide) (by decide) rfl Q9Base.base box4_1.val box4_1.property (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard4 : {_u : PUnit // checks30 4 s4_1.data 1 6 s4_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref4 : (m : Fin 7) → Scalar30 4 (m.val + 1)
  | ⟨0, _⟩ => s4_1
  | ⟨1, _⟩ => atOrder30 (by decide) s4_1 guard4.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s4_1 guard4.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s4_1 guard4.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s4_1 guard4.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s4_1 guard4.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s4_1 guard4.property 7 (by decide) (by decide)


end SmallModAP.SharedScalars30
