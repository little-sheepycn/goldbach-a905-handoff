import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalarsCore

namespace SmallModAP.SharedScalars30
-- Reference 25 (max cellCount = 152266 at q = 8; uses Q27Base.base which has rate 262144 = rate 25)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def box8_1 : {v : ℕ // v = scalarInput30 (q := 8) Q27Base.base} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s8_1 : Scalar30 8 1 :=
  initial30 (by decide) (by decide) (by rfl) Q27Base.base box8_1.val box8_1.property (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def guard8 : {_u : PUnit // checks30 8 s8_1.data 1 6 s8_1.data = true} :=
  ⟨(), by decide +kernel⟩

noncomputable def ref8 : (m : Fin 7) → Scalar30 8 (m.val + 1)
  | ⟨0, _⟩ => s8_1
  | ⟨1, _⟩ => atOrder30 (by decide) s8_1 guard8.property 2 (by decide) (by decide)
  | ⟨2, _⟩ => atOrder30 (by decide) s8_1 guard8.property 3 (by decide) (by decide)
  | ⟨3, _⟩ => atOrder30 (by decide) s8_1 guard8.property 4 (by decide) (by decide)
  | ⟨4, _⟩ => atOrder30 (by decide) s8_1 guard8.property 5 (by decide) (by decide)
  | ⟨5, _⟩ => atOrder30 (by decide) s8_1 guard8.property 6 (by decide) (by decide)
  | ⟨6, _⟩ => atOrder30 (by decide) s8_1 guard8.property 7 (by decide) (by decide)


end SmallModAP.SharedScalars30
