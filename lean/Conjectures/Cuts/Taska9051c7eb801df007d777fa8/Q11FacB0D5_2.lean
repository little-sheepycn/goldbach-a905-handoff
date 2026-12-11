import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11FacD5Init

namespace SmallModAP.Q11FacA0B0D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : List ℕ // v = packedOutputs2 hq hd layer1 layer1 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPacked2 hq hd layer1 layer1 true (fun _ => rfl) box2.val box2.property
end SmallModAP.Q11FacA0B0D5
