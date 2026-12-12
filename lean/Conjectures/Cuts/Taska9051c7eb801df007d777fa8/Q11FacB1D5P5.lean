import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11FacB1D5P3

namespace SmallModAP.Q11FacA0B1D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : List ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property
end SmallModAP.Q11FacA0B1D5
