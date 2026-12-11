import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11FacB1D5_2

namespace SmallModAP.Q11FacA0B1D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : List ℕ // v = packedOutputs2 hq hd layer1 layer2 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked2 hq hd layer1 layer2 false (fun h => Bool.noConfusion h) box3.val box3.property
end SmallModAP.Q11FacA0B1D5
