import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11FacB1D5P2

namespace SmallModAP.Q11FacA0B1D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : List ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property
end SmallModAP.Q11FacA0B1D5
