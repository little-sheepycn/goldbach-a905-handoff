import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11FacD5Init

namespace SmallModAP.Q11FacA0B1D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p0 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 0} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p1 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 3} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 4} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 5} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 6} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 :
    {v : List ℕ // v = combineSamples30 hq hd 2 [p0.val, p1.val, p2.val, p3.val, p4.val, p5.val, p6.val]} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 :=
  fromSampleProds30 hq hd layer1 layer1 true (fun _ => rfl)
    [p0.val, p1.val, p2.val, p3.val, p4.val, p5.val, p6.val]
    (fun t ht => by
      have ht7 : t < 7 := ht
      interval_cases t
      · exact p0.property
      · exact p1.property
      · exact p2.property
      · exact p3.property
      · exact p4.property
      · exact p5.property
      · exact p6.property)
    box2.val box2.property
end SmallModAP.Q11FacA0B1D5
