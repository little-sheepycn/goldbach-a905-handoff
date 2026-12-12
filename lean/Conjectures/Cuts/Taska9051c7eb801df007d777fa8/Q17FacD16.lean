import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Blocks

namespace SmallModAP.Q17FacA0B0D16
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 17 := by decide
private theorem hp1 : ValidParity (s1 17) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 17) false := Or.inl rfl
private theorem hd : 16 ∣ s3 17 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box1 : {v : List ℕ // v = packedLayer1 hq false false hp1 hp2 hd Q17Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer1 : Layer30 chart 1 := fromPackedLayer1 hq false false hp1 hp2 hd Q17Base.c1 box1.val box1.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_0 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 0} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_1 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_2 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_3 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 3} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_4 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 4} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_5 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 5} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_6 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 6} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_7 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 7} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_8 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 8} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_9 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 9} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_10 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 10} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_11 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 11} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_12 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 12} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_13 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 13} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_14 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 14} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : List ℕ // v = combineSamples30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val]} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 :=
  fromSampleProds30 hq hd layer1 layer1 true (fun _ => rfl)
    [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val]
    (fun t ht => by
      have htn : t < 15 := ht
      interval_cases t
      · exact p2_0.property
      · exact p2_1.property
      · exact p2_2.property
      · exact p2_3.property
      · exact p2_4.property
      · exact p2_5.property
      · exact p2_6.property
      · exact p2_7.property
      · exact p2_8.property
      · exact p2_9.property
      · exact p2_10.property
      · exact p2_11.property
      · exact p2_12.property
      · exact p2_13.property
      · exact p2_14.property
    )
    box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_0 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 0} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_1 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_2 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_3 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 3} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_4 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 4} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_5 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 5} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_6 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 6} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_7 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 7} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_8 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 8} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_9 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 9} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_10 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 10} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_11 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 11} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_12 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 12} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_13 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 13} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_14 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 14} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : List ℕ // v = combineSamples30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val]} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 :=
  fromSampleProds30 hq hd layer1 layer2 false (fun h => Bool.noConfusion h)
    [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val]
    (fun t ht => by
      have htn : t < 15 := ht
      interval_cases t
      · exact p3_0.property
      · exact p3_1.property
      · exact p3_2.property
      · exact p3_3.property
      · exact p3_4.property
      · exact p3_5.property
      · exact p3_6.property
      · exact p3_7.property
      · exact p3_8.property
      · exact p3_9.property
      · exact p3_10.property
      · exact p3_11.property
      · exact p3_12.property
      · exact p3_13.property
      · exact p3_14.property
    )
    box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : List ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : List ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : List ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : List ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property

end SmallModAP.Q17FacA0B0D16
