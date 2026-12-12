import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23Blocks

namespace SmallModAP.Q23FacA0B0D11
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 23 := by decide
private theorem hp1 : ValidParity (s1 23) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 23) false := Or.inl rfl
private theorem hd : 11 ∣ s3 23 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box1 : {v : List ℕ // v = packedLayer1 hq false false hp1 hp2 hd Q23Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer1 : Layer30 chart 1 := fromPackedLayer1 hq false false hp1 hp2 hd Q23Base.c1 box1.val box1.property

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
private noncomputable def p2_15 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 15} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_16 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 16} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_17 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 17} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_18 : {v : ℕ // v = sampleProd30 hq hd layer1 layer1 true 18} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : List ℕ // v = combineSamples30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val]} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 :=
  fromSampleProds30 hq hd layer1 layer1 true (fun _ => rfl)
    [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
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
      · exact p2_15.property
      · exact p2_16.property
      · exact p2_17.property
      · exact p2_18.property
    )
    box2.val box2.property

end SmallModAP.Q23FacA0B0D11
