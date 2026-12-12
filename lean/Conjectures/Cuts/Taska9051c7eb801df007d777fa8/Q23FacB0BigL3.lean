import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23Blocks
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.FactorCoord

import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23FacB0BigL2

namespace SmallModAP.Q23FacA0B0D11
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 23 := by decide
private theorem hp1 : ValidParity (s1 23) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 23) false := Or.inl rfl
private theorem hd : 11 ∣ s3 23 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_0 : {v : ℕ // v = sampleProd30 hq hd layer1 layer2 false 0} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_1 : {v : ℕ // v = seqGate p3_0.val (sampleProd30 hq hd layer1 layer2 false 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_2 : {v : ℕ // v = seqGate p3_1.val (sampleProd30 hq hd layer1 layer2 false 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_3 : {v : ℕ // v = seqGate p3_2.val (sampleProd30 hq hd layer1 layer2 false 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_4 : {v : ℕ // v = seqGate p3_3.val (sampleProd30 hq hd layer1 layer2 false 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_5 : {v : ℕ // v = seqGate p3_4.val (sampleProd30 hq hd layer1 layer2 false 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_6 : {v : ℕ // v = seqGate p3_5.val (sampleProd30 hq hd layer1 layer2 false 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_7 : {v : ℕ // v = seqGate p3_6.val (sampleProd30 hq hd layer1 layer2 false 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_8 : {v : ℕ // v = seqGate p3_7.val (sampleProd30 hq hd layer1 layer2 false 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_9 : {v : ℕ // v = seqGate p3_8.val (sampleProd30 hq hd layer1 layer2 false 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_10 : {v : ℕ // v = seqGate p3_9.val (sampleProd30 hq hd layer1 layer2 false 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_11 : {v : ℕ // v = seqGate p3_10.val (sampleProd30 hq hd layer1 layer2 false 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_12 : {v : ℕ // v = seqGate p3_11.val (sampleProd30 hq hd layer1 layer2 false 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_13 : {v : ℕ // v = seqGate p3_12.val (sampleProd30 hq hd layer1 layer2 false 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_14 : {v : ℕ // v = seqGate p3_13.val (sampleProd30 hq hd layer1 layer2 false 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_15 : {v : ℕ // v = seqGate p3_14.val (sampleProd30 hq hd layer1 layer2 false 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_16 : {v : ℕ // v = seqGate p3_15.val (sampleProd30 hq hd layer1 layer2 false 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_17 : {v : ℕ // v = seqGate p3_16.val (sampleProd30 hq hd layer1 layer2 false 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p3_18 : {v : ℕ // v = seqGate p3_17.val (sampleProd30 hq hd layer1 layer2 false 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_0 : {v : ℕ // v = seqGate p3_18.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_1 : {v : ℕ // v = seqGate c3_0.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_2 : {v : ℕ // v = seqGate c3_1.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_3 : {v : ℕ // v = seqGate c3_2.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_4 : {v : ℕ // v = seqGate c3_3.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_5 : {v : ℕ // v = seqGate c3_4.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_6 : {v : ℕ // v = seqGate c3_5.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_7 : {v : ℕ // v = seqGate c3_6.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_8 : {v : ℕ // v = seqGate c3_7.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c3_9 : {v : ℕ // v = seqGate c3_8.val (combineCoord30 hq hd 3 [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
noncomputable def layer3 : Layer30 chart 3 :=
  fromCoordProds30 hq hd layer1 layer2 false (fun h => Bool.noConfusion h)
    [p3_0.val, p3_1.val, p3_2.val, p3_3.val, p3_4.val, p3_5.val, p3_6.val, p3_7.val, p3_8.val, p3_9.val, p3_10.val, p3_11.val, p3_12.val, p3_13.val, p3_14.val, p3_15.val, p3_16.val, p3_17.val, p3_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p3_0.property
      · exact p3_1.property.trans (seqGate_eq _ _)
      · exact p3_2.property.trans (seqGate_eq _ _)
      · exact p3_3.property.trans (seqGate_eq _ _)
      · exact p3_4.property.trans (seqGate_eq _ _)
      · exact p3_5.property.trans (seqGate_eq _ _)
      · exact p3_6.property.trans (seqGate_eq _ _)
      · exact p3_7.property.trans (seqGate_eq _ _)
      · exact p3_8.property.trans (seqGate_eq _ _)
      · exact p3_9.property.trans (seqGate_eq _ _)
      · exact p3_10.property.trans (seqGate_eq _ _)
      · exact p3_11.property.trans (seqGate_eq _ _)
      · exact p3_12.property.trans (seqGate_eq _ _)
      · exact p3_13.property.trans (seqGate_eq _ _)
      · exact p3_14.property.trans (seqGate_eq _ _)
      · exact p3_15.property.trans (seqGate_eq _ _)
      · exact p3_16.property.trans (seqGate_eq _ _)
      · exact p3_17.property.trans (seqGate_eq _ _)
      · exact p3_18.property.trans (seqGate_eq _ _)
    )
    [c3_0.val, c3_1.val, c3_2.val, c3_3.val, c3_4.val, c3_5.val, c3_6.val, c3_7.val, c3_8.val, c3_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c3_0.property.trans (seqGate_eq _ _)
      · exact c3_1.property.trans (seqGate_eq _ _)
      · exact c3_2.property.trans (seqGate_eq _ _)
      · exact c3_3.property.trans (seqGate_eq _ _)
      · exact c3_4.property.trans (seqGate_eq _ _)
      · exact c3_5.property.trans (seqGate_eq _ _)
      · exact c3_6.property.trans (seqGate_eq _ _)
      · exact c3_7.property.trans (seqGate_eq _ _)
      · exact c3_8.property.trans (seqGate_eq _ _)
      · exact c3_9.property.trans (seqGate_eq _ _)
    )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_0 : {v : ℕ // v = seqGate c3_9.val (sampleProd30 hq hd layer2 layer2 true 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_1 : {v : ℕ // v = seqGate p4_0.val (sampleProd30 hq hd layer2 layer2 true 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_2 : {v : ℕ // v = seqGate p4_1.val (sampleProd30 hq hd layer2 layer2 true 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_3 : {v : ℕ // v = seqGate p4_2.val (sampleProd30 hq hd layer2 layer2 true 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_4 : {v : ℕ // v = seqGate p4_3.val (sampleProd30 hq hd layer2 layer2 true 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_5 : {v : ℕ // v = seqGate p4_4.val (sampleProd30 hq hd layer2 layer2 true 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_6 : {v : ℕ // v = seqGate p4_5.val (sampleProd30 hq hd layer2 layer2 true 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_7 : {v : ℕ // v = seqGate p4_6.val (sampleProd30 hq hd layer2 layer2 true 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_8 : {v : ℕ // v = seqGate p4_7.val (sampleProd30 hq hd layer2 layer2 true 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_9 : {v : ℕ // v = seqGate p4_8.val (sampleProd30 hq hd layer2 layer2 true 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_10 : {v : ℕ // v = seqGate p4_9.val (sampleProd30 hq hd layer2 layer2 true 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_11 : {v : ℕ // v = seqGate p4_10.val (sampleProd30 hq hd layer2 layer2 true 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_12 : {v : ℕ // v = seqGate p4_11.val (sampleProd30 hq hd layer2 layer2 true 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_13 : {v : ℕ // v = seqGate p4_12.val (sampleProd30 hq hd layer2 layer2 true 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_14 : {v : ℕ // v = seqGate p4_13.val (sampleProd30 hq hd layer2 layer2 true 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_15 : {v : ℕ // v = seqGate p4_14.val (sampleProd30 hq hd layer2 layer2 true 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_16 : {v : ℕ // v = seqGate p4_15.val (sampleProd30 hq hd layer2 layer2 true 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_17 : {v : ℕ // v = seqGate p4_16.val (sampleProd30 hq hd layer2 layer2 true 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p4_18 : {v : ℕ // v = seqGate p4_17.val (sampleProd30 hq hd layer2 layer2 true 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_0 : {v : ℕ // v = seqGate p4_18.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_1 : {v : ℕ // v = seqGate c4_0.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_2 : {v : ℕ // v = seqGate c4_1.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_3 : {v : ℕ // v = seqGate c4_2.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_4 : {v : ℕ // v = seqGate c4_3.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_5 : {v : ℕ // v = seqGate c4_4.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_6 : {v : ℕ // v = seqGate c4_5.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_7 : {v : ℕ // v = seqGate c4_6.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_8 : {v : ℕ // v = seqGate c4_7.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c4_9 : {v : ℕ // v = seqGate c4_8.val (combineCoord30 hq hd 4 [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
noncomputable def layer4 : Layer30 chart 4 :=
  fromCoordProds30 hq hd layer2 layer2 true (fun _ => rfl)
    [p4_0.val, p4_1.val, p4_2.val, p4_3.val, p4_4.val, p4_5.val, p4_6.val, p4_7.val, p4_8.val, p4_9.val, p4_10.val, p4_11.val, p4_12.val, p4_13.val, p4_14.val, p4_15.val, p4_16.val, p4_17.val, p4_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p4_0.property.trans (seqGate_eq _ _)
      · exact p4_1.property.trans (seqGate_eq _ _)
      · exact p4_2.property.trans (seqGate_eq _ _)
      · exact p4_3.property.trans (seqGate_eq _ _)
      · exact p4_4.property.trans (seqGate_eq _ _)
      · exact p4_5.property.trans (seqGate_eq _ _)
      · exact p4_6.property.trans (seqGate_eq _ _)
      · exact p4_7.property.trans (seqGate_eq _ _)
      · exact p4_8.property.trans (seqGate_eq _ _)
      · exact p4_9.property.trans (seqGate_eq _ _)
      · exact p4_10.property.trans (seqGate_eq _ _)
      · exact p4_11.property.trans (seqGate_eq _ _)
      · exact p4_12.property.trans (seqGate_eq _ _)
      · exact p4_13.property.trans (seqGate_eq _ _)
      · exact p4_14.property.trans (seqGate_eq _ _)
      · exact p4_15.property.trans (seqGate_eq _ _)
      · exact p4_16.property.trans (seqGate_eq _ _)
      · exact p4_17.property.trans (seqGate_eq _ _)
      · exact p4_18.property.trans (seqGate_eq _ _)
    )
    [c4_0.val, c4_1.val, c4_2.val, c4_3.val, c4_4.val, c4_5.val, c4_6.val, c4_7.val, c4_8.val, c4_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c4_0.property.trans (seqGate_eq _ _)
      · exact c4_1.property.trans (seqGate_eq _ _)
      · exact c4_2.property.trans (seqGate_eq _ _)
      · exact c4_3.property.trans (seqGate_eq _ _)
      · exact c4_4.property.trans (seqGate_eq _ _)
      · exact c4_5.property.trans (seqGate_eq _ _)
      · exact c4_6.property.trans (seqGate_eq _ _)
      · exact c4_7.property.trans (seqGate_eq _ _)
      · exact c4_8.property.trans (seqGate_eq _ _)
      · exact c4_9.property.trans (seqGate_eq _ _)
    )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_0 : {v : ℕ // v = seqGate c4_9.val (sampleProd30 hq hd layer2 layer3 false 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_1 : {v : ℕ // v = seqGate p5_0.val (sampleProd30 hq hd layer2 layer3 false 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_2 : {v : ℕ // v = seqGate p5_1.val (sampleProd30 hq hd layer2 layer3 false 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_3 : {v : ℕ // v = seqGate p5_2.val (sampleProd30 hq hd layer2 layer3 false 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_4 : {v : ℕ // v = seqGate p5_3.val (sampleProd30 hq hd layer2 layer3 false 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_5 : {v : ℕ // v = seqGate p5_4.val (sampleProd30 hq hd layer2 layer3 false 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_6 : {v : ℕ // v = seqGate p5_5.val (sampleProd30 hq hd layer2 layer3 false 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_7 : {v : ℕ // v = seqGate p5_6.val (sampleProd30 hq hd layer2 layer3 false 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_8 : {v : ℕ // v = seqGate p5_7.val (sampleProd30 hq hd layer2 layer3 false 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_9 : {v : ℕ // v = seqGate p5_8.val (sampleProd30 hq hd layer2 layer3 false 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_10 : {v : ℕ // v = seqGate p5_9.val (sampleProd30 hq hd layer2 layer3 false 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_11 : {v : ℕ // v = seqGate p5_10.val (sampleProd30 hq hd layer2 layer3 false 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_12 : {v : ℕ // v = seqGate p5_11.val (sampleProd30 hq hd layer2 layer3 false 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_13 : {v : ℕ // v = seqGate p5_12.val (sampleProd30 hq hd layer2 layer3 false 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_14 : {v : ℕ // v = seqGate p5_13.val (sampleProd30 hq hd layer2 layer3 false 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_15 : {v : ℕ // v = seqGate p5_14.val (sampleProd30 hq hd layer2 layer3 false 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_16 : {v : ℕ // v = seqGate p5_15.val (sampleProd30 hq hd layer2 layer3 false 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_17 : {v : ℕ // v = seqGate p5_16.val (sampleProd30 hq hd layer2 layer3 false 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p5_18 : {v : ℕ // v = seqGate p5_17.val (sampleProd30 hq hd layer2 layer3 false 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_0 : {v : ℕ // v = seqGate p5_18.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_1 : {v : ℕ // v = seqGate c5_0.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_2 : {v : ℕ // v = seqGate c5_1.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_3 : {v : ℕ // v = seqGate c5_2.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_4 : {v : ℕ // v = seqGate c5_3.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_5 : {v : ℕ // v = seqGate c5_4.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_6 : {v : ℕ // v = seqGate c5_5.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_7 : {v : ℕ // v = seqGate c5_6.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_8 : {v : ℕ // v = seqGate c5_7.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c5_9 : {v : ℕ // v = seqGate c5_8.val (combineCoord30 hq hd 5 [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
noncomputable def layer5 : Layer30 chart 5 :=
  fromCoordProds30 hq hd layer2 layer3 false (fun h => Bool.noConfusion h)
    [p5_0.val, p5_1.val, p5_2.val, p5_3.val, p5_4.val, p5_5.val, p5_6.val, p5_7.val, p5_8.val, p5_9.val, p5_10.val, p5_11.val, p5_12.val, p5_13.val, p5_14.val, p5_15.val, p5_16.val, p5_17.val, p5_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p5_0.property.trans (seqGate_eq _ _)
      · exact p5_1.property.trans (seqGate_eq _ _)
      · exact p5_2.property.trans (seqGate_eq _ _)
      · exact p5_3.property.trans (seqGate_eq _ _)
      · exact p5_4.property.trans (seqGate_eq _ _)
      · exact p5_5.property.trans (seqGate_eq _ _)
      · exact p5_6.property.trans (seqGate_eq _ _)
      · exact p5_7.property.trans (seqGate_eq _ _)
      · exact p5_8.property.trans (seqGate_eq _ _)
      · exact p5_9.property.trans (seqGate_eq _ _)
      · exact p5_10.property.trans (seqGate_eq _ _)
      · exact p5_11.property.trans (seqGate_eq _ _)
      · exact p5_12.property.trans (seqGate_eq _ _)
      · exact p5_13.property.trans (seqGate_eq _ _)
      · exact p5_14.property.trans (seqGate_eq _ _)
      · exact p5_15.property.trans (seqGate_eq _ _)
      · exact p5_16.property.trans (seqGate_eq _ _)
      · exact p5_17.property.trans (seqGate_eq _ _)
      · exact p5_18.property.trans (seqGate_eq _ _)
    )
    [c5_0.val, c5_1.val, c5_2.val, c5_3.val, c5_4.val, c5_5.val, c5_6.val, c5_7.val, c5_8.val, c5_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c5_0.property.trans (seqGate_eq _ _)
      · exact c5_1.property.trans (seqGate_eq _ _)
      · exact c5_2.property.trans (seqGate_eq _ _)
      · exact c5_3.property.trans (seqGate_eq _ _)
      · exact c5_4.property.trans (seqGate_eq _ _)
      · exact c5_5.property.trans (seqGate_eq _ _)
      · exact c5_6.property.trans (seqGate_eq _ _)
      · exact c5_7.property.trans (seqGate_eq _ _)
      · exact c5_8.property.trans (seqGate_eq _ _)
      · exact c5_9.property.trans (seqGate_eq _ _)
    )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_0 : {v : ℕ // v = seqGate c5_9.val (sampleProd30 hq hd layer3 layer3 true 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_1 : {v : ℕ // v = seqGate p6_0.val (sampleProd30 hq hd layer3 layer3 true 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_2 : {v : ℕ // v = seqGate p6_1.val (sampleProd30 hq hd layer3 layer3 true 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_3 : {v : ℕ // v = seqGate p6_2.val (sampleProd30 hq hd layer3 layer3 true 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_4 : {v : ℕ // v = seqGate p6_3.val (sampleProd30 hq hd layer3 layer3 true 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_5 : {v : ℕ // v = seqGate p6_4.val (sampleProd30 hq hd layer3 layer3 true 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_6 : {v : ℕ // v = seqGate p6_5.val (sampleProd30 hq hd layer3 layer3 true 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_7 : {v : ℕ // v = seqGate p6_6.val (sampleProd30 hq hd layer3 layer3 true 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_8 : {v : ℕ // v = seqGate p6_7.val (sampleProd30 hq hd layer3 layer3 true 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_9 : {v : ℕ // v = seqGate p6_8.val (sampleProd30 hq hd layer3 layer3 true 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_10 : {v : ℕ // v = seqGate p6_9.val (sampleProd30 hq hd layer3 layer3 true 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_11 : {v : ℕ // v = seqGate p6_10.val (sampleProd30 hq hd layer3 layer3 true 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_12 : {v : ℕ // v = seqGate p6_11.val (sampleProd30 hq hd layer3 layer3 true 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_13 : {v : ℕ // v = seqGate p6_12.val (sampleProd30 hq hd layer3 layer3 true 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_14 : {v : ℕ // v = seqGate p6_13.val (sampleProd30 hq hd layer3 layer3 true 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_15 : {v : ℕ // v = seqGate p6_14.val (sampleProd30 hq hd layer3 layer3 true 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_16 : {v : ℕ // v = seqGate p6_15.val (sampleProd30 hq hd layer3 layer3 true 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_17 : {v : ℕ // v = seqGate p6_16.val (sampleProd30 hq hd layer3 layer3 true 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p6_18 : {v : ℕ // v = seqGate p6_17.val (sampleProd30 hq hd layer3 layer3 true 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_0 : {v : ℕ // v = seqGate p6_18.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_1 : {v : ℕ // v = seqGate c6_0.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_2 : {v : ℕ // v = seqGate c6_1.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_3 : {v : ℕ // v = seqGate c6_2.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_4 : {v : ℕ // v = seqGate c6_3.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_5 : {v : ℕ // v = seqGate c6_4.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_6 : {v : ℕ // v = seqGate c6_5.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_7 : {v : ℕ // v = seqGate c6_6.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_8 : {v : ℕ // v = seqGate c6_7.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c6_9 : {v : ℕ // v = seqGate c6_8.val (combineCoord30 hq hd 6 [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
noncomputable def layer6 : Layer30 chart 6 :=
  fromCoordProds30 hq hd layer3 layer3 true (fun _ => rfl)
    [p6_0.val, p6_1.val, p6_2.val, p6_3.val, p6_4.val, p6_5.val, p6_6.val, p6_7.val, p6_8.val, p6_9.val, p6_10.val, p6_11.val, p6_12.val, p6_13.val, p6_14.val, p6_15.val, p6_16.val, p6_17.val, p6_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p6_0.property.trans (seqGate_eq _ _)
      · exact p6_1.property.trans (seqGate_eq _ _)
      · exact p6_2.property.trans (seqGate_eq _ _)
      · exact p6_3.property.trans (seqGate_eq _ _)
      · exact p6_4.property.trans (seqGate_eq _ _)
      · exact p6_5.property.trans (seqGate_eq _ _)
      · exact p6_6.property.trans (seqGate_eq _ _)
      · exact p6_7.property.trans (seqGate_eq _ _)
      · exact p6_8.property.trans (seqGate_eq _ _)
      · exact p6_9.property.trans (seqGate_eq _ _)
      · exact p6_10.property.trans (seqGate_eq _ _)
      · exact p6_11.property.trans (seqGate_eq _ _)
      · exact p6_12.property.trans (seqGate_eq _ _)
      · exact p6_13.property.trans (seqGate_eq _ _)
      · exact p6_14.property.trans (seqGate_eq _ _)
      · exact p6_15.property.trans (seqGate_eq _ _)
      · exact p6_16.property.trans (seqGate_eq _ _)
      · exact p6_17.property.trans (seqGate_eq _ _)
      · exact p6_18.property.trans (seqGate_eq _ _)
    )
    [c6_0.val, c6_1.val, c6_2.val, c6_3.val, c6_4.val, c6_5.val, c6_6.val, c6_7.val, c6_8.val, c6_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c6_0.property.trans (seqGate_eq _ _)
      · exact c6_1.property.trans (seqGate_eq _ _)
      · exact c6_2.property.trans (seqGate_eq _ _)
      · exact c6_3.property.trans (seqGate_eq _ _)
      · exact c6_4.property.trans (seqGate_eq _ _)
      · exact c6_5.property.trans (seqGate_eq _ _)
      · exact c6_6.property.trans (seqGate_eq _ _)
      · exact c6_7.property.trans (seqGate_eq _ _)
      · exact c6_8.property.trans (seqGate_eq _ _)
      · exact c6_9.property.trans (seqGate_eq _ _)
    )

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_0 : {v : ℕ // v = seqGate c6_9.val (sampleProd30 hq hd layer3 layer4 false 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_1 : {v : ℕ // v = seqGate p7_0.val (sampleProd30 hq hd layer3 layer4 false 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_2 : {v : ℕ // v = seqGate p7_1.val (sampleProd30 hq hd layer3 layer4 false 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_3 : {v : ℕ // v = seqGate p7_2.val (sampleProd30 hq hd layer3 layer4 false 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_4 : {v : ℕ // v = seqGate p7_3.val (sampleProd30 hq hd layer3 layer4 false 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_5 : {v : ℕ // v = seqGate p7_4.val (sampleProd30 hq hd layer3 layer4 false 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_6 : {v : ℕ // v = seqGate p7_5.val (sampleProd30 hq hd layer3 layer4 false 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_7 : {v : ℕ // v = seqGate p7_6.val (sampleProd30 hq hd layer3 layer4 false 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_8 : {v : ℕ // v = seqGate p7_7.val (sampleProd30 hq hd layer3 layer4 false 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_9 : {v : ℕ // v = seqGate p7_8.val (sampleProd30 hq hd layer3 layer4 false 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_10 : {v : ℕ // v = seqGate p7_9.val (sampleProd30 hq hd layer3 layer4 false 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_11 : {v : ℕ // v = seqGate p7_10.val (sampleProd30 hq hd layer3 layer4 false 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_12 : {v : ℕ // v = seqGate p7_11.val (sampleProd30 hq hd layer3 layer4 false 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_13 : {v : ℕ // v = seqGate p7_12.val (sampleProd30 hq hd layer3 layer4 false 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_14 : {v : ℕ // v = seqGate p7_13.val (sampleProd30 hq hd layer3 layer4 false 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_15 : {v : ℕ // v = seqGate p7_14.val (sampleProd30 hq hd layer3 layer4 false 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_16 : {v : ℕ // v = seqGate p7_15.val (sampleProd30 hq hd layer3 layer4 false 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_17 : {v : ℕ // v = seqGate p7_16.val (sampleProd30 hq hd layer3 layer4 false 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p7_18 : {v : ℕ // v = seqGate p7_17.val (sampleProd30 hq hd layer3 layer4 false 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_0 : {v : ℕ // v = seqGate p7_18.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_1 : {v : ℕ // v = seqGate c7_0.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_2 : {v : ℕ // v = seqGate c7_1.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_3 : {v : ℕ // v = seqGate c7_2.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_4 : {v : ℕ // v = seqGate c7_3.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_5 : {v : ℕ // v = seqGate c7_4.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_6 : {v : ℕ // v = seqGate c7_5.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_7 : {v : ℕ // v = seqGate c7_6.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_8 : {v : ℕ // v = seqGate c7_7.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c7_9 : {v : ℕ // v = seqGate c7_8.val (combineCoord30 hq hd 7 [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
noncomputable def layer7 : Layer30 chart 7 :=
  fromCoordProds30 hq hd layer3 layer4 false (fun h => Bool.noConfusion h)
    [p7_0.val, p7_1.val, p7_2.val, p7_3.val, p7_4.val, p7_5.val, p7_6.val, p7_7.val, p7_8.val, p7_9.val, p7_10.val, p7_11.val, p7_12.val, p7_13.val, p7_14.val, p7_15.val, p7_16.val, p7_17.val, p7_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p7_0.property.trans (seqGate_eq _ _)
      · exact p7_1.property.trans (seqGate_eq _ _)
      · exact p7_2.property.trans (seqGate_eq _ _)
      · exact p7_3.property.trans (seqGate_eq _ _)
      · exact p7_4.property.trans (seqGate_eq _ _)
      · exact p7_5.property.trans (seqGate_eq _ _)
      · exact p7_6.property.trans (seqGate_eq _ _)
      · exact p7_7.property.trans (seqGate_eq _ _)
      · exact p7_8.property.trans (seqGate_eq _ _)
      · exact p7_9.property.trans (seqGate_eq _ _)
      · exact p7_10.property.trans (seqGate_eq _ _)
      · exact p7_11.property.trans (seqGate_eq _ _)
      · exact p7_12.property.trans (seqGate_eq _ _)
      · exact p7_13.property.trans (seqGate_eq _ _)
      · exact p7_14.property.trans (seqGate_eq _ _)
      · exact p7_15.property.trans (seqGate_eq _ _)
      · exact p7_16.property.trans (seqGate_eq _ _)
      · exact p7_17.property.trans (seqGate_eq _ _)
      · exact p7_18.property.trans (seqGate_eq _ _)
    )
    [c7_0.val, c7_1.val, c7_2.val, c7_3.val, c7_4.val, c7_5.val, c7_6.val, c7_7.val, c7_8.val, c7_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c7_0.property.trans (seqGate_eq _ _)
      · exact c7_1.property.trans (seqGate_eq _ _)
      · exact c7_2.property.trans (seqGate_eq _ _)
      · exact c7_3.property.trans (seqGate_eq _ _)
      · exact c7_4.property.trans (seqGate_eq _ _)
      · exact c7_5.property.trans (seqGate_eq _ _)
      · exact c7_6.property.trans (seqGate_eq _ _)
      · exact c7_7.property.trans (seqGate_eq _ _)
      · exact c7_8.property.trans (seqGate_eq _ _)
      · exact c7_9.property.trans (seqGate_eq _ _)
    )

end SmallModAP.Q23FacA0B0D11
