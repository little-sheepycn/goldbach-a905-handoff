import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23Blocks
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.FactorCoord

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
private noncomputable def p2_1 : {v : ℕ // v = seqGate p2_0.val (sampleProd30 hq hd layer1 layer1 true 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_2 : {v : ℕ // v = seqGate p2_1.val (sampleProd30 hq hd layer1 layer1 true 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_3 : {v : ℕ // v = seqGate p2_2.val (sampleProd30 hq hd layer1 layer1 true 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_4 : {v : ℕ // v = seqGate p2_3.val (sampleProd30 hq hd layer1 layer1 true 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_5 : {v : ℕ // v = seqGate p2_4.val (sampleProd30 hq hd layer1 layer1 true 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_6 : {v : ℕ // v = seqGate p2_5.val (sampleProd30 hq hd layer1 layer1 true 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_7 : {v : ℕ // v = seqGate p2_6.val (sampleProd30 hq hd layer1 layer1 true 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_8 : {v : ℕ // v = seqGate p2_7.val (sampleProd30 hq hd layer1 layer1 true 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_9 : {v : ℕ // v = seqGate p2_8.val (sampleProd30 hq hd layer1 layer1 true 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_10 : {v : ℕ // v = seqGate p2_9.val (sampleProd30 hq hd layer1 layer1 true 10)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_11 : {v : ℕ // v = seqGate p2_10.val (sampleProd30 hq hd layer1 layer1 true 11)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_12 : {v : ℕ // v = seqGate p2_11.val (sampleProd30 hq hd layer1 layer1 true 12)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_13 : {v : ℕ // v = seqGate p2_12.val (sampleProd30 hq hd layer1 layer1 true 13)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_14 : {v : ℕ // v = seqGate p2_13.val (sampleProd30 hq hd layer1 layer1 true 14)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_15 : {v : ℕ // v = seqGate p2_14.val (sampleProd30 hq hd layer1 layer1 true 15)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_16 : {v : ℕ // v = seqGate p2_15.val (sampleProd30 hq hd layer1 layer1 true 16)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_17 : {v : ℕ // v = seqGate p2_16.val (sampleProd30 hq hd layer1 layer1 true 17)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def p2_18 : {v : ℕ // v = seqGate p2_17.val (sampleProd30 hq hd layer1 layer1 true 18)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_0 : {v : ℕ // v = seqGate p2_18.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 0)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_1 : {v : ℕ // v = seqGate c2_0.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 1)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_2 : {v : ℕ // v = seqGate c2_1.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 2)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_3 : {v : ℕ // v = seqGate c2_2.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 3)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_4 : {v : ℕ // v = seqGate c2_3.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 4)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_5 : {v : ℕ // v = seqGate c2_4.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 5)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_6 : {v : ℕ // v = seqGate c2_5.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 6)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_7 : {v : ℕ // v = seqGate c2_6.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 7)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_8 : {v : ℕ // v = seqGate c2_7.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 8)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c2_9 : {v : ℕ // v = seqGate c2_8.val (combineCoord30 hq hd 2 [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val] 9)} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 :=
  fromCoordProds30 hq hd layer1 layer1 true (fun _ => rfl)
    [p2_0.val, p2_1.val, p2_2.val, p2_3.val, p2_4.val, p2_5.val, p2_6.val, p2_7.val, p2_8.val, p2_9.val, p2_10.val, p2_11.val, p2_12.val, p2_13.val, p2_14.val, p2_15.val, p2_16.val, p2_17.val, p2_18.val]
    (fun t ht => by
      have htn : t < 19 := ht
      interval_cases t
      · exact p2_0.property
      · exact p2_1.property.trans (seqGate_eq _ _)
      · exact p2_2.property.trans (seqGate_eq _ _)
      · exact p2_3.property.trans (seqGate_eq _ _)
      · exact p2_4.property.trans (seqGate_eq _ _)
      · exact p2_5.property.trans (seqGate_eq _ _)
      · exact p2_6.property.trans (seqGate_eq _ _)
      · exact p2_7.property.trans (seqGate_eq _ _)
      · exact p2_8.property.trans (seqGate_eq _ _)
      · exact p2_9.property.trans (seqGate_eq _ _)
      · exact p2_10.property.trans (seqGate_eq _ _)
      · exact p2_11.property.trans (seqGate_eq _ _)
      · exact p2_12.property.trans (seqGate_eq _ _)
      · exact p2_13.property.trans (seqGate_eq _ _)
      · exact p2_14.property.trans (seqGate_eq _ _)
      · exact p2_15.property.trans (seqGate_eq _ _)
      · exact p2_16.property.trans (seqGate_eq _ _)
      · exact p2_17.property.trans (seqGate_eq _ _)
      · exact p2_18.property.trans (seqGate_eq _ _)
    )
    [c2_0.val, c2_1.val, c2_2.val, c2_3.val, c2_4.val, c2_5.val, c2_6.val, c2_7.val, c2_8.val, c2_9.val]
    (fun r => by
      rcases r with ⟨r, hr⟩
      change r < 10 at hr
      dsimp only
      interval_cases r
      · exact c2_0.property.trans (seqGate_eq _ _)
      · exact c2_1.property.trans (seqGate_eq _ _)
      · exact c2_2.property.trans (seqGate_eq _ _)
      · exact c2_3.property.trans (seqGate_eq _ _)
      · exact c2_4.property.trans (seqGate_eq _ _)
      · exact c2_5.property.trans (seqGate_eq _ _)
      · exact c2_6.property.trans (seqGate_eq _ _)
      · exact c2_7.property.trans (seqGate_eq _ _)
      · exact c2_8.property.trans (seqGate_eq _ _)
      · exact c2_9.property.trans (seqGate_eq _ _)
    )

end SmallModAP.Q23FacA0B0D11
