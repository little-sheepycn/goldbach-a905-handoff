import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Base

namespace SmallModAP.Q11FacA0B0D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
theorem hq : SmallModAP.Good 11 := by decide
theorem hp1 : ValidParity (s1 11) false := Or.inl rfl
theorem hp2 : ValidParity (s2 11) false := Or.inl rfl
theorem hd : 5 ∣ s3 11 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box1 : {v : List ℕ // v = packedLayer1 hq false false hp1 hp2 hd Q11Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer1 : Layer30 chart 1 := fromPackedLayer1 hq false false hp1 hp2 hd Q11Base.c1 box1.val box1.property
end SmallModAP.Q11FacA0B0D5

namespace SmallModAP.Q11FacA0B1D5
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
theorem hq : SmallModAP.Good 11 := by decide
theorem hp1 : ValidParity (s1 11) false := Or.inl rfl
theorem hp2 : ValidParity (s2 11) true := Or.inr rfl
theorem hd : 5 ∣ s3 11 := by decide
noncomputable abbrev chart := table30 hq false true hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box1 : {v : List ℕ // v = packedLayer1 hq false true hp1 hp2 hd Q11Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer1 : Layer30 chart 1 := fromPackedLayer1 hq false true hp1 hp2 hd Q11Base.c1 box1.val box1.property
end SmallModAP.Q11FacA0B1D5
