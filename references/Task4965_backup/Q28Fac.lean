import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.AlgebraAll
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q28Base

namespace SmallModAP.Q28FacA0B0D1
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) false := Or.inl rfl
private theorem hd : 1 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false false hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false false hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B0D1

namespace SmallModAP.Q28FacA0B0D2
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) false := Or.inl rfl
private theorem hd : 2 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false false hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false false hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B0D2

namespace SmallModAP.Q28FacA0B0D3
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) false := Or.inl rfl
private theorem hd : 3 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false false hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false false hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B0D3

namespace SmallModAP.Q28FacA0B0D6
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) false := Or.inl rfl
private theorem hd : 6 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false false hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false false hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false false hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B0D6

namespace SmallModAP.Q28FacA0B1D1
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) true := Or.inr rfl
private theorem hd : 1 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false true hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false true hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false true hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B1D1

namespace SmallModAP.Q28FacA0B1D2
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) true := Or.inr rfl
private theorem hd : 2 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false true hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false true hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false true hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B1D2

namespace SmallModAP.Q28FacA0B1D3
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) true := Or.inr rfl
private theorem hd : 3 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false true hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false true hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false true hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B1D3

namespace SmallModAP.Q28FacA0B1D6
open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30
private theorem hq : SmallModAP.Good 28 := by decide
private theorem hp1 : ValidParity (s1 28) false := Or.inl rfl
private theorem hp2 : ValidParity (s2 28) true := Or.inr rfl
private theorem hd : 6 ∣ s3 28 := by decide
noncomputable abbrev chart := table30 hq false true hp1 hp2 hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box2 : {v : ℕ // v = packedOutputsFrom1 hq false true hp1 hp2 hd Q28Base.c1} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq false true hp1 hp2 hd Q28Base.c1 box2.val box2.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box3 : {v : ℕ // v = packedOutputs1With hq hd Q28Base.c1 layer2} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q28Base.c1 layer2 box3.val box3.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by
  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property
end SmallModAP.Q28FacA0B1D6

