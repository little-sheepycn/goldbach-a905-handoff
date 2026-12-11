import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q51Blocks
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll

namespace SmallModAP.Q17Base

noncomputable def base : ScalarLayers30.Input30 17 :=
  ScalarLayers30.of_divisor30 (q := 17) (Q := 51) (d := 14) (by decide) (by decide) (by decide)
    (CompositeAP.Q51Hist.root.data)
    (fun w lo hi A hA => by
      have h := CompositeAP.Q51Hist.root.correct w (by omega) (by omega) A hA
      convert h using 2; rfl)
    (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = base.data (SmallModAP.width 17) 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = base.data (SmallModAP.width 17) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = base.data (SmallModAP.width 17) 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = base.data (SmallModAP.width 17) 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word4 : {v : ℕ // v = base.data (SmallModAP.width 17) 4} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word5 : {v : ℕ // v = base.data (SmallModAP.width 17) 5} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word6 : {v : ℕ // v = base.data (SmallModAP.width 17) 6} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word7 : {v : ℕ // v = base.data (SmallModAP.width 17) 7} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word8 : {v : ℕ // v = base.data (SmallModAP.width 17) 8} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word9 : {v : ℕ // v = base.data (SmallModAP.width 17) 9} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word10 : {v : ℕ // v = base.data (SmallModAP.width 17) 10} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word11 : {v : ℕ // v = base.data (SmallModAP.width 17) 11} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word12 : {v : ℕ // v = base.data (SmallModAP.width 17) 12} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word13 : {v : ℕ // v = base.data (SmallModAP.width 17) 13} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word14 : {v : ℕ // v = base.data (SmallModAP.width 17) 14} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word15 : {v : ℕ // v = base.data (SmallModAP.width 17) 15} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def c1Val : ℕ → ℕ
  | 0 => c1Word0.val
  | 1 => c1Word1.val
  | 2 => c1Word2.val
  | 3 => c1Word3.val
  | 4 => c1Word4.val
  | 5 => c1Word5.val
  | 6 => c1Word6.val
  | 7 => c1Word7.val
  | 8 => c1Word8.val
  | 9 => c1Word9.val
  | 10 => c1Word10.val
  | 11 => c1Word11.val
  | 12 => c1Word12.val
  | 13 => c1Word13.val
  | 14 => c1Word14.val
  | 15 => c1Word15.val
  | _ => 0

noncomputable def c1 : ClassProduct30.Rows30 17 1 :=
  ClassProduct30.startRows30 (by decide) base c1Val (by
    intro c hc
    change c < 16 at hc
    interval_cases c
    · exact c1Word0.property
    · exact c1Word1.property
    · exact c1Word2.property
    · exact c1Word3.property
    · exact c1Word4.property
    · exact c1Word5.property
    · exact c1Word6.property
    · exact c1Word7.property
    · exact c1Word8.property
    · exact c1Word9.property
    · exact c1Word10.property
    · exact c1Word11.property
    · exact c1Word12.property
    · exact c1Word13.property
    · exact c1Word14.property
    · exact c1Word15.property
  )

end SmallModAP.Q17Base
