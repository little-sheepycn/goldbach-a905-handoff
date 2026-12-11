import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalars4
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalars8
import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.SharedScalars17

namespace SmallModAP.SharedScalars30
noncomputable def scalarOf {q : ℕ} (hm : SmallModAP.Good q) (m : Fin 7) : Scalar30 q (m.val + 1) :=
  if h9 : SmallModAP.refMod q = 9 then
    trimScalar30 h9 (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h9 <;> decide) (ref4 m)
  else if h25 : SmallModAP.refMod q = 25 then
    trimScalar30 h25 (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h25 <;> decide) (ref8 m)
  else
    have h49 : SmallModAP.refMod q = 49 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h9 h25 ⊢
    trimScalar30 h49 (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmallModAP.refMod] at h49 <;> decide) (ref17 m)

end SmallModAP.SharedScalars30
