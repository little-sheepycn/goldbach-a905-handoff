import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins19A
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins19B
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins18
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedPins17

namespace SmallModAP.SharedPins
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.Registers PrimePowerAP.GridTree PrimePowerAP.Thresholds PrimePowerAP.RangeEnvelope

theorem pins19 : Pins 9 (KnotGrid.origin 9) (292480 + 1) :=
  pins_of_tiles (r := 9) (N := 292480) (by decide) (by decide) (tileJoin tiles19A tiles19B)

theorem pins18 : Pins 25 (KnotGrid.origin 25) (146560 + 1) :=
  pins_of_tiles (r := 25) (N := 146560) (by decide) (by decide) tiles18

theorem pins17 : Pins 49 (KnotGrid.origin 49) (73344 + 1) :=
  pins_of_tiles (r := 49) (N := 73344) (by decide) (by decide) tiles17

set_option maxRecDepth 32768 in
theorem pinsOf {q : ℕ} (hm : SmallModAP.Good q) :
    Pins (SmallModAP.refMod q) (KnotGrid.origin (SmallModAP.refMod q)) (SmallModAP.cellCount q + 1) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins19 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins18 (by decide)
  · exact pins_mono pins17 (by decide)
  · exact pins_mono pins17 (by decide)
  · exact pins_mono pins17 (by decide)

end SmallModAP.SharedPins
