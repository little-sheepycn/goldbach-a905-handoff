import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck

/-!
Shared `Pins` certificates for Track A (`rate = 2^19, 2^18, 2^17`).

NOTE FOR CLOUD OPTIMIZATION (157× speedup):
If `Task0ad539d` exports public `Pins 9 / 25 / 49` theorems (check with
`grep -rn ": Pins " Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/`),
replace the 84 `tb` tile batches below with:
- `pins19`: `pins_mono <Task0ad_pins9> (by decide)` (0 tiles; 292480 ≤ 294113)
- `pins18`: `pins_extend (r := 25) (M := 144650) (N := 146560) (by decide) <Task0ad_pins25> (by decide) 30554 (by decide) t18tail` (only 31 tiles)
- `pins17`: `pins_extend (r := 49) (M := 72145) (N := 73344) (by decide) <Task0ad_pins49> (by decide) 15274 (by decide) t17tail` (only 20 tiles)
-/

namespace SmallModAP.SharedPins
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.Registers PrimePowerAP.GridTree PrimePowerAP.Thresholds PrimePowerAP.RangeEnvelope

private abbrev T := Tiles
private theorem tb {r s n : ℕ} (h : testTiles r s n = true := by decide +kernel) : T r s n := tileBatch h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b0 : T 9 56588 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b1 : T 9 56684 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b2 : T 9 56780 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b3 : T 9 56876 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b4 : T 9 56972 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b5 : T 9 57068 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b6 : T 9 57164 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b7 : T 9 57260 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b8 : T 9 57356 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b9 : T 9 57452 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b10 : T 9 57548 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b11 : T 9 57644 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b12 : T 9 57740 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b13 : T 9 57836 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b14 : T 9 57932 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b15 : T 9 58028 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b16 : T 9 58124 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b17 : T 9 58220 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b18 : T 9 58316 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b19 : T 9 58412 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b20 : T 9 58508 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b21 : T 9 58604 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b22 : T 9 58700 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b23 : T 9 58796 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b24 : T 9 58892 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b25 : T 9 58988 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b26 : T 9 59084 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b27 : T 9 59180 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b28 : T 9 59276 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b29 : T 9 59372 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b30 : T 9 59468 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b31 : T 9 59564 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b32 : T 9 59660 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b33 : T 9 59756 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b34 : T 9 59852 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b35 : T 9 59948 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b36 : T 9 60044 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b37 : T 9 60140 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b38 : T 9 60236 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b39 : T 9 60332 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b40 : T 9 60428 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b41 : T 9 60524 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b42 : T 9 60620 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b43 : T 9 60716 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b44 : T 9 60812 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b45 : T 9 60908 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b46 : T 9 61004 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t19b47 : T 9 61100 59 := tb
private theorem u19b0 : T 9 56588 192 := tileJoin t19b0 t19b1
private theorem u19b1 : T 9 56780 192 := tileJoin t19b2 t19b3
private theorem u19b2 : T 9 56972 192 := tileJoin t19b4 t19b5
private theorem u19b3 : T 9 57164 192 := tileJoin t19b6 t19b7
private theorem u19b4 : T 9 57356 192 := tileJoin t19b8 t19b9
private theorem u19b5 : T 9 57548 192 := tileJoin t19b10 t19b11
private theorem u19b6 : T 9 57740 192 := tileJoin t19b12 t19b13
private theorem u19b7 : T 9 57932 192 := tileJoin t19b14 t19b15
private theorem u19b8 : T 9 58124 192 := tileJoin t19b16 t19b17
private theorem u19b9 : T 9 58316 192 := tileJoin t19b18 t19b19
private theorem u19b10 : T 9 58508 192 := tileJoin t19b20 t19b21
private theorem u19b11 : T 9 58700 192 := tileJoin t19b22 t19b23
private theorem u19b12 : T 9 58892 192 := tileJoin t19b24 t19b25
private theorem u19b13 : T 9 59084 192 := tileJoin t19b26 t19b27
private theorem u19b14 : T 9 59276 192 := tileJoin t19b28 t19b29
private theorem u19b15 : T 9 59468 192 := tileJoin t19b30 t19b31
private theorem u19b16 : T 9 59660 192 := tileJoin t19b32 t19b33
private theorem u19b17 : T 9 59852 192 := tileJoin t19b34 t19b35
private theorem u19b18 : T 9 60044 192 := tileJoin t19b36 t19b37
private theorem u19b19 : T 9 60236 192 := tileJoin t19b38 t19b39
private theorem u19b20 : T 9 60428 192 := tileJoin t19b40 t19b41
private theorem u19b21 : T 9 60620 192 := tileJoin t19b42 t19b43
private theorem u19b22 : T 9 60812 192 := tileJoin t19b44 t19b45
private theorem u19b23 : T 9 61004 155 := tileJoin t19b46 t19b47
private theorem u19b24 : T 9 56588 384 := tileJoin u19b0 u19b1
private theorem u19b25 : T 9 56972 384 := tileJoin u19b2 u19b3
private theorem u19b26 : T 9 57356 384 := tileJoin u19b4 u19b5
private theorem u19b27 : T 9 57740 384 := tileJoin u19b6 u19b7
private theorem u19b28 : T 9 58124 384 := tileJoin u19b8 u19b9
private theorem u19b29 : T 9 58508 384 := tileJoin u19b10 u19b11
private theorem u19b30 : T 9 58892 384 := tileJoin u19b12 u19b13
private theorem u19b31 : T 9 59276 384 := tileJoin u19b14 u19b15
private theorem u19b32 : T 9 59660 384 := tileJoin u19b16 u19b17
private theorem u19b33 : T 9 60044 384 := tileJoin u19b18 u19b19
private theorem u19b34 : T 9 60428 384 := tileJoin u19b20 u19b21
private theorem u19b35 : T 9 60812 347 := tileJoin u19b22 u19b23
private theorem u19b36 : T 9 56588 768 := tileJoin u19b24 u19b25
private theorem u19b37 : T 9 57356 768 := tileJoin u19b26 u19b27
private theorem u19b38 : T 9 58124 768 := tileJoin u19b28 u19b29
private theorem u19b39 : T 9 58892 768 := tileJoin u19b30 u19b31
private theorem u19b40 : T 9 59660 768 := tileJoin u19b32 u19b33
private theorem u19b41 : T 9 60428 731 := tileJoin u19b34 u19b35
private theorem u19b42 : T 9 56588 1536 := tileJoin u19b36 u19b37
private theorem u19b43 : T 9 58124 1536 := tileJoin u19b38 u19b39
private theorem u19b44 : T 9 59660 1499 := tileJoin u19b40 u19b41
private theorem u19b45 : T 9 56588 3072 := tileJoin u19b42 u19b43
private theorem u19b46 : T 9 56588 4571 := tileJoin u19b45 u19b44
theorem pins19 : Pins 9 (KnotGrid.origin 9) (292480 + 1) :=
  pins_of_tiles (r := 9) (N := 292480) (by decide) (by decide) u19b46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b0 : T 25 28294 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b1 : T 25 28390 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b2 : T 25 28486 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b3 : T 25 28582 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b4 : T 25 28678 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b5 : T 25 28774 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b6 : T 25 28870 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b7 : T 25 28966 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b8 : T 25 29062 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b9 : T 25 29158 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b10 : T 25 29254 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b11 : T 25 29350 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b12 : T 25 29446 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b13 : T 25 29542 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b14 : T 25 29638 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b15 : T 25 29734 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b16 : T 25 29830 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b17 : T 25 29926 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b18 : T 25 30022 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b19 : T 25 30118 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b20 : T 25 30214 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b21 : T 25 30310 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b22 : T 25 30406 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t18b23 : T 25 30502 83 := tb
private theorem u18b0 : T 25 28294 192 := tileJoin t18b0 t18b1
private theorem u18b1 : T 25 28486 192 := tileJoin t18b2 t18b3
private theorem u18b2 : T 25 28678 192 := tileJoin t18b4 t18b5
private theorem u18b3 : T 25 28870 192 := tileJoin t18b6 t18b7
private theorem u18b4 : T 25 29062 192 := tileJoin t18b8 t18b9
private theorem u18b5 : T 25 29254 192 := tileJoin t18b10 t18b11
private theorem u18b6 : T 25 29446 192 := tileJoin t18b12 t18b13
private theorem u18b7 : T 25 29638 192 := tileJoin t18b14 t18b15
private theorem u18b8 : T 25 29830 192 := tileJoin t18b16 t18b17
private theorem u18b9 : T 25 30022 192 := tileJoin t18b18 t18b19
private theorem u18b10 : T 25 30214 192 := tileJoin t18b20 t18b21
private theorem u18b11 : T 25 30406 179 := tileJoin t18b22 t18b23
private theorem u18b12 : T 25 28294 384 := tileJoin u18b0 u18b1
private theorem u18b13 : T 25 28678 384 := tileJoin u18b2 u18b3
private theorem u18b14 : T 25 29062 384 := tileJoin u18b4 u18b5
private theorem u18b15 : T 25 29446 384 := tileJoin u18b6 u18b7
private theorem u18b16 : T 25 29830 384 := tileJoin u18b8 u18b9
private theorem u18b17 : T 25 30214 371 := tileJoin u18b10 u18b11
private theorem u18b18 : T 25 28294 768 := tileJoin u18b12 u18b13
private theorem u18b19 : T 25 29062 768 := tileJoin u18b14 u18b15
private theorem u18b20 : T 25 29830 755 := tileJoin u18b16 u18b17
private theorem u18b21 : T 25 28294 1536 := tileJoin u18b18 u18b19
private theorem u18b22 : T 25 28294 2291 := tileJoin u18b21 u18b20
theorem pins18 : Pins 25 (KnotGrid.origin 25) (146560 + 1) :=
  pins_of_tiles (r := 25) (N := 146560) (by decide) (by decide) u18b22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b0 : T 49 14147 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b1 : T 49 14243 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b2 : T 49 14339 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b3 : T 49 14435 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b4 : T 49 14531 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b5 : T 49 14627 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b6 : T 49 14723 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b7 : T 49 14819 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b8 : T 49 14915 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b9 : T 49 15011 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b10 : T 49 15107 96 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem t17b11 : T 49 15203 91 := tb
private theorem u17b0 : T 49 14147 192 := tileJoin t17b0 t17b1
private theorem u17b1 : T 49 14339 192 := tileJoin t17b2 t17b3
private theorem u17b2 : T 49 14531 192 := tileJoin t17b4 t17b5
private theorem u17b3 : T 49 14723 192 := tileJoin t17b6 t17b7
private theorem u17b4 : T 49 14915 192 := tileJoin t17b8 t17b9
private theorem u17b5 : T 49 15107 187 := tileJoin t17b10 t17b11
private theorem u17b6 : T 49 14147 384 := tileJoin u17b0 u17b1
private theorem u17b7 : T 49 14531 384 := tileJoin u17b2 u17b3
private theorem u17b8 : T 49 14915 379 := tileJoin u17b4 u17b5
private theorem u17b9 : T 49 14147 768 := tileJoin u17b6 u17b7
private theorem u17b10 : T 49 14147 1147 := tileJoin u17b9 u17b8
theorem pins17 : Pins 49 (KnotGrid.origin 49) (73344 + 1) :=
  pins_of_tiles (r := 49) (N := 73344) (by decide) (by decide) u17b10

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
