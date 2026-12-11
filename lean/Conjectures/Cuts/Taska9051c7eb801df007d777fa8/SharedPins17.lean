import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate

namespace SmallModAP.SharedPins
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.Registers PrimePowerAP.GridTree PrimePowerAP.Thresholds PrimePowerAP.RangeEnvelope

private abbrev T := Tiles
private theorem tb {r s n : ℕ} (h : testTiles r s n = true := by decide +kernel) : T r s n := tileBatch h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : T 49 14147 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : T 49 14179 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : T 49 14211 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : T 49 14243 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : T 49 14275 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : T 49 14307 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : T 49 14339 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : T 49 14371 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : T 49 14403 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : T 49 14435 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : T 49 14467 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : T 49 14499 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : T 49 14531 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : T 49 14563 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : T 49 14595 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : T 49 14627 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : T 49 14659 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : T 49 14691 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : T 49 14723 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : T 49 14755 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : T 49 14787 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : T 49 14819 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : T 49 14851 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : T 49 14883 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : T 49 14915 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : T 49 14947 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : T 49 14979 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : T 49 15011 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : T 49 15043 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : T 49 15075 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : T 49 15107 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : T 49 15139 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : T 49 15171 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : T 49 15203 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : T 49 15235 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : T 49 15267 27 := tb
private theorem u0 : T 49 14147 64 := tileJoin b0 b1
private theorem u1 : T 49 14211 64 := tileJoin b2 b3
private theorem u2 : T 49 14275 64 := tileJoin b4 b5
private theorem u3 : T 49 14339 64 := tileJoin b6 b7
private theorem u4 : T 49 14403 64 := tileJoin b8 b9
private theorem u5 : T 49 14467 64 := tileJoin b10 b11
private theorem u6 : T 49 14531 64 := tileJoin b12 b13
private theorem u7 : T 49 14595 64 := tileJoin b14 b15
private theorem u8 : T 49 14659 64 := tileJoin b16 b17
private theorem u9 : T 49 14723 64 := tileJoin b18 b19
private theorem u10 : T 49 14787 64 := tileJoin b20 b21
private theorem u11 : T 49 14851 64 := tileJoin b22 b23
private theorem u12 : T 49 14915 64 := tileJoin b24 b25
private theorem u13 : T 49 14979 64 := tileJoin b26 b27
private theorem u14 : T 49 15043 64 := tileJoin b28 b29
private theorem u15 : T 49 15107 64 := tileJoin b30 b31
private theorem u16 : T 49 15171 64 := tileJoin b32 b33
private theorem u17 : T 49 15235 59 := tileJoin b34 b35
private theorem u18 : T 49 14147 128 := tileJoin u0 u1
private theorem u19 : T 49 14275 128 := tileJoin u2 u3
private theorem u20 : T 49 14403 128 := tileJoin u4 u5
private theorem u21 : T 49 14531 128 := tileJoin u6 u7
private theorem u22 : T 49 14659 128 := tileJoin u8 u9
private theorem u23 : T 49 14787 128 := tileJoin u10 u11
private theorem u24 : T 49 14915 128 := tileJoin u12 u13
private theorem u25 : T 49 15043 128 := tileJoin u14 u15
private theorem u26 : T 49 15171 123 := tileJoin u16 u17
private theorem u27 : T 49 14147 256 := tileJoin u18 u19
private theorem u28 : T 49 14403 256 := tileJoin u20 u21
private theorem u29 : T 49 14659 256 := tileJoin u22 u23
private theorem u30 : T 49 14915 256 := tileJoin u24 u25
private theorem u31 : T 49 14147 512 := tileJoin u27 u28
private theorem u32 : T 49 14659 512 := tileJoin u29 u30
private theorem u33 : T 49 14147 1024 := tileJoin u31 u32
theorem tiles17 : Tiles 49 14147 1147 := tileJoin u33 u26

end SmallModAP.SharedPins
