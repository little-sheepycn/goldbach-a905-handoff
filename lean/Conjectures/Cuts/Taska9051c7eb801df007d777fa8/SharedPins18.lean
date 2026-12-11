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
private theorem b0 : T 25 28294 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : T 25 28326 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : T 25 28358 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : T 25 28390 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : T 25 28422 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : T 25 28454 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : T 25 28486 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : T 25 28518 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : T 25 28550 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : T 25 28582 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : T 25 28614 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : T 25 28646 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : T 25 28678 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : T 25 28710 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : T 25 28742 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : T 25 28774 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : T 25 28806 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : T 25 28838 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : T 25 28870 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : T 25 28902 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : T 25 28934 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : T 25 28966 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : T 25 28998 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : T 25 29030 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : T 25 29062 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : T 25 29094 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : T 25 29126 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : T 25 29158 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : T 25 29190 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : T 25 29222 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : T 25 29254 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : T 25 29286 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : T 25 29318 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : T 25 29350 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : T 25 29382 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : T 25 29414 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : T 25 29446 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : T 25 29478 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : T 25 29510 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : T 25 29542 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : T 25 29574 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : T 25 29606 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : T 25 29638 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : T 25 29670 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : T 25 29702 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : T 25 29734 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : T 25 29766 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : T 25 29798 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : T 25 29830 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : T 25 29862 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : T 25 29894 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : T 25 29926 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : T 25 29958 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : T 25 29990 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : T 25 30022 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : T 25 30054 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : T 25 30086 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : T 25 30118 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : T 25 30150 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : T 25 30182 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : T 25 30214 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : T 25 30246 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : T 25 30278 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : T 25 30310 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : T 25 30342 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : T 25 30374 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : T 25 30406 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : T 25 30438 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : T 25 30470 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : T 25 30502 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : T 25 30534 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : T 25 30566 19 := tb
private theorem u0 : T 25 28294 64 := tileJoin b0 b1
private theorem u1 : T 25 28358 64 := tileJoin b2 b3
private theorem u2 : T 25 28422 64 := tileJoin b4 b5
private theorem u3 : T 25 28486 64 := tileJoin b6 b7
private theorem u4 : T 25 28550 64 := tileJoin b8 b9
private theorem u5 : T 25 28614 64 := tileJoin b10 b11
private theorem u6 : T 25 28678 64 := tileJoin b12 b13
private theorem u7 : T 25 28742 64 := tileJoin b14 b15
private theorem u8 : T 25 28806 64 := tileJoin b16 b17
private theorem u9 : T 25 28870 64 := tileJoin b18 b19
private theorem u10 : T 25 28934 64 := tileJoin b20 b21
private theorem u11 : T 25 28998 64 := tileJoin b22 b23
private theorem u12 : T 25 29062 64 := tileJoin b24 b25
private theorem u13 : T 25 29126 64 := tileJoin b26 b27
private theorem u14 : T 25 29190 64 := tileJoin b28 b29
private theorem u15 : T 25 29254 64 := tileJoin b30 b31
private theorem u16 : T 25 29318 64 := tileJoin b32 b33
private theorem u17 : T 25 29382 64 := tileJoin b34 b35
private theorem u18 : T 25 29446 64 := tileJoin b36 b37
private theorem u19 : T 25 29510 64 := tileJoin b38 b39
private theorem u20 : T 25 29574 64 := tileJoin b40 b41
private theorem u21 : T 25 29638 64 := tileJoin b42 b43
private theorem u22 : T 25 29702 64 := tileJoin b44 b45
private theorem u23 : T 25 29766 64 := tileJoin b46 b47
private theorem u24 : T 25 29830 64 := tileJoin b48 b49
private theorem u25 : T 25 29894 64 := tileJoin b50 b51
private theorem u26 : T 25 29958 64 := tileJoin b52 b53
private theorem u27 : T 25 30022 64 := tileJoin b54 b55
private theorem u28 : T 25 30086 64 := tileJoin b56 b57
private theorem u29 : T 25 30150 64 := tileJoin b58 b59
private theorem u30 : T 25 30214 64 := tileJoin b60 b61
private theorem u31 : T 25 30278 64 := tileJoin b62 b63
private theorem u32 : T 25 30342 64 := tileJoin b64 b65
private theorem u33 : T 25 30406 64 := tileJoin b66 b67
private theorem u34 : T 25 30470 64 := tileJoin b68 b69
private theorem u35 : T 25 30534 51 := tileJoin b70 b71
private theorem u36 : T 25 28294 128 := tileJoin u0 u1
private theorem u37 : T 25 28422 128 := tileJoin u2 u3
private theorem u38 : T 25 28550 128 := tileJoin u4 u5
private theorem u39 : T 25 28678 128 := tileJoin u6 u7
private theorem u40 : T 25 28806 128 := tileJoin u8 u9
private theorem u41 : T 25 28934 128 := tileJoin u10 u11
private theorem u42 : T 25 29062 128 := tileJoin u12 u13
private theorem u43 : T 25 29190 128 := tileJoin u14 u15
private theorem u44 : T 25 29318 128 := tileJoin u16 u17
private theorem u45 : T 25 29446 128 := tileJoin u18 u19
private theorem u46 : T 25 29574 128 := tileJoin u20 u21
private theorem u47 : T 25 29702 128 := tileJoin u22 u23
private theorem u48 : T 25 29830 128 := tileJoin u24 u25
private theorem u49 : T 25 29958 128 := tileJoin u26 u27
private theorem u50 : T 25 30086 128 := tileJoin u28 u29
private theorem u51 : T 25 30214 128 := tileJoin u30 u31
private theorem u52 : T 25 30342 128 := tileJoin u32 u33
private theorem u53 : T 25 30470 115 := tileJoin u34 u35
private theorem u54 : T 25 28294 256 := tileJoin u36 u37
private theorem u55 : T 25 28550 256 := tileJoin u38 u39
private theorem u56 : T 25 28806 256 := tileJoin u40 u41
private theorem u57 : T 25 29062 256 := tileJoin u42 u43
private theorem u58 : T 25 29318 256 := tileJoin u44 u45
private theorem u59 : T 25 29574 256 := tileJoin u46 u47
private theorem u60 : T 25 29830 256 := tileJoin u48 u49
private theorem u61 : T 25 30086 256 := tileJoin u50 u51
private theorem u62 : T 25 30342 243 := tileJoin u52 u53
private theorem u63 : T 25 28294 512 := tileJoin u54 u55
private theorem u64 : T 25 28806 512 := tileJoin u56 u57
private theorem u65 : T 25 29318 512 := tileJoin u58 u59
private theorem u66 : T 25 29830 512 := tileJoin u60 u61
private theorem u67 : T 25 28294 1024 := tileJoin u63 u64
private theorem u68 : T 25 29318 1024 := tileJoin u65 u66
private theorem u69 : T 25 28294 2048 := tileJoin u67 u68
theorem tiles18 : Tiles 25 28294 2291 := tileJoin u69 u62

end SmallModAP.SharedPins
