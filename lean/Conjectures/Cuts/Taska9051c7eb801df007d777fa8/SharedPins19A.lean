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
private theorem b0 : T 9 56588 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : T 9 56620 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : T 9 56652 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : T 9 56684 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : T 9 56716 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : T 9 56748 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : T 9 56780 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : T 9 56812 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : T 9 56844 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : T 9 56876 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : T 9 56908 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : T 9 56940 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : T 9 56972 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : T 9 57004 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : T 9 57036 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : T 9 57068 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : T 9 57100 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : T 9 57132 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : T 9 57164 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : T 9 57196 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : T 9 57228 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : T 9 57260 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : T 9 57292 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : T 9 57324 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : T 9 57356 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : T 9 57388 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : T 9 57420 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : T 9 57452 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : T 9 57484 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : T 9 57516 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : T 9 57548 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : T 9 57580 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : T 9 57612 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : T 9 57644 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : T 9 57676 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : T 9 57708 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : T 9 57740 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : T 9 57772 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : T 9 57804 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : T 9 57836 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : T 9 57868 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : T 9 57900 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : T 9 57932 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : T 9 57964 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : T 9 57996 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : T 9 58028 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : T 9 58060 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : T 9 58092 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : T 9 58124 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : T 9 58156 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : T 9 58188 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : T 9 58220 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : T 9 58252 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : T 9 58284 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : T 9 58316 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : T 9 58348 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : T 9 58380 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : T 9 58412 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : T 9 58444 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : T 9 58476 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : T 9 58508 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : T 9 58540 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : T 9 58572 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : T 9 58604 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : T 9 58636 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : T 9 58668 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : T 9 58700 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : T 9 58732 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : T 9 58764 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : T 9 58796 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : T 9 58828 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : T 9 58860 32 := tb
private theorem u0 : T 9 56588 64 := tileJoin b0 b1
private theorem u1 : T 9 56652 64 := tileJoin b2 b3
private theorem u2 : T 9 56716 64 := tileJoin b4 b5
private theorem u3 : T 9 56780 64 := tileJoin b6 b7
private theorem u4 : T 9 56844 64 := tileJoin b8 b9
private theorem u5 : T 9 56908 64 := tileJoin b10 b11
private theorem u6 : T 9 56972 64 := tileJoin b12 b13
private theorem u7 : T 9 57036 64 := tileJoin b14 b15
private theorem u8 : T 9 57100 64 := tileJoin b16 b17
private theorem u9 : T 9 57164 64 := tileJoin b18 b19
private theorem u10 : T 9 57228 64 := tileJoin b20 b21
private theorem u11 : T 9 57292 64 := tileJoin b22 b23
private theorem u12 : T 9 57356 64 := tileJoin b24 b25
private theorem u13 : T 9 57420 64 := tileJoin b26 b27
private theorem u14 : T 9 57484 64 := tileJoin b28 b29
private theorem u15 : T 9 57548 64 := tileJoin b30 b31
private theorem u16 : T 9 57612 64 := tileJoin b32 b33
private theorem u17 : T 9 57676 64 := tileJoin b34 b35
private theorem u18 : T 9 57740 64 := tileJoin b36 b37
private theorem u19 : T 9 57804 64 := tileJoin b38 b39
private theorem u20 : T 9 57868 64 := tileJoin b40 b41
private theorem u21 : T 9 57932 64 := tileJoin b42 b43
private theorem u22 : T 9 57996 64 := tileJoin b44 b45
private theorem u23 : T 9 58060 64 := tileJoin b46 b47
private theorem u24 : T 9 58124 64 := tileJoin b48 b49
private theorem u25 : T 9 58188 64 := tileJoin b50 b51
private theorem u26 : T 9 58252 64 := tileJoin b52 b53
private theorem u27 : T 9 58316 64 := tileJoin b54 b55
private theorem u28 : T 9 58380 64 := tileJoin b56 b57
private theorem u29 : T 9 58444 64 := tileJoin b58 b59
private theorem u30 : T 9 58508 64 := tileJoin b60 b61
private theorem u31 : T 9 58572 64 := tileJoin b62 b63
private theorem u32 : T 9 58636 64 := tileJoin b64 b65
private theorem u33 : T 9 58700 64 := tileJoin b66 b67
private theorem u34 : T 9 58764 64 := tileJoin b68 b69
private theorem u35 : T 9 58828 64 := tileJoin b70 b71
private theorem u36 : T 9 56588 128 := tileJoin u0 u1
private theorem u37 : T 9 56716 128 := tileJoin u2 u3
private theorem u38 : T 9 56844 128 := tileJoin u4 u5
private theorem u39 : T 9 56972 128 := tileJoin u6 u7
private theorem u40 : T 9 57100 128 := tileJoin u8 u9
private theorem u41 : T 9 57228 128 := tileJoin u10 u11
private theorem u42 : T 9 57356 128 := tileJoin u12 u13
private theorem u43 : T 9 57484 128 := tileJoin u14 u15
private theorem u44 : T 9 57612 128 := tileJoin u16 u17
private theorem u45 : T 9 57740 128 := tileJoin u18 u19
private theorem u46 : T 9 57868 128 := tileJoin u20 u21
private theorem u47 : T 9 57996 128 := tileJoin u22 u23
private theorem u48 : T 9 58124 128 := tileJoin u24 u25
private theorem u49 : T 9 58252 128 := tileJoin u26 u27
private theorem u50 : T 9 58380 128 := tileJoin u28 u29
private theorem u51 : T 9 58508 128 := tileJoin u30 u31
private theorem u52 : T 9 58636 128 := tileJoin u32 u33
private theorem u53 : T 9 58764 128 := tileJoin u34 u35
private theorem u54 : T 9 56588 256 := tileJoin u36 u37
private theorem u55 : T 9 56844 256 := tileJoin u38 u39
private theorem u56 : T 9 57100 256 := tileJoin u40 u41
private theorem u57 : T 9 57356 256 := tileJoin u42 u43
private theorem u58 : T 9 57612 256 := tileJoin u44 u45
private theorem u59 : T 9 57868 256 := tileJoin u46 u47
private theorem u60 : T 9 58124 256 := tileJoin u48 u49
private theorem u61 : T 9 58380 256 := tileJoin u50 u51
private theorem u62 : T 9 58636 256 := tileJoin u52 u53
private theorem u63 : T 9 56588 512 := tileJoin u54 u55
private theorem u64 : T 9 57100 512 := tileJoin u56 u57
private theorem u65 : T 9 57612 512 := tileJoin u58 u59
private theorem u66 : T 9 58124 512 := tileJoin u60 u61
private theorem u67 : T 9 56588 1024 := tileJoin u63 u64
private theorem u68 : T 9 57612 1024 := tileJoin u65 u66
private theorem u69 : T 9 56588 2048 := tileJoin u67 u68
theorem tiles19A : Tiles 9 56588 2304 := tileJoin u69 u62

end SmallModAP.SharedPins
