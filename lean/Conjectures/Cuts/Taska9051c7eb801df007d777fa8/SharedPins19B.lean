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
private theorem b0 : T 9 58892 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : T 9 58924 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : T 9 58956 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : T 9 58988 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : T 9 59020 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : T 9 59052 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : T 9 59084 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : T 9 59116 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : T 9 59148 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : T 9 59180 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : T 9 59212 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : T 9 59244 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : T 9 59276 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : T 9 59308 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : T 9 59340 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : T 9 59372 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : T 9 59404 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : T 9 59436 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : T 9 59468 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : T 9 59500 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : T 9 59532 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : T 9 59564 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : T 9 59596 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : T 9 59628 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : T 9 59660 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : T 9 59692 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : T 9 59724 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : T 9 59756 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : T 9 59788 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : T 9 59820 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : T 9 59852 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : T 9 59884 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : T 9 59916 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : T 9 59948 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : T 9 59980 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : T 9 60012 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : T 9 60044 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : T 9 60076 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : T 9 60108 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : T 9 60140 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : T 9 60172 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : T 9 60204 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : T 9 60236 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : T 9 60268 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : T 9 60300 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : T 9 60332 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : T 9 60364 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : T 9 60396 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : T 9 60428 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : T 9 60460 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : T 9 60492 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : T 9 60524 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : T 9 60556 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : T 9 60588 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : T 9 60620 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : T 9 60652 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : T 9 60684 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : T 9 60716 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : T 9 60748 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : T 9 60780 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : T 9 60812 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : T 9 60844 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : T 9 60876 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : T 9 60908 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : T 9 60940 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : T 9 60972 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : T 9 61004 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : T 9 61036 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : T 9 61068 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : T 9 61100 32 := tb
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : T 9 61132 27 := tb
private theorem u0 : T 9 58892 64 := tileJoin b0 b1
private theorem u1 : T 9 58956 64 := tileJoin b2 b3
private theorem u2 : T 9 59020 64 := tileJoin b4 b5
private theorem u3 : T 9 59084 64 := tileJoin b6 b7
private theorem u4 : T 9 59148 64 := tileJoin b8 b9
private theorem u5 : T 9 59212 64 := tileJoin b10 b11
private theorem u6 : T 9 59276 64 := tileJoin b12 b13
private theorem u7 : T 9 59340 64 := tileJoin b14 b15
private theorem u8 : T 9 59404 64 := tileJoin b16 b17
private theorem u9 : T 9 59468 64 := tileJoin b18 b19
private theorem u10 : T 9 59532 64 := tileJoin b20 b21
private theorem u11 : T 9 59596 64 := tileJoin b22 b23
private theorem u12 : T 9 59660 64 := tileJoin b24 b25
private theorem u13 : T 9 59724 64 := tileJoin b26 b27
private theorem u14 : T 9 59788 64 := tileJoin b28 b29
private theorem u15 : T 9 59852 64 := tileJoin b30 b31
private theorem u16 : T 9 59916 64 := tileJoin b32 b33
private theorem u17 : T 9 59980 64 := tileJoin b34 b35
private theorem u18 : T 9 60044 64 := tileJoin b36 b37
private theorem u19 : T 9 60108 64 := tileJoin b38 b39
private theorem u20 : T 9 60172 64 := tileJoin b40 b41
private theorem u21 : T 9 60236 64 := tileJoin b42 b43
private theorem u22 : T 9 60300 64 := tileJoin b44 b45
private theorem u23 : T 9 60364 64 := tileJoin b46 b47
private theorem u24 : T 9 60428 64 := tileJoin b48 b49
private theorem u25 : T 9 60492 64 := tileJoin b50 b51
private theorem u26 : T 9 60556 64 := tileJoin b52 b53
private theorem u27 : T 9 60620 64 := tileJoin b54 b55
private theorem u28 : T 9 60684 64 := tileJoin b56 b57
private theorem u29 : T 9 60748 64 := tileJoin b58 b59
private theorem u30 : T 9 60812 64 := tileJoin b60 b61
private theorem u31 : T 9 60876 64 := tileJoin b62 b63
private theorem u32 : T 9 60940 64 := tileJoin b64 b65
private theorem u33 : T 9 61004 64 := tileJoin b66 b67
private theorem u34 : T 9 61068 64 := tileJoin b68 b69
private theorem u35 : T 9 58892 128 := tileJoin u0 u1
private theorem u36 : T 9 59020 128 := tileJoin u2 u3
private theorem u37 : T 9 59148 128 := tileJoin u4 u5
private theorem u38 : T 9 59276 128 := tileJoin u6 u7
private theorem u39 : T 9 59404 128 := tileJoin u8 u9
private theorem u40 : T 9 59532 128 := tileJoin u10 u11
private theorem u41 : T 9 59660 128 := tileJoin u12 u13
private theorem u42 : T 9 59788 128 := tileJoin u14 u15
private theorem u43 : T 9 59916 128 := tileJoin u16 u17
private theorem u44 : T 9 60044 128 := tileJoin u18 u19
private theorem u45 : T 9 60172 128 := tileJoin u20 u21
private theorem u46 : T 9 60300 128 := tileJoin u22 u23
private theorem u47 : T 9 60428 128 := tileJoin u24 u25
private theorem u48 : T 9 60556 128 := tileJoin u26 u27
private theorem u49 : T 9 60684 128 := tileJoin u28 u29
private theorem u50 : T 9 60812 128 := tileJoin u30 u31
private theorem u51 : T 9 60940 128 := tileJoin u32 u33
private theorem u52 : T 9 61068 91 := tileJoin u34 b70
private theorem u53 : T 9 58892 256 := tileJoin u35 u36
private theorem u54 : T 9 59148 256 := tileJoin u37 u38
private theorem u55 : T 9 59404 256 := tileJoin u39 u40
private theorem u56 : T 9 59660 256 := tileJoin u41 u42
private theorem u57 : T 9 59916 256 := tileJoin u43 u44
private theorem u58 : T 9 60172 256 := tileJoin u45 u46
private theorem u59 : T 9 60428 256 := tileJoin u47 u48
private theorem u60 : T 9 60684 256 := tileJoin u49 u50
private theorem u61 : T 9 60940 219 := tileJoin u51 u52
private theorem u62 : T 9 58892 512 := tileJoin u53 u54
private theorem u63 : T 9 59404 512 := tileJoin u55 u56
private theorem u64 : T 9 59916 512 := tileJoin u57 u58
private theorem u65 : T 9 60428 512 := tileJoin u59 u60
private theorem u66 : T 9 58892 1024 := tileJoin u62 u63
private theorem u67 : T 9 59916 1024 := tileJoin u64 u65
private theorem u68 : T 9 58892 2048 := tileJoin u66 u67
theorem tiles19B : Tiles 9 58892 2267 := tileJoin u68 u61

end SmallModAP.SharedPins
