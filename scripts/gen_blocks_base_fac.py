import json, os

gc = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/group_cyclo_4965.json"))
params = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"))
groups = {int(k): v for k, v in gc["groups"].items()}
qs = sorted(groups.keys())

out_dir = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task4965c3c4fedf336e1b44af7d"

# 1. Generate 8 Q{q}Blocks.lean files (q=12 from Q15Blocks, q in {16,19,20,23,24,28,29} from Q21Blocks)
src15 = open("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task1e6f865cb896baafce502f88/Q15Blocks.lean").read()
src21 = open("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task1e6f865cb896baafce502f88/Q21Blocks.lean").read()

def adapt_blocks(src, src_q, dst_q):
    s = src
    s = s.replace("import Conjectures.Cuts.Task1e6f865cb896baafce502f88.BridgeAndCheck",
                  "import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.BridgeAndCheck")
    s = s.replace(f"CompositeAP.Q{src_q}Hist", f"SmallModAP.Q{dst_q}Hist")
    s = s.replace("CompositeAP.HistBank2", "SmallModAP.HistBank30")
    s = s.replace("CompositeAP.CompositeBand", "SmallModAP.CompositeBand")
    s = s.replace(f"CompositeAP.Good {src_q}", f"SmallModAP.HistBank30.DirectMod {dst_q}")
    s = s.replace("Block2", "Block30")
    s = s.replace("e2 ", "e30 ")
    s = s.replace("startBinAt2", "startBinAt30")
    s = s.replace("join2", "join30")
    s = s.replace("empty2 hq", f"empty30 (by decide)")
    s = s.replace(f"ScalarLayers2.Input2 {src_q}", f"ScalarLayers30.Input30 {dst_q}")
    s = s.replace("ScalarLayers2.of_block2 hq root (by decide)",
                  "ScalarLayers30.of_block30 (by decide) root (by decide) (by decide)")
    # Replace modulus literal in ms/mw/mf/B
    s = s.replace(f"B := Block30 {src_q}", f"B := Block30 {dst_q}")
    s = s.replace(f"e30 {src_q} (startBinAt30 {src_q}", f"e30 {dst_q} (startBinAt30 {dst_q}")
    s = s.replace(f"permute2 {src_q}", f"permute2 {dst_q}")
    s = s.replace(f"SingleGap.project {src_q}", f"SingleGap.project {dst_q}")
    s = s.replace(f"ncycles {src_q}", f"ncycles {dst_q}")
    s = s.replace(f"swProject2 {src_q}", f"swProject2 {dst_q}")
    s = s.replace(f"SmallWindow.cap {src_q}", f"SmallWindow.cap {dst_q}")
    s = s.replace(f"projected2 {src_q}", f"projected2 {dst_q}")
    return s

direct_qs = [12, 16, 19, 20, 23, 24, 28, 29]
for q in direct_qs:
    s = adapt_blocks(src15, 15, q) if q == 12 else adapt_blocks(src21, 21, q)
    p = os.path.join(out_dir, f"Q{q}Blocks.lean")
    with open(p, "w") as f:
        f.write(s)
print(f"Wrote 8 Blocks files: {direct_qs}")

# 2. Generate 16 Q{q}Base.lean files
# Divisor sources: (parent_Q, import_mod, root_expr, d_exp, kind)
# kind = '0ad' (PrimePowerAP.HistBank.Block), '1e6' (CompositeAP.HistBank2.Block2), '4965' (SmallModAP.HistBank30.Block30)
div_sources = {
    3:  (9,  "Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA",     "PrimePowerAP.Q9Hist.root",     16, "0ad"),
    4:  (12, "Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q12Blocks",  "SmallModAP.Q12Hist.root",      16, "4965"),
    5:  (15, "Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q15Blocks",  "CompositeAP.Q15Hist.root",     16, "1e6"),
    7:  (21, "Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q21Blocks",  "CompositeAP.Q21Hist.root",     15, "1e6"),
    8:  (24, "Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q24Blocks",  "SmallModAP.Q24Hist.root",      15, "4965"),
    11: (33, "Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q33Blocks",  "CompositeAP.Q33Hist.root",     15, "1e6"),
    13: (39, "Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q39Blocks",  "CompositeAP.Q39Hist.root",     14, "1e6"),
    17: (51, "Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q51Blocks",  "CompositeAP.Q51Hist.root",     14, "1e6"),
}

for q in qs:
    s1, s2, s3, _, _, _ = groups[q]
    sz = s1 * s2 * s3
    lines = []
    if q in direct_qs:
        lines.append(f"import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q{q}Blocks")
        lines.append("")
        lines.append(f"namespace SmallModAP.Q{q}Base")
        base_expr = f"Q{q}Hist.base"
    else:
        Q, imp, root_expr, dexp, kind = div_sources[q]
        lines.append(f"import {imp}")
        lines.append("import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll")
        lines.append("")
        lines.append(f"namespace SmallModAP.Q{q}Base")
        lines.append("")
        lines.append(f"noncomputable def base : ScalarLayers30.Input30 {q} :=")
        lines.append(f"  ScalarLayers30.of_divisor30 (q := {q}) (Q := {Q}) (d := {dexp}) (by decide) (by decide) (by decide)")
        lines.append(f"    ({root_expr}.data)")
        lines.append(f"    (fun w lo hi A hA => by")
        lines.append(f"      have h := {root_expr}.correct w (by omega) (by omega) A hA")
        lines.append(f"      simpa only [PrimePowerAP.HistBank.startBinAt, PrimePowerAP.HistBank.hist,")
        lines.append(f"        SmallModAP.HistBank30.startBinAt30, SmallModAP.HistBank30.hist30,")
        if kind == "1e6":
            lines.append(f"        CompositeAP.HistBank2.startBinAt2, CompositeAP.HistBank2.hist2,")
        lines.append(f"        Nat.mul_zero, Nat.add_zero] using h)")
        lines.append(f"    (by decide)")
        base_expr = "base"
    lines.append("")
    for c in range(sz):
        lines.append("set_option maxRecDepth 65536 in")
        lines.append("set_option maxHeartbeats 0 in")
        lines.append(f"noncomputable def c1Word{c} : {{v : ℕ // v = {base_expr}.data (SmallModAP.width {q}) {c}}} := by")
        lines.append("  refine ⟨?v, ?c⟩")
        lines.append("  case c =>")
        lines.append("    conv => rhs; whnf")
        lines.append("")
    lines.append("private noncomputable def c1Val : ℕ → ℕ")
    for c in range(sz):
        lines.append(f"  | {c} => c1Word{c}.val")
    lines.append("  | _ => 0")
    lines.append("")
    lines.append(f"noncomputable def c1 : ClassProduct30.Rows30 {q} 1 :=")
    lines.append(f"  ClassProduct30.startRows30 (by decide) {base_expr} c1Val (by")
    lines.append("    intro c hc")
    lines.append(f"    change c < {sz} at hc")
    lines.append("    interval_cases c")
    for c in range(sz):
        lines.append(f"    · exact c1Word{c}.property")
    lines.append("  )")
    lines.append("")
    lines.append(f"end SmallModAP.Q{q}Base")
    with open(os.path.join(out_dir, f"Q{q}Base.lean"), "w") as f:
        f.write("\n".join(lines) + "\n")
print(f"Wrote 16 Base files")

# 3. Generate Q{q}Fac.lean files (1 file per modulus — max ~16 KiB each, well under 128 KiB!)
for q in qs:
    s1, s2, s3, _, _, _ = groups[q]
    p1s = [False, True] if s1 == 2 else [False]
    p2s = [False, True] if s2 == 2 else [False]
    divs = [d for d in range(1, s3 + 1) if s3 % d == 0]
    lines = [
        "import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.AlgebraAll",
        f"import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.Q{q}Base",
        "",
    ]
    for p1 in p1s:
        for p2 in p2s:
            for d in divs:
                p1s_str = "1" if p1 else "0"
                p2s_str = "1" if p2 else "0"
                p1_lean = "true" if p1 else "false"
                p2_lean = "true" if p2 else "false"
                hp1 = "Or.inr rfl" if p1 else "Or.inl rfl"
                hp2 = "Or.inr rfl" if p2 else "Or.inl rfl"
                ns = f"SmallModAP.Q{q}FacA{p1s_str}B{p2s_str}D{d}"
                lines.append(f"namespace {ns}")
                lines.append("open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30")
                lines.append(f"private theorem hq : SmallModAP.Good {q} := by decide")
                lines.append(f"private theorem hp1 : ValidParity (s1 {q}) {p1_lean} := {hp1}")
                lines.append(f"private theorem hp2 : ValidParity (s2 {q}) {p2_lean} := {hp2}")
                lines.append(f"private theorem hd : {d} ∣ s3 {q} := by decide")
                lines.append(f"noncomputable abbrev chart := table30 hq {p1_lean} {p2_lean} hp1 hp2 hd")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append(f"private noncomputable def box2 : {{v : ℕ // v = packedOutputsFrom1 hq {p1_lean} {p2_lean} hp1 hp2 hd Q{q}Base.c1}} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append(f"noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq {p1_lean} {p2_lean} hp1 hp2 hd Q{q}Base.c1 box2.val box2.property")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append(f"private noncomputable def box3 : {{v : ℕ // v = packedOutputs1With hq hd Q{q}Base.c1 layer2}} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append(f"noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q{q}Base.c1 layer2 box3.val box3.property")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append("private noncomputable def box4 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer2 true} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append("noncomputable def layer4 : Layer30 chart 4 := fromPacked2 hq hd layer2 layer2 true (fun _ => rfl) box4.val box4.property")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append("private noncomputable def box5 : {v : ℕ // v = packedOutputs2 hq hd layer2 layer3 false} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append("noncomputable def layer5 : Layer30 chart 5 := fromPacked2 hq hd layer2 layer3 false (fun h => Bool.noConfusion h) box5.val box5.property")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append("private noncomputable def box6 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer3 true} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append("noncomputable def layer6 : Layer30 chart 6 := fromPacked2 hq hd layer3 layer3 true (fun _ => rfl) box6.val box6.property")
                lines.append("")
                lines.append("set_option maxRecDepth 65536 in")
                lines.append("set_option maxHeartbeats 0 in")
                lines.append("private noncomputable def box7 : {v : ℕ // v = packedOutputs2 hq hd layer3 layer4 false} := by")
                lines.append("  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf")
                lines.append("noncomputable def layer7 : Layer30 chart 7 := fromPacked2 hq hd layer3 layer4 false (fun h => Bool.noConfusion h) box7.val box7.property")
                lines.append(f"end {ns}\n")
    with open(os.path.join(out_dir, f"Q{q}Fac.lean"), "w") as f:
        f.write("\n".join(lines) + "\n")
print("Wrote 16 Fac files")
