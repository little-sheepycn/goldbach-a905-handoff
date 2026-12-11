import json
path = "/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"
params = json.load(open(path))
START_BIN = {9: 14486607, 25: 7243303, 49: 3621651}
for k, p in params.items():
    sb = START_BIN[p["refMod"]]
    tb = p["topBin"]
    cc = (tb + 1 - sb + 3) // 4
    if cc != p["cellCount"]:
        q = p["q"]
        old = p["cellCount"]
        print(f"Fixing q={q}: cellCount {old} -> {cc} (nodeBin={sb+4*cc} vs topBin+1={tb+1})")
        p["cellCount"] = cc
with open(path, "w") as f:
    json.dump(params, f, indent=2)

qs = [int(k) for k in params.keys()]
cases = " | ".join(["rfl"] * len(qs))
good_def = " ∨ ".join([f"q = {q}" for q in qs])

lines = [
    "import Mathlib",
    "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters",
    "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh",
    "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge",
    "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank",
    "import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes",
    "",
    "namespace SmallModAP",
    "open PrimePowerAP",
    "",
    f"abbrev Good (q : ℕ) := {good_def}",
    "",
    "def threshold : ℕ → ℕ",
]
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['threshold']}")
lines.append("  | _ => 0")
lines.append("")
lines.append("def refMod : ℕ → ℕ")
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['refMod']}")
lines.append("  | _ => 9")
lines.append("")
lines.append("theorem refGood {q : ℕ} (hm : Good q) : PrimePowerAP.HistBank.Good (refMod q) := by")
lines.append(f"  rcases hm with {cases} <;> decide")
lines.append("")
lines.extend([
    "def rate (q : ℕ) : ℕ+ := PrimePowerAP.Mesh.rate (refMod q)",
    "def baseBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.baseBin (refMod q)",
    "def capBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.capBin (refMod q)",
    "def startBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.startBin (refMod q)",
    "def seed (q : ℕ) : ℕ := PrimePowerAP.Mesh.seed (refMod q)",
    "def width (q : ℕ) : ℕ := PrimePowerAP.PackedPower.width (refMod q)",
    "def depth (q : ℕ) : ℕ := PrimePowerAP.TileEdges.depth (refMod q)",
    "def gridDepth (q : ℕ) : ℕ := PrimePowerAP.NodeMoments.gridDepth (refMod q)",
    "",
    "def topBin : ℕ → ℕ",
])
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['topBin']}")
lines.append("  | _ => 1")
lines.append("")
lines.append("def cellCount : ℕ → ℕ")
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['cellCount']}")
lines.append("  | _ => 1")
lines.extend([
    "",
    "def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i",
    "def node (q i : ℕ) : ℕ := PrimePowerAP.Edges.up (PrimePowerAP.Edges.atIndex (seed q) (nodeBin q i)).1",
    "def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q",
    "def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q",
    "",
    "theorem seed_ok {q : ℕ} (hm : Good q) :",
    "    PrimePowerAP.Edges.Covers (rate q) 1 (PrimePowerAP.Edges.unit (seed q)) :=",
    "  PrimePowerAP.Mesh.seed_ok (refGood hm)",
    "",
    "private def pinsQuick (s n j : ℕ) : Bool :=",
    "  let l := PrimePowerAP.TileEdges.quick s j",
    "  let u := PrimePowerAP.TileEdges.quick s (j + 1)",
    "  PrimePowerAP.Edges.exactEdge l && PrimePowerAP.Edges.exactEdge u &&",
    "    decide (PrimePowerAP.Edges.up l.1 ≤ n) && decide (n < PrimePowerAP.Edges.up u.1)",
    "",
    "private theorem pinsQuick_eq (s n j : ℕ) : pinsQuick s n j = PrimePowerAP.Mesh.pins s n j := by",
    "  simp only [pinsQuick, PrimePowerAP.Mesh.pins, PrimePowerAP.TileEdges.quick_eq]",
    "",
    "theorem pin_constants {q : ℕ} (hm : Good q) :",
    "    PrimePowerAP.BinTransfer.logBin (rate q) 43 = baseBin q ∧",
    "    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000 = capBin q ∧",
    "    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000000 = startBin q ∧",
    "    PrimePowerAP.BinTransfer.logBin (rate q) (threshold q) = topBin q := by",
    "  have hr := PrimePowerAP.Mesh.pin_constants (refGood hm)",
    "  have ht : PrimePowerAP.Mesh.pins (seed q) (threshold q) (topBin q) = true := by",
    "    rw [← pinsQuick_eq]",
    f"    rcases hm with {cases} <;> decide +kernel",
    f"  have hpos : 0 < threshold q := by rcases hm with {cases} <;> decide",
    "  exact ⟨hr.1, hr.2.1, hr.2.2.1, PrimePowerAP.Mesh.pins_sound (seed_ok hm) hpos ht⟩",
    "",
    "theorem endpoints {q : ℕ} (hm : Good q) :",
    "    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧",
    "    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by",
    "  simp only [node, ← PrimePowerAP.TileEdges.quick_eq]",
    f"  rcases hm with {cases} <;> decide +kernel",
    "",
    "theorem modulus_dvd_wheel4 {q : ℕ} (hm : Good q) : q ∣ PrimePowerAP.LogShort.wheel ^ 4 := by",
    f"  rcases hm with {cases} <;> decide",
    "",
    "def errNum : ℕ → ℕ",
])
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['errNum']}")
lines.append("  | _ => 0")
lines.append("")
lines.append("noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / PrimePowerAP.Rank.denominator q")
lines.append("")
lines.append("noncomputable def uniform : ℕ → ℝ")
for q in qs:
    p = params[str(q)]
    lines.append(f"  | {q} => {p['uniform_num']} / {p['uniform_den']}")
lines.append("  | _ => 0")
lines.append("")
lines.append("def allowance : ℕ → ℕ")
for q in qs:
    lines.append(f"  | {q} => {params[str(q)]['allowance']}")
lines.append("  | _ => 0")
lines.extend([
    "",
    "def fac (q : ℕ) := PrimePowerAP.Center.F * PrimePowerAP.Rank.denominator q",
    "def den (q : ℕ) := 840 * (rate q : ℕ) * fac q",
    "",
    "end SmallModAP",
])

out_path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task4965c3c4fedf336e1b44af7d/Parameters.lean"
with open(out_path, "w") as f:
    f.write("\n".join(lines) + "\n")
print(f"Wrote {out_path} ({len(lines)} lines)")
