import json

params = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"))
qs = [int(k) for k in params.keys()]
cases = " | ".join(["rfl"] * len(qs))

path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task4965c3c4fedf336e1b44af7d/AnalyticHigh.lean"
src = open(path).read()

# Replace def slabs30 .. theorem slabs30_cover .. end of slabs30_cover
start_idx = src.index("def slabs30 : ℕ → List (ℕ × ℕ)")
end_idx = src.index("private lemma phiPrimComp_divisor_sum :")

lines = ["def slabs30 : ℕ → List (ℕ × ℕ)"]
for q in qs:
    sl = params[str(q)]["slabs"]
    s_strs = [f"({a}, {b})" for a, b in sl]
    lines.append(f"  | {q} => [" + ",\n      ".join(s_strs) + "]")
lines.append("  | _ => []\n")
lines.append("set_option maxHeartbeats 0 in")
lines.append("theorem slabs30_checked :")
lines.append("    ∀ q ∈ [" + ", ".join(map(str, qs)) + "], ∀ s ∈ slabs30 q,")
lines.append("      9000000000000 ≤ s.1 ∧ checkSlabEven s.1 s.2 q = true := by decide +kernel\n")
lines.append("noncomputable section")
lines.append("open scoped Classical\n")
lines.append("theorem slabs30_cover {q n : ℕ} (hq : SmallModAP.Good q)")
lines.append("    (h : SmallModAP.threshold q ≤ n) (hh : n ≤ 110000000000000) :")
lines.append("    ∃ s ∈ slabs30 q, s.1 ≤ n ∧ n ≤ s.2 := by")
lines.append(f"  rcases hq with {cases}")
for q in qs:
    sl = params[str(q)]["slabs"]
    th = params[str(q)]["threshold"]
    lines.append(f"  · change {th} ≤ n at h")
    for idx, (a, b) in enumerate(sl[:-1]):
        lines.append(f"    by_cases u{idx} : n ≤ {b}")
        lines.append(f"    · exact ⟨({a}, {b}), by decide, by omega, by omega⟩")
    a, b = sl[-1]
    lines.append(f"    exact ⟨({a}, {b}), by decide, by omega, by omega⟩")
lines.append("")

new_src = src[:start_idx] + "\n".join(lines) + "\n" + src[end_idx:]
with open(path, "w") as f:
    f.write(new_src)
print(f"Patched {path} ({len(new_src)} bytes)")
