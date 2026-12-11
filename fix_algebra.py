import pathlib
D = pathlib.Path("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8")
p = D/"AlgebraAll.lean"
L = p.read_text().split("\n")
i = next(k for k,l in enumerate(L) if l.startswith("theorem diagonal30"))
j = next(k for k in range(i, len(L)) if L[k].startswith("end SmallModAP.Cyclo30"))
triples = " | ".join(["⟨rfl, rfl, rfl⟩"] * 9)
new = [
 "set_option maxHeartbeats 0 in",
 "theorem diagonal30 {s1 s2 s3 c b : ℕ} (hs : ShapeAllowed s1 s2 s3)",
 "    (hc : c < s1 * s2 * s3) (hb : b < s1 * s2 * s3) :",
 "    (∑ d ∈ s3.divisors, paritySum s1 (fun p1 => paritySum s2 (fun p2 => entry30 s2 s3 p1 p2 d c b))) =",
 "      if c = b then ((s1 * s2 * s3 : ℕ) : ℤ) else 0 := by",
 "  rcases hs with " + triples,
 "  all_goals",
 "    interval_cases c <;> interval_cases b <;> decide +kernel",
]
L = L[:i] + new + L[j:]
text = "\n".join(L)
text = text.replace("FactorMixer.difference", "TraceMachine.difference")
for bits in ["(bits30 q 2 + 6)", "(bits30 q (1 + b) + 6)", "(bits30 q (a + b) + 6)"]:
    text = text.replace("(packFin " + bits + ")", "(fun f => packFin " + bits + " (List.ofFn f))")
text = text.replace("    unfold entry30 coord30 c1 c2 c3\n    dsimp only", "    unfold entry30 coord30 c1 c2 c3")
p.write_text(text)
print("fixed diagonal30:", i, j)
