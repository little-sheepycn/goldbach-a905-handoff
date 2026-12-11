import pathlib, re

src = pathlib.Path("scripts/gen_algebra_all.py").read_text()
out = src

def rep(old, new):
    global out
    assert out.count(old) == 1, (out.count(old), old[:60])
    out = out.replace(old, new)

# 1) inputs: our data
rep('gc = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/group_cyclo_4965.json"))\nplans1128 = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/plans_11_28.json"))',
    'gc = json.load(open("data/group_cyclo_a905.json"))\nplans1128 = json.load(open("data/plans_a905.json"))')

# 2) restrict Good to the A-line 9 primes
rep('groups = {int(k): v for k, v in gc["groups"].items()}',
    'groups = {int(k): v for k, v in gc["groups"].items()}\nGOOD = [11, 13, 17, 19, 23, 29, 31, 37, 41]\ngroups = {q: groups[q] for q in GOOD}')

# 3) Supported30 = all divisors of s3 for the Good primes
rep('all_d = sorted(coord_words.keys())',
    'def _divisors(n):\n    return sorted({d for d in range(1, n + 1) if n % d == 0})\nall_d = sorted({d for q in qs for d in _divisors(groups[q][2])})')

# 4) emit plans for all non-smooth orders needed by A line
rep('for d_str in ["11", "28"]:', 'for d_str in ["11", "15", "18", "20", "28", "36", "40"]:')

# 5) our package
rep('import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.GroupAll',
    'import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll')
rep('out_path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task4965c3c4fedf336e1b44af7d/AlgebraAll.lean"',
    'out_path = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/AlgebraAll.lean"')

# 5b) weight slot is 4 bits: split |entry| = 16 into 15 + 1 (tag/index unchanged)
rep("""                        if val > 0:
                            assert val < 16 and j < 16
                            pos_list.append((tag << 8) | (j << 4) | val)""",
"""                        if val > 0:
                            assert val <= 16 and j < 16
                            for part in ([val] if val <= 15 else [15, val - 15]):
                                pos_list.append((tag << 8) | (j << 4) | part)""")
rep("""                        if val < 0:
                            assert -val < 16 and j < 16
                            neg_list.append((tag << 8) | (j << 4) | (-val))""",
"""                        if val < 0:
                            assert -val <= 16 and j < 16
                            for part in ([-val] if -val <= 15 else [15, -val - 15]):
                                neg_list.append((tag << 8) | (j << 4) | part)""")

# 5c) algebraic baseMult_table via CycloAlg
rep('import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll',
    'import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.CycloAlg\nimport Conjectures.Cuts.Taska9051c7eb801df007d777fa8.GroupAll')
rep("private theorem signBit_false (a : ℕ) : signBit false a = 1 := rfl",
"""private theorem signBit_false (a : ℕ) : signBit false a = 1 := rfl

theorem baseCoord_eq_coord (d r e : ℕ) : baseCoord d r e = CycloAlg.coord d r e := by
  unfold baseCoord CycloAlg.coord coordinateWord30 CycloAlg.coordinateWord
    PrimePowerAP.ComponentCyclo.digit SmallModAP.CycloAlg.digit
  rfl""")
rep("  rcases hd with {d_cases} <;> decide +kernel",
"""  have hd' : CycloAlg.Supported d := by rcases hd with {d_cases} <;> decide
  refine ⟨by rcases hd with {d_cases} <;> decide, ?_, ?_⟩
  · intro r a b
    simp only [baseCoord_eq_coord]
    rw [show CycloAlg.coord d r.val (a.val + b.val) =
        CycloAlg.coord d r.val (Nat.mod (a.val + b.val) d) from by
      unfold CycloAlg.coord
      exact (congrArg (fun x => CycloAlg.digit (CycloAlg.coordinateWord d) (r.val * d + x))
        (Nat.mod_mod (a.val + b.val) d)).symm]
    exact CycloAlg.coordinate_mul (d := d) hd' (dvd_refl d) r.isLt a.val b.val
  · rcases hd with {d_cases} <;> decide +kernel""")

rep("entry_mod_dvd hd (nmod_lt c hs.2.2) (nmod_lt b hs.2.2), hbt_cb]",
    "entry_mod_dvd (c := Nat.mod c (s3 q)) (b := Nat.mod b (s3 q)) hd (nmod_lt _ hs.2.2) (nmod_lt _ hs.2.2), hbt_cb]")

rep("have hbt_cb := hbt ⟨Nat.mod (c3 q c) d, nmod_lt _ hd0⟩ ⟨Nat.mod (c3 q b) d, nmod_lt _ hd0⟩",
    "have hbt_cb := hbt ⟨Nat.mod (Nat.mod c (s3 q)) d, nmod_lt _ hd0⟩ ⟨Nat.mod (Nat.mod b (s3 q)) d, nmod_lt _ hd0⟩")

rep("""    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (c3 q b) d) = baseCoord d j (c3 q b) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_b] at hbt_cb""",
    """    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (Nat.mod b (s3 q)) d) = baseCoord d j (Nat.mod b (s3 q)) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_b] at hbt_cb""")

rep("""    rw [hj_div23, hj_div3, Nat.zero_mod, Nat.add_zero, Nat.add_zero, hj_mod3,
      entry_mod_dvd hd (nmod_lt c hs.2.2) hj_lt, hj_mod_d]
    ring""",
    """    rw [hj_div23, hj_div3, hj_mod3,
      entry_mod_dvd hd (nmod_lt c hs.2.2) hj_lt, hj_mod_d]
    have h0 : Nat.mod 0 (s2 q) = 0 := rfl
    rw [h0, Nat.add_zero]
    ring""")

# 6) post-process the generated text
rep('text = "\\n".join(out)', '''text = "\\n".join(out)

# --- a905: extra choosePlan30 branches for the new orders ---
text = text.replace("""  by_cases h11 : d = 11
  · subst h11; exact ⟨plan11, rfl⟩""",
"""  by_cases h10 : d = 10
  · subst h10; exact ⟨PrimePowerAP.ComponentCyclo.plan10, rfl⟩
  by_cases h11 : d = 11
  · subst h11; exact ⟨plan11, rfl⟩""")
text = text.replace("""  by_cases h28 : d = 28
  · subst h28; exact ⟨plan28, rfl⟩""",
"""  by_cases h28 : d = 28
  · subst h28; exact ⟨plan28, rfl⟩
  by_cases h15 : d = 15
  · subst h15; exact ⟨plan15, rfl⟩
  by_cases h18 : d = 18
  · subst h18; exact ⟨plan18, rfl⟩
  by_cases h20 : d = 20
  · subst h20; exact ⟨plan20, rfl⟩
  by_cases h36 : d = 36
  · subst h36; exact ⟨plan36, rfl⟩
  by_cases h40 : d = 40
  · subst h40; exact ⟨plan40, rfl⟩""")

# final Supported30 rcases: 14 -> 20 branches
old_final = "  exact False.elim (by rcases hd with " + " | ".join(["rfl"] * 14) + " <;> contradiction)"
new_final = "  exact False.elim (by rcases hd with " + " | ".join(["rfl"] * 20) + " <;> contradiction)"
assert text.count(old_final) == 1, text.count(old_final)
text = text.replace(old_final, new_final)

# ShapeAllowed rcases: 13 shapes -> 9 shapes
old_shape = " | ".join(["⟨rfl, rfl, rfl⟩"] * 13)
new_shape = " | ".join(["⟨rfl, rfl, rfl⟩"] * 9)
assert text.count(old_shape) == 4, text.count(old_shape)
text = text.replace(old_shape, new_shape)
# plan10 lives in PrimePowerAP.IntegerPlans
text = text.replace("⟨PrimePowerAP.ComponentCyclo.plan10, rfl⟩", "⟨plan10, by funext r e; rfl⟩")''')

pathlib.Path("scripts/gen_algebra_all_a905.py").write_text(out)
print("wrote scripts/gen_algebra_all_a905.py")
