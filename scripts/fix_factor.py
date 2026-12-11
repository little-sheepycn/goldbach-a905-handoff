import pathlib
D = pathlib.Path("/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8")
p = D/"AlgebraFactor.lean"
L = p.read_text().split("\n")
i = next(k for k,l in enumerate(L) if l.startswith("private def packFin (w : ℕ) : List ℕ → ℕ"))
j = next(k for k,l in enumerate(L) if l.startswith("noncomputable def packedOutputsFrom1"))
block = '''def packFinAux (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : (k : ℕ) → k ≤ h → ℕ
  | 0, _ => 0
  | k + 1, hk => packFinAux s f k (by omega) + (f ⟨k, hk⟩ <<< (s * k))

def packFin (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : ℕ := packFinAux s f h (le_refl h)
def unpackFin (s r w : ℕ) : ℕ := (w >>> (s * r)) &&& ((1 <<< s) - 1)

theorem packFinAux_eq (s : ℕ) {h : ℕ} (f : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) :
    packFinAux s f k hk = packed s k (fun i => if hi : i < h then f ⟨i, hi⟩ else 0) := by
  induction k with
  | zero => simp [packFinAux, PrimePowerAP.WordOps.packed, PrimePowerAP.Packing.word]
  | succ k ih =>
    rw [packFinAux, ih (by omega)]
    simp only [PrimePowerAP.WordOps.packed, PrimePowerAP.Packing.word, Finset.sum_range_succ, dite_eq_left (by omega : k < h), Nat.shiftLeft_eq, pow_mul]

theorem unpackFin_packFin {s h : ℕ} (f : Fin h → ℕ)
    (hfit : ∀ r : Fin h, f r < 2 ^ s) (r : Fin h) :
    unpackFin s r.val (packFin s f) = f r := by
  rw [packFin, packFinAux_eq]
  have hf : ∀ i < h, (if hi : i < h then f ⟨i, hi⟩ else 0) < 2 ^ s := by
    intro i hi; simp only [dite_eq_left hi]; exact hfit ⟨i, hi⟩
  have h1 := Packing.lane_word s h _ hf r.isLt
  simp only [dite_eq_left r.isLt] at h1
  unfold unpackFin
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h1

private theorem collect_read {f : ℕ → ℕ} {h : ℕ} {α : Type} (next : (ℕ → ℕ) → α) :
    IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) h [] =
      next (fun i => if i < h then f i else 0) := by
  have hcoll (k : ℕ) (acc : List ℕ) :
      IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) k acc =
        next (IntegerMachine.read ((List.range k).map f ++ acc)) := by
    induction k generalizing acc with
    | zero => rfl
    | succ k ih =>
      rw [IntegerMachine.collect, IntegerMachine.force_eq, ih]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]
  rw [hcoll, List.append_nil]
  congr 1; funext i
  unfold IntegerMachine.read
  by_cases hi : i < h
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hi]
'''
L = L[:i] + block.split("\n") + L[j:]
text = "\n".join(L).replace("open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.ComponentCyclo", "open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.ClassProduct PrimePowerAP.ComponentCyclo")
for bits in ["(bits30 q 2 + 6)", "(bits30 q (1 + b) + 6)", "(bits30 q (a + b) + 6)"]:
    text = text.replace("(fun f => packFin " + bits + " (List.ofFn f))", "(packFin " + bits + ")")
p.write_text(text)
print("fixed Factor block:", i, j)
