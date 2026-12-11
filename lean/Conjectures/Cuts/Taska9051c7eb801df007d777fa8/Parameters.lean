import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.MeshExt


namespace SmallModAP
open PrimePowerAP.BinTransfer
open PrimePowerAP
open PrimePowerAP.Edges

/-! Per-modulus parameters for the cut `3 ≤ q ≤ 52, q odd`.

The 14 primes use five different log grids: 2^17 (large q), 2^18, 2^19 (which are
`Mesh.rate 49/25/9`) and the two extra rates 2^20 / 2^21 from `MeshExt`.
-/

abbrev Good (q : ℕ) :=
  q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41

def threshold : ℕ → ℕ
  | 3 => 10530000000000
  | 5 => 9530000000000
  | 7 => 9340000000000
  | 11 => 9290000000000
  | 13 => 9290000000000
  | 17 => 9310000000000
  | 19 => 9320000000000
  | 23 => 9340000000000
  | 29 => 9350000000000
  | 31 => 9350000000000
  | 37 => 9360000000000
  | 41 => 9350000000000
  | 43 => 9350000000000
  | 47 => 9350000000000
  | _ => 0

-- refMod: which HistBank data source (9/25/49) a modulus uses.
def refMod : ℕ → ℕ
  | 3 => 9
  | 5 => 9
  | 7 => 9
  | 11 => 9
  | 13 => 9
  | 17 => 9
  | 19 => 25
  | 23 => 25
  | 29 => 25
  | 31 => 49
  | 37 => 49
  | 41 => 49
  | 43 => 49
  | 47 => 49
  | _ => 9

def rate (q : ℕ) : ℕ+ := PrimePowerAP.Mesh.rate (refMod q)

def baseBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.baseBin (refMod q)

def capBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.capBin (refMod q)

def startBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.startBin (refMod q)

def seed (q : ℕ) : ℕ := PrimePowerAP.Mesh.seed (refMod q)

def depth : ℕ → ℕ
  | 3 => 26
  | 5 => 25
  | 7 => 25
  | 11 => 24
  | 13 => 24
  | 17 => 24
  | 19 => 23
  | 23 => 23
  | 29 => 23
  | _ => 22

def width : ℕ → ℕ
  | 3 => 22
  | 5 => 23
  | 7 => 23
  | 11 => 24
  | 13 => 24
  | 17 => 24
  | 19 => 25
  | 23 => 25
  | 29 => 25
  | _ => 26

def gridDepth : ℕ → ℕ
  | 3 => 21
  | 5 => 20
  | 7 => 20
  | 11 => 19
  | 13 => 19
  | 17 => 19
  | 19 => 18
  | 23 => 18
  | 29 => 18
  | _ => 17

def cellCount : ℕ → ℕ
  | 3 => 1234304
  | 5 => 591040
  | 7 => 585728
  | 11 => 292160
  | 13 => 292160
  | 17 => 292480
  | 19 => 146304
  | 23 => 146432
  | 29 => 146560
  | 31 => 73280
  | 37 => 73344
  | 41 => 73280
  | 43 => 73280
  | 47 => 73280
  | _ => 0

def allowance : ℕ → ℕ
  | 3 => 393
  | 5 => 388
  | 7 => 511
  | 11 => 436
  | 13 => 415
  | 17 => 468
  | 19 => 396
  | 23 => 302
  | 29 => 362
  | 31 => 387
  | 37 => 305
  | 41 => 386
  | 43 => 709
  | 47 => 755
  | _ => 0

/-- Denominator factor of the rank density: `φ(q)` when `q ∣ W` (density `φ(W) / (W * φ(q))`),
and `q` for `q = 43, 47` where `q ∤ W` (extended wheel `W * q`, density `φ(W) / (W * q)`). -/
def denFactor : ℕ → ℕ
  | 43 => 43
  | 47 => 47
  | q => Nat.totient q

def fac (q : ℕ) : ℕ := Center.F * (Rank.denominator q * denFactor q / Nat.totient q)
def den (q : ℕ) : ℕ := 840 * (rate q : ℕ) * fac q

def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i

def node (q i : ℕ) : ℕ :=
  match q with
  | 3 => MeshExt.node21 i
  | 5 => MeshExt.node20 i
  | 7 => MeshExt.node20 i
  | 11 => Mesh.node 9 i
  | 13 => Mesh.node 9 i
  | 17 => Mesh.node 9 i
  | 19 => Mesh.node 25 i
  | 23 => Mesh.node 25 i
  | 29 => Mesh.node 25 i
  | _ => Mesh.node 49 i

def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q



theorem rate_eq {q : ℕ} (hm : Good q) : rate q = PrimePowerAP.Mesh.rate (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem baseBin_eq {q : ℕ} (hm : Good q) :
    baseBin q = PrimePowerAP.Mesh.baseBin (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem capBin_eq {q : ℕ} (hm : Good q) :
    capBin q = PrimePowerAP.Mesh.capBin (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem startBin_eq {q : ℕ} (hm : Good q) :
    startBin q = PrimePowerAP.Mesh.startBin (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem startBin_refMod {q q0 : ℕ} (hq : Good q) (hq0 : Good q0)
    (h : refMod q = refMod q0) : startBin q = startBin q0 := by
  rw [startBin_eq hq, startBin_eq hq0, h]

theorem baseBin_refMod {q q0 : ℕ} (hq : Good q) (hq0 : Good q0)
    (h : refMod q = refMod q0) : baseBin q = baseBin q0 := by
  rw [baseBin_eq hq, baseBin_eq hq0, h]

theorem width_refMod {q q0 : ℕ} (hq : Good q) (hq0 : Good q0)
    (h : refMod q = refMod q0) : width q = width q0 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | rfl | exact absurd h (by decide))

theorem refGood {q : ℕ} (hm : Good q) : PrimePowerAP.HistBank.Good (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem seed_ok {q : ℕ} (hm : Good q) :
    PrimePowerAP.Edges.Covers (rate q) 1 (PrimePowerAP.Edges.unit (seed q)) :=
  PrimePowerAP.Mesh.seed_ok (refGood hm)

theorem pin_constants {q : ℕ} (hm : Good q) :
    logBin (rate q) 43 = baseBin q ∧ logBin (rate q) 1000000000 = capBin q ∧
    logBin (rate q) 1000000000000 = startBin q := by
  have h := PrimePowerAP.Mesh.pin_constants (refGood hm)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem modulus_dvd_wheel4 {q : ℕ} (hm : Good q) :
    q ∣ PrimePowerAP.LogShort.wheel ^ 4 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q


end SmallModAP
