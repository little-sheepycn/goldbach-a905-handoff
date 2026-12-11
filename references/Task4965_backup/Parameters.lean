import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes

namespace SmallModAP
open PrimePowerAP

abbrev Good (q : ℕ) := q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 16 ∨ q = 17 ∨ q = 19 ∨ q = 20 ∨ q = 23 ∨ q = 24 ∨ q = 28 ∨ q = 29

def threshold : ℕ → ℕ
  | 3 => 10550000000000
  | 4 => 11130000000000
  | 5 => 9550000000000
  | 7 => 9360000000000
  | 8 => 10210000000000
  | 11 => 9310000000000
  | 12 => 9680000000000
  | 13 => 9310000000000
  | 16 => 9860000000000
  | 17 => 9330000000000
  | 19 => 9340000000000
  | 20 => 9370000000000
  | 23 => 9360000000000
  | 24 => 9460000000000
  | 28 => 9370000000000
  | 29 => 9370000000000
  | _ => 0

def refMod : ℕ → ℕ
  | 3 => 9
  | 4 => 9
  | 5 => 9
  | 7 => 25
  | 8 => 25
  | 11 => 25
  | 12 => 9
  | 13 => 49
  | 16 => 25
  | 17 => 49
  | 19 => 25
  | 20 => 25
  | 23 => 25
  | 24 => 25
  | 28 => 25
  | 29 => 25
  | _ => 9

theorem refGood {q : ℕ} (hm : Good q) : PrimePowerAP.HistBank.Good (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def rate (q : ℕ) : ℕ+ := PrimePowerAP.Mesh.rate (refMod q)
def baseBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.baseBin (refMod q)
def capBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.capBin (refMod q)
def startBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.startBin (refMod q)
def seed (q : ℕ) : ℕ := PrimePowerAP.Mesh.seed (refMod q)
def width (q : ℕ) : ℕ := PrimePowerAP.PackedPower.width (refMod q)
def depth (q : ℕ) : ℕ := PrimePowerAP.TileEdges.depth (refMod q)
def gridDepth (q : ℕ) : ℕ := PrimePowerAP.NodeMoments.gridDepth (refMod q)

def topBin : ℕ → ℕ
  | 3 => 15721901
  | 4 => 15749960
  | 5 => 15669690
  | 7 => 7829577
  | 8 => 7852363
  | 11 => 7828173
  | 12 => 15676779
  | 13 => 3914086
  | 16 => 7843219
  | 17 => 3914367
  | 19 => 7829016
  | 20 => 7829857
  | 23 => 7829577
  | 24 => 7832362
  | 28 => 7829857
  | 29 => 7829857
  | _ => 1

def cellCount : ℕ → ℕ
  | 3 => 308824
  | 4 => 315839
  | 5 => 295771
  | 7 => 146569
  | 8 => 152266
  | 11 => 146218
  | 12 => 297544
  | 13 => 73109
  | 16 => 149980
  | 17 => 73180
  | 19 => 146429
  | 20 => 146639
  | 23 => 146569
  | 24 => 147265
  | 28 => 146639
  | 29 => 146639
  | _ => 1

def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i
def node (q i : ℕ) : ℕ := PrimePowerAP.Edges.up (PrimePowerAP.Edges.atIndex (seed q) (nodeBin q i)).1
def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q
def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q

theorem seed_ok {q : ℕ} (hm : Good q) :
    PrimePowerAP.Edges.Covers (rate q) 1 (PrimePowerAP.Edges.unit (seed q)) :=
  PrimePowerAP.Mesh.seed_ok (refGood hm)

private def pinsQuick (s n j : ℕ) : Bool :=
  let l := PrimePowerAP.TileEdges.quick s j
  let u := PrimePowerAP.TileEdges.quick s (j + 1)
  PrimePowerAP.Edges.exactEdge l && PrimePowerAP.Edges.exactEdge u &&
    decide (PrimePowerAP.Edges.up l.1 ≤ n) && decide (n < PrimePowerAP.Edges.up u.1)

private theorem pinsQuick_eq (s n j : ℕ) : pinsQuick s n j = PrimePowerAP.Mesh.pins s n j := by
  simp only [pinsQuick, PrimePowerAP.Mesh.pins, PrimePowerAP.TileEdges.quick_eq]

theorem pin_constants {q : ℕ} (hm : Good q) :
    PrimePowerAP.BinTransfer.logBin (rate q) 43 = baseBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000 = capBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000000 = startBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) (threshold q) = topBin q := by
  have hr := PrimePowerAP.Mesh.pin_constants (refGood hm)
  have ht : PrimePowerAP.Mesh.pins (seed q) (threshold q) (topBin q) = true := by
    rw [← pinsQuick_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpos : 0 < threshold q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hr.1, hr.2.1, hr.2.2.1, PrimePowerAP.Mesh.pins_sound (seed_ok hm) hpos ht⟩

theorem endpoints {q : ℕ} (hm : Good q) :
    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧
    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by
  simp only [node, ← PrimePowerAP.TileEdges.quick_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem modulus_dvd_wheel4 {q : ℕ} (hm : Good q) : q ∣ PrimePowerAP.LogShort.wheel ^ 4 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def errNum : ℕ → ℕ
  | 3 => 8032876807946760
  | 4 => 6815875753837920
  | 5 => 15334883132599800
  | 7 => 17160384713763060
  | 8 => 18985886294926320
  | 11 => 39674904214776600
  | 12 => 8032876807946760
  | 13 => 54034176951604080
  | 16 => 28721894727797040
  | 17 => 70099930567497600
  | 19 => 166851514369150380
  | 20 => 26287892619579360
  | 23 => 79227438473313900
  | 24 => 48193911593538480
  | 28 => 33589898944232400
  | 29 => 185715030707837400
  | _ => 0

noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / PrimePowerAP.Rank.denominator q

noncomputable def uniform : ℕ → ℝ
  | 3 => 4837632 / 17017
  | 4 => 5923328 / 17017
  | 5 => 4787008 / 17017
  | 7 => 6396928 / 17017
  | 8 => 5923328 / 17017
  | 11 => 26931648 / 85085
  | 12 => 4837632 / 17017
  | 13 => 5105664 / 17017
  | 16 => 5923328 / 17017
  | 17 => 97006464 / 323323
  | 19 => 88399712 / 323323
  | 20 => 4787008 / 17017
  | 23 => 84999136 / 391391
  | 24 => 4837632 / 17017
  | 28 => 5619008 / 17017
  | 29 => 125639968 / 493493
  | _ => 0

def allowance : ℕ → ℕ
  | 3 => 393
  | 4 => 476
  | 5 => 388
  | 7 => 511
  | 8 => 480
  | 11 => 436
  | 12 => 386
  | 13 => 415
  | 16 => 476
  | 17 => 415
  | 19 => 396
  | 20 => 386
  | 23 => 302
  | 24 => 399
  | 28 => 450
  | 29 => 362
  | _ => 0

def fac (q : ℕ) := PrimePowerAP.Center.F * PrimePowerAP.Rank.denominator q
def den (q : ℕ) := 840 * (rate q : ℕ) * fac q

end SmallModAP
