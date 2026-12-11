import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.MeshExt

/-! # Rate-parameterized mesh core

`PrimePowerAP.Mesh` dispatches `rate/seed/baseBin/capBin/startBin` on
`q ∈ {9,25,27,49}`.  The q = 3, 5, 7 cells need the finer rates 2^20 / 2^21
(cf. `MeshExt`), so the few rate-dependent definitions are repeated here with
the rate `R`, seed `S`, base bin `B` and cap bin `C` as explicit parameters.

Two caches of `Mesh` are replaced by definitions:
* `Mesh.e q j = TileEdges.ideal (rate q) j - 1`  (packed edge table)  → `e`
* `Mesh.lowMicro q = packed 384 256 (atIndex (seed q) ·).1` (packed)  → `lowMicro`
so no new stored data is needed for the new rates.
-/

namespace SmallModAP.MeshRate
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Packing
open PrimePowerAP.Mesh PrimePowerAP.TileEdges PrimePowerAP.WordOps

variable (R : ℕ+) (S : ℕ) (refMod : ℕ) (B C : ℕ)

/-- Left edge of band `t` (256 bins per band). -/
def startBinAt (t : ℕ) : ℕ := B + 256 * t

/-- Exact edge value of bin `j` (the definitional version of the packed `Mesh.e`). -/
noncomputable def e (j : ℕ) : ℕ := ideal R j - 1


/-- Atom counts by (`refMod`-class, bin). -/
noncomputable def hist (a j : ℕ) : ℕ := count refMod 1000000000 (logBin R) 1 a j

/-- Packed table of the lower anchors of the first 256 bins (replaces the stored
cache `Mesh.lowMicro`; `decide +kernel` can evaluate it). -/
noncomputable def lowMicro : ℕ := packed 384 256 (fun i => (atIndex S i).1)

/-- One row of the histogram: all class counts of a bin in one packed word. -/
noncomputable def rowSpec (j : ℕ) : ℕ := packed 8 refMod (fun a => hist R refMod a j)

end SmallModAP.MeshRate
