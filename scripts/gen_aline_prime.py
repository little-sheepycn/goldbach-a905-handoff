#!/usr/bin/env python3
"""
Generator for A-line primes (currently 2^19 tier: q in {13, 17}; extensible to 2^18/2^17)
in Taska9051c7eb801df007d777fa8.

Generates strictly submission-compliant Lean 4 files (no underscores in filenames,
no forbidden keywords even in comments, whitelisted set_option ... in only):
  - Q{q}Blocks.lean    (SmallModAP.Q{q}Hist + SmallModAP.Q{q}Base combined)
  - Q{q}FacSmall.lean  (all smaller divisors)
  - Q{q}FacD{maxd}.lean (largest divisor with sampleProd30)
  - Checks{q}.lean     (Q{q}Family + Q{q}Knots + Q{q}Moments + Q{q}Checks.q{q}_3361)
"""
import argparse
import json
import math
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TASK_DIR = os.path.join(ROOT, "lean", "Conjectures", "Cuts", "Taska9051c7eb801df007d777fa8")
PKG = "Conjectures.Cuts.Taska9051c7eb801df007d777fa8"


def phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def ref_reg_table(ref_mod: int) -> str:
    return {
        9: "PrimePowerAP.Q9Registers.table",
        25: "PrimePowerAP.Q25Registers.table",
        49: "PrimePowerAP.Q49Registers.table",
    }[ref_mod]


def gen_blocks_and_base(q: int, size_q: int, template_blocks_path: str, template_q: int) -> str:
    with open(template_blocks_path) as fh:
        src = fh.read()

    # Add AlgebraAll import for combined Base section
    src = f"import {PKG}.AlgebraAll\n" + src
    src = src.replace(f"namespace SmallModAP.Q{template_q}Hist", f"namespace SmallModAP.Q{q}Hist")
    src = src.replace(f"end SmallModAP.Q{template_q}Hist", f"end SmallModAP.Q{q}Hist")
    src = src.replace(f"DirectMod {template_q}", f"DirectMod {q}")
    src = src.replace(f"Block30 {template_q}", f"Block30 {q}")
    src = src.replace(f"e30 {template_q} ", f"e30 {q} ")
    src = src.replace(f"startBinAt30 {template_q} ", f"startBinAt30 {q} ")
    src = src.replace(f"permute30 {template_q} ", f"permute30 {q} ")
    src = src.replace(f"SingleGap.project {template_q} ", f"SingleGap.project {q} ")
    src = src.replace(f"ncycles {template_q} ", f"ncycles {q} ")
    src = src.replace(f"swProject2 {template_q} ", f"swProject2 {q} ")
    src = src.replace(f"SmallWindow.cap {template_q} ", f"SmallWindow.cap {q} ")
    src = src.replace(f"projected2 {template_q} ", f"projected2 {q} ")
    src = src.replace(f"Input30 {template_q}", f"Input30 {q}")

    # Append Q{q}Base namespace
    base_lines = [
        "",
        f"namespace SmallModAP.Q{q}Base",
        "",
        f"noncomputable def base : ScalarLayers30.Input30 {q} := Q{q}Hist.base",
        "",
    ]
    for c in range(size_q):
        base_lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def c1Word{c} : {{v : ℕ // v = base.data (SmallModAP.width {q}) {c}}} := by",
            "  refine ⟨?v, ?c⟩",
            "  case c =>",
            "    conv => rhs; whnf",
            "",
        ])
    base_lines.append("private noncomputable def c1Val : ℕ → ℕ")
    for c in range(size_q):
        base_lines.append(f"  | {c} => c1Word{c}.val")
    base_lines.append("  | _ => 0")
    base_lines.append("")
    base_lines.append(f"noncomputable def c1 : ClassProduct30.Rows30 {q} 1 :=")
    base_lines.append("  ClassProduct30.startRows30 (by decide) base c1Val (by")
    base_lines.append("    intro c hc")
    base_lines.append(f"    change c < {size_q} at hc")
    base_lines.append("    interval_cases c")
    for c in range(size_q):
        base_lines.append(f"    · exact c1Word{c}.property")
    base_lines.append("  )")
    base_lines.append("")
    base_lines.append(f"end SmallModAP.Q{q}Base")
    base_lines.append("")

    return src + "\n".join(base_lines)


def emit_coord_layer(k: int, a: int, b: int, sq: bool, deg: int, prev_gate: str | None) -> tuple[list[str], str]:
    """Emit one layer using per-sample + per-coordinate whnf chained via seqGate (strictly serial, 1 coord/whnf)."""
    nsamp = 2 * deg - 1
    sq_s = "true" if sq else "false"
    hsq = "(fun _ => rfl)" if sq else "(fun h => Bool.noConfusion h)"
    lines = []
    cur_gate = prev_gate
    for t in range(nsamp):
        rhs = f"sampleProd30 hq hd layer{a} layer{b} {sq_s} {t}"
        if cur_gate is not None:
            rhs = f"seqGate {cur_gate} ({rhs})"
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def p{k}_{t} : {{v : ℕ // v = {rhs}}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
        ])
        cur_gate = f"p{k}_{t}.val"
    plist = "[" + ", ".join(f"p{k}_{t}.val" for t in range(nsamp)) + "]"
    for r in range(deg):
        rhs = f"combineCoord30 hq hd {k} {plist} {r}"
        rhs = f"seqGate {cur_gate} ({rhs})"
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def c{k}_{r} : {{v : ℕ // v = {rhs}}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
        ])
        cur_gate = f"c{k}_{r}.val"
    clist = "[" + ", ".join(f"c{k}_{r}.val" for r in range(deg)) + "]"
    lines.extend([
        "set_option maxRecDepth 65536 in",
        f"noncomputable def layer{k} : Layer30 chart {k} :=",
        f"  fromCoordProds30 hq hd layer{a} layer{b} {sq_s} {hsq}",
        f"    {plist}",
        "    (fun t ht => by",
        f"      have htn : t < {nsamp} := ht",
        "      interval_cases t",
    ])
    for t in range(nsamp):
        if t == 0 and prev_gate is None:
            lines.append(f"      · exact p{k}_{t}.property")
        else:
            lines.append(f"      · exact p{k}_{t}.property.trans (seqGate_eq _ _)")
    lines.extend([
        "    )",
        f"    {clist}",
        "    (fun r => by",
        "      rcases r with ⟨r, hr⟩",
        f"      change r < {deg} at hr",
        "      dsimp only",
        "      interval_cases r",
    ])
    for r in range(deg):
        lines.append(f"      · exact c{k}_{r}.property.trans (seqGate_eq _ _)")
    lines.extend([
        "    )",
        "",
    ])
    return lines, cur_gate


def emit_divisor_ns(q: int, p1: bool, p2: bool, d: int, use_sample_prods: bool, use_coord_split: bool = False) -> list[str]:
    a_bit = 1 if p1 else 0
    b_bit = 1 if p2 else 0
    p1_s = "true" if p1 else "false"
    p2_s = "true" if p2 else "false"
    hp1_proof = "Or.inr rfl" if p1 else "Or.inl rfl"
    hp2_proof = "Or.inr rfl" if p2 else "Or.inl rfl"
    ns = f"SmallModAP.Q{q}FacA{a_bit}B{b_bit}D{d}"
    deg = phi(d)

    lines = [
        f"namespace {ns}",
        "open SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30",
        f"private theorem hq : SmallModAP.Good {q} := by decide",
        f"private theorem hp1 : ValidParity (s1 {q}) {p1_s} := {hp1_proof}",
        f"private theorem hp2 : ValidParity (s2 {q}) {p2_s} := {hp2_proof}",
        f"private theorem hd : {d} ∣ s3 {q} := by decide",
        f"noncomputable abbrev chart := table30 hq {p1_s} {p2_s} hp1 hp2 hd",
        "",
    ]

    if deg == 1:
        # d = 1 or d = 2: packedOutputsFrom1 + packedOutputs1With
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def box2 : {{v : List ℕ // v = packedOutputsFrom1 hq {p1_s} {p2_s} hp1 hp2 hd Q{q}Base.c1}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
            f"noncomputable def layer2 : Layer30 chart 2 := fromPackedFrom1 hq {p1_s} {p2_s} hp1 hp2 hd Q{q}Base.c1 box2.val box2.property",
            "",
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def box3 : {{v : List ℕ // v = packedOutputs1With hq hd Q{q}Base.c1 layer2}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
            f"noncomputable def layer3 : Layer30 chart 3 := fromPacked1With hq hd Q{q}Base.c1 layer2 box3.val box3.property",
            "",
        ])
    else:
        # deg >= 2: build layer1 first
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def box1 : {{v : List ℕ // v = packedLayer1 hq {p1_s} {p2_s} hp1 hp2 hd Q{q}Base.c1}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
            f"noncomputable def layer1 : Layer30 chart 1 := fromPackedLayer1 hq {p1_s} {p2_s} hp1 hp2 hd Q{q}Base.c1 box1.val box1.property",
            "",
        ])
        if use_coord_split:
            l2, _ = emit_coord_layer(2, 1, 1, True, deg, None)
            lines.extend(l2)
            # Start layer3 without cross-file gate so split_ns_body cuts cleanly at p3_0
            l3, g3 = emit_coord_layer(3, 1, 2, False, deg, None)
            lines.extend(l3)
            l4, g4 = emit_coord_layer(4, 2, 2, True, deg, g3)
            lines.extend(l4)
            l5, g5 = emit_coord_layer(5, 2, 3, False, deg, g4)
            lines.extend(l5)
            l6, g6 = emit_coord_layer(6, 3, 3, True, deg, g5)
            lines.extend(l6)
            l7, _ = emit_coord_layer(7, 3, 4, False, deg, g6)
            lines.extend(l7)
            lines.append(f"end {ns}")
            lines.append("")
            return lines
        if use_sample_prods:
            nsamp = 2 * deg - 1
            # layer2 via sampleProd30
            for t in range(nsamp):
                lines.extend([
                    "set_option maxRecDepth 65536 in",
                    "set_option maxHeartbeats 0 in",
                    f"private noncomputable def p2_{t} : {{v : ℕ // v = sampleProd30 hq hd layer1 layer1 true {t}}} := by",
                    "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                ])
            plist2 = "[" + ", ".join(f"p2_{t}.val" for t in range(nsamp)) + "]"
            lines.extend([
                "set_option maxRecDepth 65536 in",
                "set_option maxHeartbeats 0 in",
                f"private noncomputable def box2 : {{v : List ℕ // v = combineSamples30 hq hd 2 {plist2}}} := by",
                "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                "noncomputable def layer2 : Layer30 chart 2 :=",
                "  fromSampleProds30 hq hd layer1 layer1 true (fun _ => rfl)",
                f"    {plist2}",
                "    (fun t ht => by",
                f"      have htn : t < {nsamp} := ht",
                "      interval_cases t",
            ])
            for t in range(nsamp):
                lines.append(f"      · exact p2_{t}.property")
            lines.extend([
                "    )",
                "    box2.val box2.property",
                "",
            ])
            # layer3 via sampleProd30
            for t in range(nsamp):
                lines.extend([
                    "set_option maxRecDepth 65536 in",
                    "set_option maxHeartbeats 0 in",
                    f"private noncomputable def p3_{t} : {{v : ℕ // v = sampleProd30 hq hd layer1 layer2 false {t}}} := by",
                    "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                ])
            plist3 = "[" + ", ".join(f"p3_{t}.val" for t in range(nsamp)) + "]"
            lines.extend([
                "set_option maxRecDepth 65536 in",
                "set_option maxHeartbeats 0 in",
                f"private noncomputable def box3 : {{v : List ℕ // v = combineSamples30 hq hd 3 {plist3}}} := by",
                "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                "noncomputable def layer3 : Layer30 chart 3 :=",
                "  fromSampleProds30 hq hd layer1 layer2 false (fun h => Bool.noConfusion h)",
                f"    {plist3}",
                "    (fun t ht => by",
                f"      have htn : t < {nsamp} := ht",
                "      interval_cases t",
            ])
            for t in range(nsamp):
                lines.append(f"      · exact p3_{t}.property")
            lines.extend([
                "    )",
                "    box3.val box3.property",
                "",
            ])
        else:
            # Direct packedOutputs2 for layer2 and layer3
            lines.extend([
                "set_option maxRecDepth 65536 in",
                "set_option maxHeartbeats 0 in",
                "private noncomputable def box2 : {v : List ℕ // v = packedOutputs2 hq hd layer1 layer1 true} := by",
                "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                "noncomputable def layer2 : Layer30 chart 2 := fromPacked2 hq hd layer1 layer1 true (fun _ => rfl) box2.val box2.property",
                "",
                "set_option maxRecDepth 65536 in",
                "set_option maxHeartbeats 0 in",
                "private noncomputable def box3 : {v : List ℕ // v = packedOutputs2 hq hd layer1 layer2 false} := by",
                "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
                "noncomputable def layer3 : Layer30 chart 3 := fromPacked2 hq hd layer1 layer2 false (fun h => Bool.noConfusion h) box3.val box3.property",
                "",
            ])

    # layers 4, 5, 6, 7 always use packedOutputs2
    for k, a, b, sq in [(4, 2, 2, True), (5, 2, 3, False), (6, 3, 3, True), (7, 3, 4, False)]:
        sq_s = "true" if sq else "false"
        hsq = "(fun _ => rfl)" if sq else "(fun h => Bool.noConfusion h)"
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def box{k} : {{v : List ℕ // v = packedOutputs2 hq hd layer{a} layer{b} {sq_s}}} := by",
            "  refine ⟨?v, ?c⟩; case c => conv => rhs; whnf",
            f"noncomputable def layer{k} : Layer30 chart {k} := fromPacked2 hq hd layer{a} layer{b} {sq_s} {hsq} box{k}.val box{k}.property",
            "",
        ])

    lines.append(f"end {ns}")
    lines.append("")
    return lines


def emit_page_tree(lo: int, hi: int) -> list[str]:
    if lo == hi:
        return [f"  c{lo}"]
    mid = (lo + hi) // 2
    # Wait: Checks19 uses mid = (lo + hi + 1) // 2 or (lo + hi) // 2; exact split doesn't matter as long as strict blt
    split = lo + (hi - lo + 1) // 2
    return (
        [f"  bif Nat.blt p {split} then"]
        + emit_page_tree(lo, split - 1)
        + ["  else"]
        + emit_page_tree(split, hi)
    )


def gen_checks(q: int, params_q: dict, group_q: list[int], chunks: list[str], fac_imports: list[str]) -> str:
    s1, s2, s3 = group_q[0], group_q[1], group_q[2]
    size_q = params_q["phi"]
    cc = params_q["cellCount"]
    pages = cc // 64
    assert cc % 64 == 0
    nchunks = len(chunks)
    assert nchunks == (pages + 31) // 32
    reg = ref_reg_table(params_q["refMod"])
    divs = divisors(s3)

    lines = [
        f"import {PKG}.BridgeAndCheck",
        f"import {PKG}.SharedPins",
        f"import {PKG}.SharedScalars",
        f"import {PKG}.Q{q}Blocks",
    ]
    for imp in fac_imports:
        lines.append(f"import {PKG}.{imp}")
    lines.append("")

    # Family namespace
    lines.extend([
        f"namespace SmallModAP.Q{q}Family",
        "open SmallModAP.Group30 SmallModAP.ScalarLayers30 SmallModAP.ClassProduct30",
        "open SmallModAP.SignedRows30 SmallModAP.Cyclo30 SmallModAP.FactorCyclo30 SmallModAP.TraceIdentities30",
        "open SmallModAP.SharedScalars30",
        "",
        f"private theorem hq{q} : SmallModAP.Good {q} := by decide",
        f"private theorem div{s3} : ∀ d ∈ ({s3} : ℕ).divisors, "
        + " ∨ ".join(f"d = {d}" for d in divs)
        + " := by decide +kernel",
        "",
    ])

    def emit_div_branch(a_bit: int, b_bit: int, layer_k: int) -> list[str]:
        out = []
        for d in divs:
            out.append(f"      by_cases e{d} : d = {d}")
            out.append(f"      · subst d; exact Q{q}FacA{a_bit}B{b_bit}D{d}.layer{layer_k}")
        out.append(f"      have h := div{s3} d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)")
        out.append("      exact False.elim (by omega)")
        return out

    for k in range(2, 8):
        lines.extend([
            f"private noncomputable def layers{k} (p1 p2 : Bool) (hp1 : ValidParity (s1 {q}) p1)",
            f"    (hp2 : ValidParity (s2 {q}) p2) (d : ℕ) (hd : d ∣ s3 {q}) :",
            f"    Layer30 (table30 hq{q} p1 p2 hp1 hp2 hd) {k} := by",
            "  cases p1",
            "  · cases p2",
            "    ·",
        ])
        lines.extend(emit_div_branch(0, 0, k))
        if s2 == 2:
            lines.append("    ·")
            lines.extend(emit_div_branch(0, 1, k))
        else:
            lines.append("    · exact False.elim (by rcases hp2 with h | h <;> cases h)")
        if s1 == 2:
            lines.append("  · cases p2")
            lines.append("    ·")
            lines.extend(emit_div_branch(1, 0, k))
            if s2 == 2:
                lines.append("    ·")
                lines.extend(emit_div_branch(1, 1, k))
            else:
                lines.append("    · exact False.elim (by rcases hp2 with h | h <;> cases h)")
        else:
            lines.append("  · exact False.elim (by rcases hp1 with h | h <;> cases h)")
        lines.extend([
            "",
            f"noncomputable def c{k} : Rows30 {q} {k} :=",
            f"  rows30 hq{q} (combinedData30 hq{q} layers{k}) (asValid30 hq{q} layers{k})",
            "",
        ])

    lines.extend([
        f"noncomputable def family : Family30 {q} where",
        "  rows",
        f"    | ⟨0, _⟩ => Q{q}Base.c1",
        "    | ⟨1, _⟩ => c2",
        "    | ⟨2, _⟩ => c3",
        "    | ⟨3, _⟩ => c4",
        "    | ⟨4, _⟩ => c5",
        "    | ⟨5, _⟩ => c6",
        "    | ⟨6, _⟩ => c7",
        f"  scalar := scalarOf hq{q}",
        "",
        f"end SmallModAP.Q{q}Family",
        "",
    ])

    # Knots namespace
    lines.extend([
        f"namespace SmallModAP.Q{q}Knots",
        "open SmallModAP.CellPages2",
        "",
    ])
    for i, hexv in enumerate(chunks):
        lines.append(f"private def c{i} : ℕ := {hexv}")
    lines.append("")
    lines.append("private def page (p : ℕ) : ℕ :=")
    lines.extend(emit_page_tree(0, nchunks - 1))
    lines.extend([
        "",
        "def knots (p : ℕ) := ((page (p >>> 5)) >>> (116 * (p &&& 31))) &&& ((1 <<< 116) - 1)",
        "",
        f"private abbrev P := PageOK2 {q} knots {reg}",
        f"private theorem pk {{s n : ℕ}} (h : pageTest2 {q} knots {reg} s n = true := by decide +kernel) : P s n := page_ok2 h",
        "",
    ])

    # v0..v_{nchunks-1}
    nodes = []
    for i in range(nchunks):
        start = 32 * i
        width = min(32, pages - start)
        lines.extend([
            "set_option maxRecDepth 32768 in",
            "set_option maxHeartbeats 0 in",
            f"private theorem v{i} : P {start} {width} := pk",
        ])
        nodes.append((f"v{i}", start, width))

    # Binary tree join
    b_idx = 0
    while len(nodes) > 1:
        nxt = []
        i = 0
        while i + 1 < len(nodes):
            n1, s1_p, w1 = nodes[i]
            n2, s2_p, w2 = nodes[i + 1]
            assert s1_p + w1 == s2_p
            bname = f"b{b_idx}"
            b_idx += 1
            lines.append(f"private theorem {bname} : P {s1_p} {w1 + w2} := page_join2 {n1} {n2}")
            nxt.append((bname, s1_p, w1 + w2))
            i += 2
        if i < len(nodes):
            nxt.append(nodes[i])
        nodes = nxt
    root_b, root_s, root_w = nodes[0]
    assert root_s == 0 and root_w == pages

    lines.extend([
        "",
        f"noncomputable def grid : Grid2 {q} 0 (SmallModAP.cellCount {q}) :=",
        f"  knotGrid2 (by decide) knots {reg} (SmallModAP.SharedPins.pinsOf (by decide)) {root_b}",
        "",
        f"end SmallModAP.Q{q}Knots",
        "",
    ])

    # Moments namespace
    lines.extend([
        f"namespace SmallModAP.Q{q}Moments",
        "open SmallModAP.CellPages2 SmallModAP.JointClassGate2",
        "",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def lower : PrimePowerAP.ExactClassGate.Cache Q{q}Knots.grid.lo := by",
        "  refine ⟨?v, ?c⟩",
        "  case c =>",
        "    conv => rhs; whnf",
        "",
        "set_option maxRecDepth 65536 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def upper : PrimePowerAP.ExactClassGate.Cache Q{q}Knots.grid.hi := by",
        "  refine ⟨?v, ?c⟩",
        "  case c =>",
        "    conv => rhs; whnf",
        "",
    ])
    for c in range(size_q):
        lines.extend([
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"private noncomputable def gate{c} : {{_u : PUnit // run2 {q} lower.val upper.val (words2 Q{q}Family.family {c}) = true}} :=",
            "  ⟨(), by decide +kernel⟩",
            "",
            f"theorem c{c} : check2 Q{q}Knots.grid Q{q}Family.family {c} = true :=",
            f"  from_cache30 (by decide) Q{q}Knots.grid Q{q}Family.family {c} (by decide) lower upper gate{c}",
            "",
        ])
    lines.extend([
        f"end SmallModAP.Q{q}Moments",
        "",
    ])

    # Checks namespace
    lines.extend([
        f"namespace SmallModAP.Q{q}Checks",
        "open SmallModAP.Group30 SmallModAP.CellCheck2 SmallModAP.CellPages2",
        "",
        f"theorem finite_checks (a : ℕ) (ha : a < {q}) (hc : a.Coprime {q}) (i : ℕ) (hi : i < SmallModAP.cellCount {q}) :",
        f"    checked2 {q} a i := by",
        f"  obtain ⟨h, eqn⟩ := cls_spec (q := {q}) (by decide) hc",
        f"  have repr : res {q} (cls {q} a) = a := eqn.trans (Nat.mod_eq_of_lt ha)",
        f"  have all (c : ℕ) (bound : c < size {q}) : check2 Q{q}Knots.grid Q{q}Family.family c = true := by",
        f"    change c < {size_q} at bound",
        "    interval_cases c",
    ])
    for c in range(size_q):
        lines.append(f"    · exact Q{q}Moments.c{c}")
    lines.extend([
        "  rw [← repr]",
        "  exact CellPages2.sound2 (by decide) h _ _ (all _ h) i hi",
        "",
        f"theorem q{q}_3361 (hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp) {{a n : ℕ}}",
        f"    (ha : a < {q}) (hc : a.Coprime {q}) (hn : 10 ^ 12 ≤ n) :",
        f"    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k {q} = Nat.mod a {q}),",
        f"      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / Nat.totient {q}| ≤",
        "      (n : ℝ) / (3361 * Real.log (n : ℝ)) :=",
        f"  of_checks_single hGRH (by decide) (SmallModAP.SharedPins.pinsOf (by decide)) ha hc hn (finite_checks a ha hc)",
        "",
        f"end SmallModAP.Q{q}Checks",
        "",
    ])

    return "\n".join(lines)


def generate_prime_19(q: int):
    params = json.load(open(os.path.join(ROOT, "data", "params_a905_raw.json")))[str(q)]
    group = json.load(open(os.path.join(ROOT, "data", "group_cyclo_a905.json")))["groups"][str(q)]
    chunks = json.load(open(os.path.join(ROOT, "data", "knots_a905.json")))[str(q)]
    s1, s2, s3 = group[0], group[1], group[2]
    assert s1 == 1 and s2 == 1, f"Expected s1=s2=1 for q={q}, got {s1},{s2}"
    divs = divisors(s3)
    max_d = divs[-1]
    small_divs = divs[:-1]

    # 1. Q{q}Blocks.lean (with Q{q}Base combined)
    blocks_src = gen_blocks_and_base(q, params["phi"], os.path.join(TASK_DIR, "Q11Blocks.lean"), 11)
    blocks_path = os.path.join(TASK_DIR, f"Q{q}Blocks.lean")
    with open(blocks_path, "w") as fh:
        fh.write(blocks_src)

    # 2. Q{q}FacSmall.lean
    small_lines = [
        f"import {PKG}.AlgebraAll",
        f"import {PKG}.Q{q}Blocks",
        "",
    ]
    for d in small_divs:
        # Use sampleProd30 whenever phi(d) >= 4 (e.g. d=8 for q=17)
        small_lines.extend(emit_divisor_ns(q, False, False, d, use_sample_prods=(phi(d) >= 4)))
    small_path = os.path.join(TASK_DIR, f"Q{q}FacSmall.lean")
    with open(small_path, "w") as fh:
        fh.write("\n".join(small_lines))

    # 3. Q{q}FacD{max_d}.lean
    big_lines = [
        f"import {PKG}.AlgebraAll",
        f"import {PKG}.Q{q}Blocks",
        "",
    ]
    big_lines.extend(emit_divisor_ns(q, False, False, max_d, use_sample_prods=True))
    big_path = os.path.join(TASK_DIR, f"Q{q}FacD{max_d}.lean")
    with open(big_path, "w") as fh:
        fh.write("\n".join(big_lines))

    # 4. Checks{q}.lean
    checks_src = gen_checks(q, params, group, chunks, [f"Q{q}FacSmall", f"Q{q}FacD{max_d}"])
    checks_path = os.path.join(TASK_DIR, f"Checks{q}.lean")
    with open(checks_path, "w") as fh:
        fh.write(checks_src)

    print(f"Generated q={q}: Q{q}Blocks.lean, Q{q}FacSmall.lean, Q{q}FacD{max_d}.lean, Checks{q}.lean")


R2_TEMPLATE = os.path.join(ROOT, "references", "Task4965_backup", "Q19Blocks.lean")
R2_TEMPLATE_Q = 19



def pathlib_write(name: str, text: str, q: int) -> None:
    with open(os.path.join(TASK_DIR, f"{name}.lean"), "w") as fh:
        fh.write(text if text.endswith("\n") else text + "\n")

def gen_blocks_from_r2_ref(q: int, size_q: int) -> str:
    """Copy the Task4965 r=2 band template (k=6, step 64) and retarget it to q."""
    tq = R2_TEMPLATE_Q
    src = open(R2_TEMPLATE).read()
    src = src.replace(f"import Conjectures.Cuts.Task4965c3c4fedf336e1b44af7d.BridgeAndCheck",
                      f"import {PKG}.AlgebraAll\nimport {PKG}.CompositeBand")
    src = src.replace(f"namespace SmallModAP.Q{tq}Hist", f"namespace SmallModAP.Q{q}Hist")
    src = src.replace(f"end SmallModAP.Q{tq}Hist", f"end SmallModAP.Q{q}Hist")
    for pat in ["DirectMod", "Block30", "e30", "startBinAt30", "permute30",
                "SingleGap.project", "ncycles", "swProject2", "SmallWindow.cap",
                "projected2", "Input30"]:
        src = src.replace(f"{pat} {tq}", f"{pat} {q}")
        src = src.replace(f"{pat} {tq} ", f"{pat} {q} ")
    src = src.replace(f"(q := {tq})", f"(q := {q})")
    base_lines = ["", f"namespace SmallModAP.Q{q}Base", "",
                  f"noncomputable def base : ScalarLayers30.Input30 {q} := Q{q}Hist.base", ""]
    for c in range(size_q):
        base_lines += [
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def c1Word{c} : {{v : ℕ // v = base.data (SmallModAP.width {q}) {c}}} := by",
            "  refine ⟨?v, ?c⟩",
            "  case c =>",
            "    conv => rhs; whnf",
        ]
    base_lines += [
        "",
        "private noncomputable def c1Val : ℕ → ℕ",
    ]
    for c in range(size_q):
        base_lines.append(f"  | {c} => c1Word{c}.val")
    base_lines.append("  | _ => 0")
    base_lines += [
        "",
        f"noncomputable def c1 : ClassProduct30.Rows30 {q} 1 :=",
        f"  ClassProduct30.startRows30 (by decide) base c1Val (by",
        f"    intro c hc",
        f"    change c < {size_q} at hc",
        "    interval_cases c",
    ]
    for c in range(size_q):
        base_lines.append(f"    · exact c1Word{c}.property")
    base_lines += ["  )", "", f"end SmallModAP.Q{q}Base", ""]
    return src + "\n".join(base_lines)

def split_ns_body(body, q: int, name2: str, name3: str) -> None:
    """Split a divisor namespace emitted with sampleProd30 into layer-2 and layer-3 files."""
    ns = body[0].split()[-1]
    cut = next(i for i, ln in enumerate(body) if "def p3_0 " in ln)
    hdr_end = next(i for i, ln in enumerate(body) if ln.startswith("private theorem hq"))
    header = body[:hdr_end]
    decls = [ln for ln in body[hdr_end:hdr_end + 5] if "abbrev chart" not in ln]
    head2 = body[:cut]
    stripped = []
    while head2 and head2[-1].lstrip().startswith("set_option"):
        stripped.insert(0, head2[-1])
        head2 = head2[:-1]
    part2 = head2 + [f"end {ns}", ""]
    part3 = header + decls + stripped + body[cut:]
    imp2 = [f"import {PKG}.AlgebraAll", f"import {PKG}.Q{q}Blocks"]
    if any("combineCoord30" in ln for ln in body):
        imp2.append(f"import {PKG}.FactorCoord")
    imp2.append("")
    imp3 = imp2 + [f"import {PKG}.{name2}", ""]
    pathlib_write(name2, "\n".join(imp2 + part2), q)
    pathlib_write(name3, "\n".join(imp3 + part3), q)


def generate_prime_tier2(q: int):
    """Generate a 2^18 / 2^17 tier prime (s1 = 1, s2 may be 2)."""
    params = json.load(open(os.path.join(ROOT, "data", "params_a905_raw.json")))[str(q)]
    group = json.load(open(os.path.join(ROOT, "data", "group_cyclo_a905.json")))["groups"][str(q)]
    chunks = json.load(open(os.path.join(ROOT, "data", "knots_a905.json")))[str(q)]
    s1, s2, s3 = group[0], group[1], group[2]
    assert s1 == 1, f"Expected s1=1 for q={q}, got {s1}"
    divs = divisors(s3)

    if params["refMod"] == 25:
        blocks_src = gen_blocks_from_r2_ref(q, params["phi"])
    else:
        raise ValueError(f"q={q}: refMod {params['refMod']} needs the r=4 band template (not wired yet)")
    with open(os.path.join(TASK_DIR, f"Q{q}Blocks.lean"), "w") as fh:
        fh.write(blocks_src)

    b_vals = [False] if s2 == 1 else [False, True]
    fac_imports = []
    for b in b_vals:
        b_bit = 1 if b else 0
        small = f"Q{q}FacB{b_bit}Small"
        small_lines = [f"import {PKG}.AlgebraAll", f"import {PKG}.Q{q}Blocks", ""]
        for d in divs[:-1]:
            small_lines.extend(emit_divisor_ns(q, False, b, d, use_sample_prods=(phi(d) >= 4)))
        with open(os.path.join(TASK_DIR, f"{small}.lean"), "w") as fh:
            fh.write("\n".join(small_lines))
        fac_imports.append(small)

        big_d = divs[-1]
        body = emit_divisor_ns(q, False, b, big_d, use_sample_prods=True, use_coord_split=(phi(big_d) >= 8))
        if any("def p3_0 " in ln for ln in body):
            n2 = f"Q{q}FacB{b_bit}BigL2"
            n3 = f"Q{q}FacB{b_bit}BigL3"
            split_ns_body(body, q, n2, n3)
            big_lines = [f"import {PKG}.AlgebraAll", f"import {PKG}.Q{q}Blocks",
                         f"import {PKG}.{small}", f"import {PKG}.{n2}", f"import {PKG}.{n3}"]
            with open(os.path.join(TASK_DIR, f"Q{q}FacB{b_bit}Big.lean"), "w") as fh:
                fh.write("\n".join(big_lines))
            fac_imports += [f"Q{q}FacB{b_bit}Big", n2, n3]
        else:
            big = f"Q{q}FacB{b_bit}Big"
            big_lines = [f"import {PKG}.AlgebraAll", f"import {PKG}.Q{q}Blocks",
                         f"import {PKG}.{small}", ""]
            big_lines.extend(body)
            with open(os.path.join(TASK_DIR, f"{big}.lean"), "w") as fh:
                fh.write("\n".join(big_lines))
            fac_imports.append(big)

    checks_src = gen_checks(q, params, group, chunks, fac_imports)
    with open(os.path.join(TASK_DIR, f"Checks{q}.lean"), "w") as fh:
        fh.write(checks_src)
    print(f"Generated q={q}: Q{q}Blocks.lean, {', '.join(x + '.lean' for x in fac_imports)}, Checks{q}.lean")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--qs", nargs="+", type=int, default=[13, 17])
    args = ap.parse_args()
    for q in args.qs:
        if q in (13, 17):
            generate_prime_19(q)
        elif q in (19, 23, 29, 31, 37, 41):
            generate_prime_tier2(q)
        else:
            raise ValueError(f"Tier for q={q} not yet wired in gen_aline_prime.py")


if __name__ == "__main__":
    main()
