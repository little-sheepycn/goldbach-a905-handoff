import json
from math import gcd

SRC = "/home/ycn/文档/goldbach/goldbach-work/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/FactorAlgebra.lean"
lines = open(SRC).read().split("\n")

def seg(a, b):
    return "\n".join(lines[a-1:b])

# ---- cyclotomic polynomials ----
def poly_mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return c

def poly_div_exact(a, b):
    a = a[:]
    q = [0]*(len(a)-len(b)+1)
    while len(a) >= len(b) and any(a):
        d = len(a)-len(b); c = a[-1]
        q[d] = c
        for i, bb in enumerate(b):
            a[d+i] -= c*bb
        while a and a[-1] == 0:
            a.pop()
    assert all(x == 0 for x in a)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q

def divisors(n): return [d for d in range(1, n+1) if n % d == 0]

cache = {}
def cyclo(n):
    if n in cache: return cache[n]
    num = [0]*(n+1); num[0] = -1; num[n] = 1
    den = [1]
    for d in divisors(n):
        if d < n: den = poly_mul(den, cyclo(d))
    cache[n] = poly_div_exact(num, den)
    return cache[n]

gc = json.load(open("data/group_cyclo_a905.json"))
words = {int(k): v for k, v in gc["coord_words"].items()}
D = [1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,28,36,40]
assert set(D) <= set(words), (set(D)-set(words))

height = {d: len(cyclo(d))-1 for d in D}
for d in D:
    assert height[d] == sum(1 for r in range(d) if gcd(r, d) == 1), d

def lower(d):
    q = cyclo(d)[:-1]
    return q + [0]*(height[d]-len(q))

sup = " ∨ ".join(f"d = {d}" for d in D)
height_block = "def height : ℕ→ℕ\n" + "\n".join(f"  | {d} => {height[d]}" for d in D) + "\n  | _ => 0"
word_block = "def coordinateWord : ℕ→ℕ\n" + "\n".join(f"  | {d} => {words[d]}" for d in D) + "\n  | _ => 0"
lc_lines = ["def lowerCoeff : ℕ→ℕ→ℤ"]
for d in D:
    for i, v in enumerate(lower(d)):
        if v: lc_lines.append(f"  | {d},{i} => {v}")
lc_lines.append("  | _,_ => 0")
lc_block = "\n".join(lc_lines)

A = seg(24, 155)
B = seg(331, 441)
C = seg(697, 797)

def clean(s):
    out = []
    for l in s.split("\n"):
        if l.strip() in ("namespace PrimePowerAP.ComponentCyclo", "end PrimePowerAP.ComponentCyclo"):
            continue
        out.append(l)
    return "\n".join(out)

A, B, C = clean(A), clean(B), clean(C)
C = C.split("open HistBank Cyclic")[0].rstrip()
A = A.replace(".2.2.1", ".2.2")
A = A.replace("(recurrence hd).2.2 ⟨r,hr⟩", "(recurrence hd).2.2.1 ⟨r,hr⟩")
B = B.replace(".2.2.1", ".2.2")
C = C.replace(".2.2.1", ".2.2")

# Replace blocks in A
import re
A = re.sub(r"abbrev Supported \(d : ℕ\) := .*", "abbrev Supported (d : ℕ) := " + sup, A, count=1)
A = re.sub(r"def height : ℕ→ℕ\n(  \| .*\n)+", height_block + "\n", A, count=1)
A = re.sub(r"def coordinateWord : ℕ→ℕ\n(  \| .*\n)+", word_block + "\n", A, count=1)
A = re.sub(r"def lowerCoeff : ℕ→ℕ→ℤ\n(  \| .*\n)+", lc_block + "\n", A, count=1)
A = A.replace("(0 < d ∧ 0 < height d ∧ height d=d.totient ∧ height d ≤ 12)",
              "(0 < d ∧ 0 < height d ∧ height d=d.totient)")
A = A.replace("theorem order_facts {d : ℕ} (hd : Supported d) : 0 < d ∧ 0 < height d ∧ height d=d.totient ∧ height d ≤ 12 :=",
              "theorem order_facts {d : ℕ} (hd : Supported d) : 0 < d ∧ 0 < height d ∧ height d=d.totient :=")
# branch counts 14 -> 20
old14 = " | ".join(["rfl"]*14)
new20 = " | ".join(["rfl"]*20)
A = A.replace(old14, new20)
B = B.replace(old14, new20)

head = """import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra

namespace SmallModAP.CycloAlg
open Finset Polynomial

"""
tail = """

end SmallModAP.CycloAlg
"""
text = head + A + "\n\n" + B + "\n\n" + C + tail
open("CycloAlg.lean", "w").write(text)
print("wrote CycloAlg.lean", len(text.split(chr(10))), "lines")
