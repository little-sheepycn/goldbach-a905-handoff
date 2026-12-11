import math, json

# 1. Find exact C_{s1} x C_{s2} x C_{s3} generators for all 16 moduli
# s1 in {1, 2}, s2 in {1, 2}, s3 = m
qs = [3, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20, 23, 24, 28, 29]
group_specs = {}

for q in qs:
    units = [a for a in range(1, q) if math.gcd(a, q) == 1]
    phi = len(units)
    def order(g):
        x, k = g % q, 1
        while x != 1:
            x = (x * g) % q
            k += 1
        return k
    # Try cyclic (1, 1, phi) for q in {5, 13, 17, 29}
    # Try (1, 2, phi//2) for q in {3, 4, 7, 8, 11, 12, 16, 19, 20, 23, 28}
    # Try (2, 2, 2) for q == 24
    found = None
    if q == 24:
        s1, s2, s3 = 2, 2, 2
        for g1 in units:
            if order(g1) != 2: continue
            for g2 in units:
                if order(g2) != 2: continue
                for g3 in units:
                    if order(g3) != 2: continue
                    els = {(pow(g1, i, q) * pow(g2, j, q) * pow(g3, k, q)) % q
                           for i in range(2) for j in range(2) for k in range(2)}
                    if len(els) == phi:
                        found = (s1, s2, s3, g1, g2, g3)
                        break
                if found: break
            if found: break
    elif q in {5, 13, 17, 29}:
        s1, s2, s3 = 1, 1, phi
        for g3 in units:
            if order(g3) == phi:
                found = (s1, s2, s3, 1, 1, g3)
                break
    else:
        s1, s2, s3 = 1, 2, phi // 2
        for g2 in units:
            if order(g2) != 2: continue
            for g3 in units:
                if order(g3) != s3: continue
                els = {(pow(g2, j, q) * pow(g3, k, q)) % q
                       for j in range(2) for k in range(s3)}
                if len(els) == phi:
                    found = (s1, s2, s3, 1, g2, g3)
                    break
            if found: break
    assert found is not None, f"No decomposition for q={q}"
    group_specs[q] = found
    s1, s2, s3, g1, g2, g3 = found
    # Verify bijection and homomorphism
    def res(c):
        c1 = c // (s2 * s3)
        c2 = (c // s3) % s2
        c3 = c % s3
        return (pow(g1, c1, q) * pow(g2, c2, q) * pow(g3, c3, q)) % q
    def op(i, j):
        i1, i2, i3 = i // (s2 * s3), (i // s3) % s2, i % s3
        j1, j2, j3 = j // (s2 * s3), (j // s3) % s2, j % s3
        return ((i1 + j1) % s1) * (s2 * s3) + ((i2 + j2) % s2) * s3 + ((i3 + j3) % s3)
    seen = [res(c) for c in range(phi)]
    assert len(set(seen)) == phi and set(seen) == set(units)
    for i in range(phi):
        for j in range(phi):
            assert res(op(i, j)) == (res(i) * res(j)) % q
    print(f"q={q:2d}: C_{s1} x C_{s2} x C_{s3:2d}  gens=({g1:2d},{g2:2d},{g3:2d})  OK")

# 2. Compute coordinateWord30 for all needed divisors d of s3
all_d = sorted({d for (s1,s2,s3,_,_,_) in group_specs.values() for d in range(1, s3+1) if s3 % d == 0})
print("\nAll needed d:", all_d)

# Compute cyclotomic polynomial Phi_d(x) in Z[x]
def poly_mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r

def poly_divmod(a, b):
    a = list(a)
    db = len(b) - 1
    assert b[-1] == 1
    q = [0]*max(1, len(a) - db)
    while len(a) - 1 >= db:
        c = a[-1]
        shift = len(a) - 1 - db
        q[shift] = c
        for i in range(db + 1):
            a[shift + i] -= c * b[i]
        while a and a[-1] == 0:
            a.pop()
    return q, a

phi_poly = {}
for d in range(1, max(all_d) + 1):
    # x^d - 1
    p = [0]*(d+1); p[0] = -1; p[d] = 1
    for k in range(1, d):
        if d % k == 0:
            p, rem = poly_divmod(p, phi_poly[k])
            assert not rem
    phi_poly[d] = p

# Encoding of digit in Task0ad539/FactorAlgebra:
# digit word idx: 2-bit nibble? Wait: let us check coordinateWord(2) = 0x9 = 1001_2, coordinateWord(1) = 0x1 = 0001_2!
# In FactorAlgebra: each entry is 2 bits (0 -> 0, 1 -> +1, 2 -> -1)? Wait: 0x9 = 0b1001 -> idx 0 is 1 (+1), idx 1 is 2 (-1)!
# Let us verify against coordinateWord2 for d = 1, 2, 3, 4, 5, 6, 8, 12, 16!
known = {
    1: 0x1,
    2: 0x9,
    3: 0x921,
    4: 0x8421,
    5: 0x9021081201,
    6: 0xa144a1,
    7: 0x900210081020108012001,
    8: 0x8040201008040201,
    9: 0x810008100081020010200102001,
    12: 0x880440220110408804102201,
    14: 0xa0014004802100820104040820108021004400a001,
    16: 0x8000400020001000080004000200010000800040002000100008000400020001,
}

coord_words = {}
for d in all_d:
    phi_d = len(phi_poly[d]) - 1
    # For each e in 0..d-1, reduce x^e mod Phi_d(x)
    # baseCoord d r e = coeff of x^r in (x^e mod Phi_d(x))
    word = 0
    for e in range(d):
        xe = [0]*(e+1); xe[e] = 1
        _, rem = poly_divmod(xe, phi_poly[d])
        rem += [0]*(phi_d - len(rem))
        for r in range(phi_d):
            val = rem[r]
            assert val in (-1, 0, 1), f"d={d} e={e} r={r} val={val}"
            enc = 0 if val == 0 else (1 if val == 1 else 2)
            idx = r * d + e
            word |= (enc << (2 * idx))
    coord_words[d] = word
    if d in known:
        assert word == known[d], f"Mismatch for d={d}: got {hex(word)}, expected {hex(known[d])}"
    print(f"d={d:2d} (phi={phi_d:2d}): {hex(word)}")

json.dump({"groups": group_specs, "coord_words": {str(k): hex(v) for k, v in coord_words.items()}},
          open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/group_cyclo_4965.json", "w"), indent=2)
