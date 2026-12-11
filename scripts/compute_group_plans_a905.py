import json, math
from fractions import Fraction

SCRATCH = "/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch"
qs = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

# 1. Group decompositions C_{s1} x C_{s2} x C_{s3} with s1 = 1:
#    For q = 3 mod 4 (phi = 2 * odd), use (1, 2, phi // 2) to halve max cyclotomic degree!
#    For q = 1 mod 4 (5, 13, 17, 29, 37, 41), use (1, 1, phi).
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
    found = None
    if (phi // 2) % 2 == 1:
        s1, s2, s3 = 1, 2, phi // 2
        g2 = q - 1  # order 2
        assert order(g2) == 2
        for g3 in units:
            if s3 == 1 and g3 == 1:
                found = (1, 2, 1, 1, g2, 1)
                break
            if order(g3) == s3:
                els = {(pow(g2, j, q) * pow(g3, k, q)) % q for j in range(2) for k in range(s3)}
                if len(els) == phi:
                    found = (1, 2, s3, 1, g2, g3)
                    break
    else:
        s1, s2, s3 = 1, 1, phi
        for g3 in units:
            if order(g3) == phi:
                found = (1, 1, phi, 1, 1, g3)
                break
    assert found is not None
    group_specs[str(q)] = found
    s1, s2, s3, g1, g2, g3 = found
    print(f"q={q:2d}: C_{s1} x C_{s2} x C_{s3:2d}  gens=({g1},{g2:2d},{g3:2d})")

all_d = sorted({d for (_, _, s3, _, _, _) in group_specs.values() for d in range(1, s3 + 1) if s3 % d == 0})
print("All 22 divisors d:", all_d)

def poly_divmod(a, b):
    a = list(a)
    db = len(b) - 1
    q = [0] * max(1, len(a) - db)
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
    p = [0] * (d + 1); p[0] = -1; p[d] = 1
    for k in range(1, d):
        if d % k == 0:
            p, rem = poly_divmod(p, phi_poly[k])
            assert not rem
    phi_poly[d] = p

coord_words = {}
for d in all_d:
    phi_d = len(phi_poly[d]) - 1
    word = 0
    for e in range(d):
        xe = [0] * (e + 1); xe[e] = 1
        _, rem = poly_divmod(xe, phi_poly[d])
        rem += [0] * (phi_d - len(rem))
        for r in range(phi_d):
            val = rem[r]
            assert val in (-1, 0, 1)
            enc = 0 if val == 0 else (1 if val == 1 else 2)
            word |= (enc << (2 * (r * d + e)))
    coord_words[d] = word

json.dump(
    {"groups": group_specs, "coord_words": {str(k): hex(v) for k, v in coord_words.items()}},
    open(f"{SCRATCH}/group_cyclo_a905.json", "w"), indent=2
)

# 2. Compute Lagrange plans for all d not already in PrimePowerAP.IntegerPlans (1,2,3,4,5,6,7,9,10,14)
#    or Task1e6f86 (8,12,16) — actually let's compute plans for ALL d in {11, 15, 18, 20, 21, 23, 28, 36, 40}!
def digit(word, idx):
    v = (word >> (2 * idx)) & 3
    return 0 if v == 0 else (1 if v == 1 else -1)

def baseCoord(d, r, e):
    return digit(coord_words[d], r * d + (e % d))

def compute_plan(d):
    phi_d = len(phi_poly[d]) - 1
    N = 2 * phi_d - 1
    L_coeffs = []
    for t in range(N):
        poly = [1]; denom = 1
        for j in range(N):
            if j == t: continue
            new_poly = [0] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                new_poly[idx] -= j * c
                new_poly[idx + 1] += c
            poly = new_poly; denom *= (t - j)
        L_coeffs.append([Fraction(c, denom) for c in poly])
    weights = []; lcm_den = 1
    for r in range(phi_d):
        row = []
        for t in range(N):
            val = sum(L_coeffs[t][e] * baseCoord(d, r, e) for e in range(N))
            lcm_den = math.lcm(lcm_den, val.denominator)
            row.append(val)
        weights.append(row)
    pos_rows, neg_rows = [], []; max_val = 0
    for r in range(phi_d):
        prow, nrow = [], []
        for t in range(N):
            iv = int(weights[r][t] * lcm_den)
            if iv >= 0: prow.append(iv); nrow.append(0)
            else: prow.append(0); nrow.append(-iv)
            max_val = max(max_val, abs(iv))
        for e in range(N):
            assert sum((prow[t] - nrow[t]) * (t ** e) for t in range(N)) == lcm_den * baseCoord(d, r, e)
        pos_rows.append(prow); neg_rows.append(nrow)
    bit_w = (((max_val.bit_length() + 1) + 3) // 4) * 4
    pos_words = [sum(v << (bit_w * t) for t, v in enumerate(row)) for row in pos_rows]
    neg_words = [sum(v << (bit_w * t) for t, v in enumerate(row)) for row in neg_rows]
    print(f"Plan d={d:2d}: phi={phi_d:2d}, N={N:2d}, den_bits={lcm_den.bit_length():3d}, bit_w={bit_w:3d}")
    return {"d": d, "phi": phi_d, "samples": N, "den": lcm_den, "bit_w": bit_w,
            "pos": [hex(w) for w in pos_words], "neg": [hex(w) for w in neg_words]}

new_ds = [11, 15, 18, 20, 21, 23, 28, 36, 40]
plans = {str(d): compute_plan(d) for d in new_ds}
json.dump(plans, open(f"{SCRATCH}/plans_a905.json", "w"), indent=2)
