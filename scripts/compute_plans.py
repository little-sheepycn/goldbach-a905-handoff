import json, math
from fractions import Fraction

gc = json.load(open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/group_cyclo_4965.json"))
coord_words = {int(k): int(v, 16) for k, v in gc["coord_words"].items()}

def digit(word, idx):
    v = (word >> (2 * idx)) & 3
    return 0 if v == 0 else (1 if v == 1 else -1)

def baseCoord(d, r, e):
    return digit(coord_words[d], r * d + (e % d))

def compute_plan(d, phi_d):
    N = 2 * phi_d - 1
    # Solve sum_{t=0}^{N-1} w_t * t^e = baseCoord(d, r, e) for e = 0..N-1
    # Using Lagrange basis polynomials at t = 0..N-1!
    # For each t, L_t(x) = prod_{j != t} (x - j) / (t - j) = sum_{e=0}^{N-1} c_{t,e} x^e
    # Wait: if w_t = sum_{e=0}^{N-1} c_{t,e} * baseCoord(d, r, e), then
    # sum_t w_t t^k = sum_e baseCoord(d, r, e) * sum_t c_{t,e} t^k = baseCoord(d, r, k)!
    # Because [t^k] is the transpose of Vandermonde, and C^T * V^T = I => V * C = I!
    # Wait: L_t(k) = delta_{t,k} = sum_e c_{t,e} k^e => C * V = I => V * C = I!
    # So sum_t (sum_e c_{t,e} b_e) t^k = sum_e b_e (sum_t t^k c_{t,e}) = b_k! YES!
    # Compute polynomial prod_{j != t} (x - j) in Z[x]:
    L_coeffs = []
    for t in range(N):
        poly = [1]
        denom = 1
        for j in range(N):
            if j == t: continue
            # multiply poly by (x - j)
            new_poly = [0]*(len(poly)+1)
            for idx, c in enumerate(poly):
                new_poly[idx] -= j * c
                new_poly[idx+1] += c
            poly = new_poly
            denom *= (t - j)
        L_coeffs.append([Fraction(c, denom) for c in poly])
    # Compute exact weights for each r in 0..phi_d-1
    weights = []
    lcm_den = 1
    for r in range(phi_d):
        row = []
        for t in range(N):
            val = sum(L_coeffs[t][e] * baseCoord(d, r, e) for e in range(N))
            lcm_den = math.lcm(lcm_den, val.denominator)
            row.append(val)
        weights.append(row)
    # Convert to integers scaled by lcm_den
    pos_rows, neg_rows = [], []
    max_val = 0
    for r in range(phi_d):
        prow, nrow = [], []
        for t in range(N):
            iv = int(weights[r][t] * lcm_den)
            if iv >= 0:
                prow.append(iv); nrow.append(0)
            else:
                prow.append(0); nrow.append(-iv)
            max_val = max(max_val, abs(iv))
        # Verify!
        for e in range(N):
            lhs = sum((prow[t] - nrow[t]) * (t ** e) for t in range(N))
            rhs = lcm_den * baseCoord(d, r, e)
            assert lhs == rhs
        pos_rows.append(prow)
        neg_rows.append(nrow)
    bit_w = max_val.bit_length() + 1
    # Round bit_w up to nice multiple of 4
    bit_w = ((bit_w + 3) // 4) * 4
    pos_words = [sum(v << (bit_w * t) for t, v in enumerate(row)) for row in pos_rows]
    neg_words = [sum(v << (bit_w * t) for t, v in enumerate(row)) for row in neg_rows]
    print(f"d={d}: phi={phi_d}, N={N}, den={lcm_den} ({lcm_den.bit_length()} bits), max_val={max_val} (bit_w={bit_w})")
    return {"d": d, "phi": phi_d, "samples": N, "den": lcm_den, "bit_w": bit_w,
            "pos": [hex(w) for w in pos_words], "neg": [hex(w) for w in neg_words]}

p11 = compute_plan(11, 10)
p28 = compute_plan(28, 12)
json.dump({"11": p11, "28": p28},
          open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/plans_11_28.json", "w"), indent=2)
