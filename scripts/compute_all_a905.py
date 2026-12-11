import json, math
from fractions import Fraction

qs = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
wheel_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
wheel = math.prod(wheel_primes)
NUMERATOR = math.prod(p - 1 for p in wheel_primes)  # 44144787456000
assert wheel == 304250263527210 and NUMERATOR == 44144787456000

# 1. refMod assignment:
# 3|9 -> 9, 5|15 -> 9, 7|21 -> 25, 11|33 -> 25, 13|39 -> 49, 17|51 -> 49
# 19,23,29 -> 25 (since q < 30.52), 31,37,41,43,47 -> 49 (since q >= 31 > 30.52)
REF_MOD = {
    3: 9, 5: 9,
    7: 25, 11: 25, 19: 25, 23: 25, 29: 25,
    13: 49, 17: 49, 31: 49, 37: 49, 41: 49, 43: 49, 47: 49,
}
RATE = {9: 524288, 25: 262144, 49: 131072}
START_BIN = {9: 14486612, 25: 7243306, 49: 3621653}
BASE_BIN = {9: 1971952, 25: 985976, 49: 492988}
CAP_BIN = {9: 10864959, 25: 5432479, 49: 2716239}

# Exact seed arithmetic from Task0ad539/Edges.lean!
SCALE = 1461501637330902918203684832716283019655932542976  # 1 << 160
SEEDS = {
    524288: (1461504424926711192213348962682034439069031777036, 1461504424926711192213348962682034439069031777037),
    262144: (1461507212527836388347368841282109413332230836602, 1461507212527836388347368841282109413332230836603),
    131072: (1461512787746037587553430451638622493375192811916, 1461512787746037587553430451638622493375192811917),
}

def pair_mul(a, b):
    lo = (a[0] * b[0]) // SCALE
    hi = (a[1] * b[1] + SCALE - 1) // SCALE
    return (lo, hi)

_AT_MEMO = {}
def at_index(rate, j):
    key = (rate, j)
    hit = _AT_MEMO.get(key)
    if hit is not None:
        return hit
    if j == 0:
        return (SCALE, SCALE)
    t = at_index(rate, j // 2)
    sq = pair_mul(t, t)
    res = sq if j % 2 == 0 else pair_mul(sq, SEEDS[rate])
    _AT_MEMO[key] = res
    return res

def up_val(p_lo):
    return (p_lo + SCALE - 1) // SCALE

def exact_edge(rate, j):
    p = at_index(rate, j)
    return up_val(p[0]) == up_val(p[1])

def node_at(ref_mod, i):
    rate = RATE[ref_mod]
    jb = START_BIN[ref_mod] + 4 * i
    return up_val(at_index(rate, jb)[0])

# 2. GRH Slabs (checkSlabD from SlabData.lean)
def log2_nat(n):
    return n.bit_length() - 1 if n > 0 else 0

def logLo(n):
    if n <= 1: return 0
    k = log2_nat(n); p = 1 << k; A, B, S = n - p, n + p, 1000000
    return (k * 693147 + (2 * S * A) // B + (2 * S * A**3) // (3 * B**3)
            + (2 * S * A**5) // (5 * B**5) + (2 * S * A**7) // (7 * B**7))

def logHi(n):
    if n <= 1: return 0
    k = log2_nat(n); p = 1 << k; A, B, S = n - p, n + p, 1000000
    return (k * 693148 + (2 * S * A + B - 1) // B + (2 * S * A**3 + 3 * B**3 - 1) // (3 * B**3)
            + (2 * S * A**5 + 5 * B**5 - 1) // (5 * B**5)
            + (2 * S * A**7 + 7 * B**7 - 1) // (7 * B**7)
            + (S * A**9 + 4 * B**9 - 1) // (4 * B**9))

def isqrtHi(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1

def ceilDiv(a, b):
    return (a + b - 1) // b

def totient(n):
    r, d, t = n, 2, n
    while d*d <= t:
        if t % d == 0:
            while t % d == 0: t //= d
            r -= r // d
        d += 1
    if t > 1: r -= r // t
    return r

def mu(n):
    c, d, t = 0, 2, n
    while d*d <= t:
        if t % d == 0:
            t //= d
            if t % d == 0: return 0
            c += 1
        d += 1
    if t > 1: c += 1
    return -1 if c % 2 else 1

def divs(n):
    return [d for d in range(1, n+1) if n % d == 0]

def is_prime(n):
    return n >= 2 and all(n % k != 0 for k in range(2, math.isqrt(n)+1))

def divOut(p, k, d):
    for _ in range(k):
        if d % p == 0: d //= p
    return d

def phiPrimComp(f):
    return sum(mu(f // k) * totient(k) for k in divs(f))

def avgQHi1e6(d):
    ph = totient(d)
    num = sum(phiPrimComp(f) * (logHi(f) if phiPrimComp(f) >= 0 else logLo(f)) for f in divs(d))
    return ceilDiv(max(0, num), ph)

def primeAvgHi1e6(d):
    ph = totient(d); tot = 0
    for p in divs(d):
        if not is_prime(p): continue
        t = totient(divOut(p, 7, d))
        if t > 2:
            c = t - 2
            s = (ceilDiv(1227 * 10**6, 10 * (131 * p - 100))
                 + ceilDiv(573 * 10**6, 1000 * (p**3 - 1))
                 + ceilDiv((937 + 1747) * 10**6, 1000 * (p**8 - 1)))
            tot += c * logHi(p) * s
    return ceilDiv(tot, ph * 10**6)

def checkSlabD(xl, xr, d):
    ph = totient(d); c = 4 * ph
    sx_lo = math.isqrt(xl); sx_hi = isqrtHi(xr)
    target = (sx_lo * 10**12) // (3361 * logHi(xl))
    Q = avgQHi1e6(d); P = primeAvgHi1e6(d)
    L_hi = logHi(2 * sx_hi) - logLo(c)
    t_quad = ceilDiv(159156 * L_hi * L_hi + 318311 * Q * L_hi, 10**12)
    t_linQ = ceilDiv(628000 * Q, 10**6)
    t_pole = ceilDiv(6688676, ph)
    t_linL = (486500 * L_hi) // 10**6
    Z_core = t_quad + t_linQ + t_pole + P - t_linL - 728600
    Z_tot = Z_core + ceilDiv(55 * c * Z_core, 100 * sx_lo)
    extra = ceilDiv(50150000 + 7 * logHi(xr), sx_lo)
    smooth = 4000000 + ceilDiv(4800000 * c, sx_lo)
    cond1 = sum(1 for p in divs(d) if is_prime(p)) <= 2
    num = sum(phiPrimComp(f) * (logHi(f) if phiPrimComp(f) >= 0 else logLo(f)) for f in divs(d))
    return (cond1 and num >= 0 and logLo(c) <= logHi(2 * sx_hi)
            and t_linL + 728600 <= t_quad + t_linQ + t_pole + P
            and Z_tot + extra + smooth <= target)

def build_slabs(q, start_th=9000000000000):
    th = start_th
    while not checkSlabD(th, th + 10**10, q):
        th += 10**10
    slabs = []; cur = th
    while cur < 110 * 10**12:
        lo, hi = cur, 110 * 10**12
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if checkSlabD(cur, mid, q): lo = mid
            else: hi = mid - 1
        if lo < 110 * 10**12:
            lo = (lo // 10**9) * 10**9
            if lo <= cur: lo = cur + 10**9
        slabs.append([cur, lo])
        cur = lo
    return th, slabs

# 3. Wheel Rank & Uniform Discrepancy Bounds
def eval_rank(q, ps_cop, n):
    # exact inclusion-exclusion over ps_cop for {1 <= m <= n : gcd(m, prod ps_cop)=1 and m % q = a}
    # Use dynamic programming / recursion matching Rank.step!
    def rank0(a, m):
        return (m + q - a) // q
    f = rank0
    for p in ps_cop:
        z = pow(p, -1, q)
        prev = f
        f = (lambda prev, p, z: lambda a, m: prev(a, m) - prev((a * z) % q, m // p))(prev, p, z)
    return f

def compute_profile(ps):
    V = math.prod(ps)
    ph = math.prod(p - 1 for p in ps)
    # Compute prefixCount(V, s) for s = 0..V using sieve!
    cop = bytearray([1]) * (V + 1)
    cop[0] = 0
    for p in ps:
        cop[p::p] = bytearray(len(cop[p::p]))
    # prefixCount(V, s) = sum_{i=0}^{s-1} [gcd(i+1, V) == 1] = sum_{m=1}^s cop[m]
    # Wait: Bounds V ph A B requires:
    # ph * s <= V * prefixCount(V, s) + A  => A >= max_s (ph * s - V * pref[s])
    # V * prefixCount(V, s) <= ph * s + B  => B >= max_s (V * pref[s] - ph * s)
    pref = 0
    max_A, max_B = 0, 0
    prefs = [0] * (V + 1)
    for s in range(1, V + 1):
        pref += cop[s]
        prefs[s] = pref
        diff = ph * s - V * pref
        if diff > max_A: max_A = diff
        if -diff > max_B: max_B = -diff
    assert max_A + max_B == V * 0 + max_A + max_B
    return V, ph, max_A, max_B, prefs

# Cache profiles
profile_cache = {}

params = {}
for q in qs:
    phi = q - 1
    den_factor = q if q in (43, 47) else phi
    den_mod = wheel * den_factor
    rm = REF_MOD[q]
    rate = RATE[rm]
    th, slabs = build_slabs(q, 9000000000000)
    # Compute topBin = floor(rate * log(th)) verified by exact_edge!
    tb = int(math.floor(rate * math.log(th)))
    while up_val(at_index(rate, tb + 1)[0]) <= th:
        tb += 1
    while up_val(at_index(rate, tb)[0]) > th:
        tb -= 1
    assert exact_edge(rate, tb) and exact_edge(rate, tb + 1)
    assert up_val(at_index(rate, tb)[0]) <= th < up_val(at_index(rate, tb + 1)[0])
    sb = START_BIN[rm]
    cc = (tb + 1 - sb + 3) // 4
    top_node = node_at(rm, cc)
    assert node_at(rm, 0) <= 10**12 and th <= top_node
    if q >= 7:
        # Ensure cc <= Mesh.cellCount(rm) so span(q, k) <= span(rm, k) for zero-memory Scalar reuse!
        REF_CC = {9: 295239, 25: 147620, 49: 73810}
        assert cc <= REF_CC[rm], f"q={q}: cc={cc} > REF_CC={REF_CC[rm]}"

    # Endpoint rank error at B = 10^9
    ps_cop = [p for p in wheel_primes if p != q]
    rk = eval_rank(q, ps_cop, 10**9)
    err_num = 0
    for a in range(1, q):
        val = rk(a, 10**9)
        err_num = max(err_num, abs(den_mod * val - NUMERATOR * 10**9))

    # Uniform discrepancy bound: choose primes <= 17 (V <= 510510) so q >= 19 all share [2,3,5,7,11,13,17]!
    ps_base = [p for p in ps_cop if p <= 17]
    lifts = [p for p in ps_cop if p > 17]
    key = tuple(ps_base)
    if key not in profile_cache:
        profile_cache[key] = compute_profile(ps_base)
    V, ph_V, A, B, prefs = profile_cache[key]
    z = pow(q, -1, V)
    max_e = 0
    for a in range(1, q):
        s = (a * z + V - 1) % V
        assert (q * (s + 1)) % V == a % V
        c = prefs[s]
        e1 = q * (V * c + A) + ph_V * a - q * ph_V * s
        e2 = q * (B + ph_V * s) + ph_V * (q - a) - q * V * c
        max_e = max(max_e, e1, e2, 0)
    # Apply lifts: each lift p multiplies ErrorBound by 2!
    u_err = Fraction(max_e, q * V) * (2 ** len(lifts))
    ep_err = Fraction(err_num, den_mod)
    # allowance must satisfy (4/3)*uniform + endpointError <= allowance (see LongSum.lean)
    total_long_err = Fraction(4, 3) * u_err + ep_err
    allowance = (total_long_err.numerator + total_long_err.denominator - 1) // total_long_err.denominator
    params[str(q)] = {
        "q": q, "phi": phi, "den_factor": den_factor, "den_mod": den_mod,
        "refMod": rm, "rate": rate, "threshold": th, "slabs": slabs,
        "topBin": tb, "cellCount": cc, "topNode": top_node,
        "errNum": err_num, "ps": ps_base, "lifts": lifts,
        "V": V, "ph": ph_V, "A": A, "B": B, "e": max_e, "z": z,
        "u_num": u_err.numerator, "u_den": u_err.denominator,
        "allowance": allowance,
    }
    print(f"q={q:2d} (ref={rm:2d}): th={th/1e12:.2f}e12, cc={cc:6d}, topNode={top_node/1e12:.3f}e12, V={V:6d}, allow={allowance:4d}, slabs={len(slabs)}")

json.dump(params, open("/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_a905_raw.json", "w"), indent=2)
