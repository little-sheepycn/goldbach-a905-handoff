import json, math

def log2_nat(n):
    return n.bit_length() - 1 if n > 0 else 0

def logLo(n):
    if n <= 1: return 0
    k = log2_nat(n)
    p = 1 << k
    A, B, S = n - p, n + p, 1000000
    return (k * 693147 + (2 * S * A) // B + (2 * S * A**3) // (3 * B**3)
            + (2 * S * A**5) // (5 * B**5) + (2 * S * A**7) // (7 * B**7))

def logHi(n):
    if n <= 1: return 0
    k = log2_nat(n)
    p = 1 << k
    A, B, S = n - p, n + p, 1000000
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

def primeAvgHiEven1e6(d):
    ph = totient(d)
    tot = 0
    for p in divs(d):
        if not is_prime(p): continue
        t = totient(divOut(p, 7, d))
        if t > 2:
            c = t - 2
            s = (ceilDiv(1227 * 10**6, 10 * (118 * p - 100))
                 + ceilDiv(573 * 10**6, 1000 * (p**3 - 1))
                 + ceilDiv((937 + 1747) * 10**6, 1000 * (p**8 - 1)))
            tot += c * logHi(p) * s
    return ceilDiv(tot, ph * 10**6)

def checkSlabEven(xl, xr, d):
    ph = totient(d)
    c = 4 * ph
    sx_lo = math.isqrt(xl)
    sx_hi = isqrtHi(xr)
    target = (sx_lo * 10**12) // (3361 * logHi(xl))
    Q = avgQHi1e6(d)
    P = primeAvgHiEven1e6(d)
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
    cond2 = num >= 0
    cond3 = logLo(c) <= logHi(2 * sx_hi)
    cond4 = t_linL + 728600 <= t_quad + t_linQ + t_pole + P
    cond5 = Z_tot + extra + smooth <= target
    return cond1 and cond2 and cond3 and cond4 and cond5

path = "/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"
params = json.load(open(path))
for k, p in params.items():
    q = p["q"]
    ok_all = all(checkSlabEven(s[0], s[1], q) for s in p["slabs"])
    if not ok_all:
        # Find exact minimum threshold (multiple of 10^10) where checkSlabEven(x, x + 10^10, q) holds
        th = p["threshold"]
        while not checkSlabEven(th, th + 10**10, q):
            th += 10**10
        # Build greedy slabs covering [th, 110e12]
        slabs = []
        cur = th
        while cur < 110 * 10**12:
            # binary search max xr <= 110e12
            lo, hi = cur, 110 * 10**12
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if checkSlabEven(cur, mid, q): lo = mid
                else: hi = mid - 1
            # round lo down to multiple of 10^9 if < 110e12
            if lo < 110 * 10**12:
                lo = (lo // 10**9) * 10**9
                if lo <= cur: lo = cur + 10**9
            slabs.append([cur, lo])
            cur = lo
        print(f"q={q:2d}: threshold {p['threshold']/1e12:.2f}e12 -> {th/1e12:.2f}e12, {len(slabs)} slabs: {slabs}")
        p["threshold"] = th
        p["slabs"] = slabs
    else:
        print(f"q={q:2d}: ALL {len(p['slabs'])} SLABS ALREADY OK! thresh={p['threshold']/1e12:.2f}e12")

with open(path, "w") as f:
    json.dump(params, f, indent=2)
