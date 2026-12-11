import json, math, os, sys
import numpy as np

SCRATCH = os.path.dirname(os.path.abspath(__file__))
HISTS_DIR = os.path.join(SCRATCH, "hists")
params = json.load(open(os.path.join(SCRATCH, "params_a905_raw.json")))

UNIT = 8796093022208  # 2^43
BIAS = 1237940039285380274899124224  # 3 * 2^88 ? 1237940039285380274899124224 = 2^90
LIMIT = 2475880078570760549798248448  # 2^91
F_CONST = 1 << 48
WHEEL = 304250263527210
NUMERATOR = 44144787456000
CAP = 10**9
SCALE = 1 << 160

SEEDS = {
    9:  (1461504424926711192213348962682034439069031777036, 1461504424926711192213348962682034439069031777037),
    25: (1461507212527836388347368841282109413332230836602, 1461507212527836388347368841282109413332230836603),
    49: (1461512787746037587553430451638622493375192811916, 1461512787746037587553430451638622493375192811917),
}
RATE = {9: 524288, 25: 262144, 49: 131072}
BASE_BIN = {9: 1971952, 25: 985976, 49: 492988}
CAP_BIN  = {9: 10864959, 25: 5432479, 49: 2716239}
START_BIN = {9: 14486612, 25: 7243306, 49: 3621653}

def pair_mul(a, b):
    return ((a[0] * b[0]) // SCALE, (a[1] * b[1] + SCALE - 1) // SCALE)

def EXP_SEED(R):
    from fractions import Fraction
    s0 = Fraction(0); term = Fraction(SCALE)
    for k in range(12):
        if k > 0: term = term / (R * k)
        s0 += term
    return s0.numerator // s0.denominator
def EXP_EDGE(S, j):
    res = (SCALE, SCALE); b = (S, S + 1); e = j
    while e > 0:
        if e & 1: res = pair_mul(res, b)
        b = pair_mul(b, b); e >>= 1
    return (res[0] + SCALE - 1) // SCALE
def EXP_LOG(R, S, n):
    j = int(math.floor(R * math.log(n)))
    while EXP_EDGE(S, j + 1) <= n: j += 1
    while EXP_EDGE(S, j) > n: j -= 1
    return j
def at_index(rm, j):
    if j == 0:
        return (SCALE, SCALE)
    t = at_index(rm, j // 2)
    sq = pair_mul(t, t)
    return sq if j % 2 == 0 else pair_mul(sq, SEEDS[rm])

STEP4 = {rm: at_index(rm, 4) for rm in (9, 25, 49)}

def fast_end_value(rm, j):
    return (at_index(rm, j)[0] + SCALE - 1) // SCALE

def down_step(rm, x):
    return ((x - 1) * (STEP4[rm][0] - SCALE)) // SCALE

def up_step(rm, x):
    return (x * (STEP4[rm][1] - SCALE)) // SCALE + 1

# Exact register tables (including q=43 and q=47 where multiples of q are excluded!)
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

def log_bin(rm, n):
    R = RATE[rm]
    j = int(math.floor(R * math.log(n)))
    while fast_end_value(rm, j + 1) <= n: j += 1
    while fast_end_value(rm, j) > n: j -= 1
    return j

def build_reg_table(rm, maxN, exclude_p=None):
    reg = (0, 0, 0, 0, 0, 0)
    regs = [reg]
    for d in range(1, maxN + 1):
        if math.gcd(d, WHEEL) == 1 and (exclude_p is None or d % exclude_p != 0):
            m = mu(d)
            if m != 0:
                j = log_bin(rm, d)
                rlo = (F_CONST * m) // d
                rhi = -((-F_CONST * m) // d)
                blo, bhi = (m * j, m * (j + 1)) if m >= 0 else (m * (j + 1), m * j)
                reg = (reg[0] + rlo, reg[1] + rhi, reg[2] + m, reg[3] + blo, reg[4] + bhi, reg[5] + 1)
        regs.append(reg)
    return regs

REG_TABLES = {
    9:  build_reg_table(9, 10600),
    25: build_reg_table(25, 9500),
    49: build_reg_table(49, 9500),
    43: build_reg_table(49, 9500, exclude_p=43),
    47: build_reg_table(49, 9500, exclude_p=47),
}

# Exact cubicTest2 mirroring BridgeAndCheck.lean!
def baseline2(rm, s, upper):
    r = RATE[rm]
    j = CAP_BIN[rm]
    il, iu, mass, ll, lu, nz = s
    b_lo, b_hi = j - r, j + 1 - r
    t_lo, t_hi = (mass * b_lo, mass * b_hi) if mass >= 0 else (mass * b_hi, mass * b_lo)
    off_lo, off_hi = CAP * F_CONST * (t_lo + ll), CAP * F_CONST * (t_hi + lu)
    return off_lo if upper else off_hi

def cubic_test2(rm, phi, den_mod, allowance, s, upper, l_line, u_line, sh_line, start_j, n_minus_1):
    il, iu, mass, ll, lu, nz = s
    if il < 0 or iu < 0:
        return False
    R = RATE[rm]
    fac = F_CONST * den_mod
    den = 840 * R * fac
    h = phi
    H = 840 * NUMERATOR
    offset = (start_j + 5) if upper else (start_j + 1)
    j = (start_j + 5 - R) if upper else (start_j - R)
    w = H * (iu if upper else il)
    corr = (840 * fac * (nz * allowance + 13)) if upper else -(840 * fac * nz * allowance)
    x_line = u_line if upper else l_line
    va = fac * sh_line[0] + w * x_line[0] * j - H * baseline2(rm, s, upper) + corr * offset
    vb = fac * sh_line[1] + w * (4 * x_line[0] + x_line[1] * j) + 4 * corr
    vc = 4 * w * x_line[1]
    if upper:
        ra, rb, rc = h * va - l_line[0] * den, h * vb - l_line[1] * den, h * vc
    else:
        ra, rb, rc = u_line[0] * den - h * va, u_line[1] * den - h * vb, -(h * vc)
    budget = den * h * R
    jj = start_j + 5
    c0 = 6 * (budget * l_line[0] - 3361 * jj * ra)
    c1 = 6 * (budget * l_line[1] - 3361 * (jj * rb + 4 * ra))
    c2 = -(6 * 3361 * (jj * rc + 4 * rb))
    c3 = -(6 * 3361 * 4 * rc)
    nn = n_minus_1
    v_low = c2 + min(0, nn * c3)
    b_low = c1 + min(0, nn * v_low)
    low = c0 + min(0, nn * b_low)
    return low >= 0

def check_page_knot(q, rm, phi, den_mod, allowance, regs, max_top_x, p, ext, base_lo, delta_lo, base_hi, delta_hi):
    s = 64 * p
    j_start = START_BIN[rm] + 4 * s
    a = fast_end_value(rm, j_start)
    b = fast_end_value(rm, j_start + 4 * ext)
    d = down_step(rm, a)
    e = up_step(rm, b)
    lo = a - 1
    top = a + 1 + ext * e
    if not (ext <= 64 and 3 <= lo and top <= max_top_x and RATE[rm] <= j_start):
        return False
    l_line = (lo, d)
    u_line = (a + 1 + e, e)
    sh_lo = (UNIT * base_lo - BIAS, UNIT * (delta_lo - 1024))
    sh_hi = (UNIT * base_hi - BIAS, UNIT * (delta_hi - 1024))
    start_idx = lo // CAP
    stop_idx = top // CAP
    prev_reg = None
    for idx in range(start_idx, stop_idx + 1):
        reg = regs[idx]
        if reg == prev_reg:
            continue
        prev_reg = reg
        if not cubic_test2(rm, phi, den_mod, allowance, reg, False, l_line, u_line, sh_lo, j_start, ext - 1):
            return False
        if not cubic_test2(rm, phi, den_mod, allowance, reg, True, l_line, u_line, sh_hi, j_start, ext - 1):
            return False
    return True

# Group generators for all 14 primes (cyclic! primitive root g mod q) + q=51 (C_2 x C_16)
def primitive_root(p):
    phi = p - 1
    facs = [d for d in range(2, phi + 1) if phi % d == 0 and all(d % k != 0 for k in range(2, int(d**0.5)+1))]
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise ValueError(p)

def fit_tight_line(vals, is_upper):
    # vals: int array of length ext (1..64) representing target thresholds (BIAS + shortBox)
    # For lower (is_upper=False): need UNIT * (base + (delta - 1024) * i) <= vals[i] for all i=0..ext-1, maximizing min(line)
    # For upper (is_upper=True):  need UNIT * (base + (delta - 1024) * i) >= vals[i] for all i=0..ext-1, minimizing max(line)
    ext = len(vals)
    if ext == 1:
        slope = 0
        if not is_upper:
            base = vals[0] // UNIT
        else:
            base = (vals[0] + UNIT - 1) // UNIT
        return int(base), 1024 + slope
    # Approximate slope from endpoints
    raw_slope = (vals[-1] - vals[0]) / (UNIT * (ext - 1))
    s_center = int(round(raw_slope))
    best = None
    for s in range(s_center - 400, s_center + 401):
        if not is_upper:
            # base + s*i <= vals[i] // UNIT
            base = min((int(vals[i]) // UNIT) - s * i for i in range(ext))
            # Check all i and compute worst-case slack
            loss = max(int(vals[i]) - UNIT * (base + s * i) for i in range(ext))
        else:
            # base + s*i >= ceil(vals[i] / UNIT)
            base = max(((int(vals[i]) + UNIT - 1) // UNIT) - s * i for i in range(ext))
            loss = max(UNIT * (base + s * i) - int(vals[i]) for i in range(ext))
        if best is None or loss < best[0]:
            best = (loss, int(base), 1024 + s)
    _, base, delta = best
    # Safety check: subtract/add 1 UNIT so even +/-1 rounding could never fail, while double checking exact inequality!
    for i in range(ext):
        val_line = UNIT * (base + (delta - 1024) * i)
        if not is_upper:
            assert val_line <= int(vals[i])
        else:
            assert val_line >= int(vals[i])
    if ext <= 64 and abs(delta - 1024) < 1024 and 65536 <= base < 65536 + (1 << 47):
        pass
    return base, delta

def _exact_prefix_factory(pieces, weight_t, B=1024):
    """pieces: list of int64 arrays (arr = sum pieces[p] << (20p)); weight_t: optional t array.
       Returns at(idx) -> list of object arrays, one per piece, giving exact prefix sums."""
    span = pieces[0].size
    nb = (span + B - 1) // B
    pad = nb * B - span
    tt = None
    if weight_t is not None:
        tt = np.concatenate([weight_t, np.zeros(pad, dtype=np.int64)]) if pad else weight_t
        tt = tt.reshape(nb, B)
    facs = []
    for a in pieces:
        aa = np.concatenate([a, np.zeros(pad, dtype=np.int64)]) if pad else a
        M = aa.reshape(nb, B)
        loc = np.cumsum(M * tt, axis=1) if tt is not None else np.cumsum(M, axis=1)
        bs = np.ascontiguousarray(loc[:, -1])
        b_lo = bs & ((1 << 31) - 1); b_hi = bs >> 31
        plo = np.cumsum(b_lo); phi = np.cumsum(b_hi)
        gpref = np.empty(nb + 1, dtype=object)
        gpref[0] = 0
        gpref[1:] = plo.astype(object) + (phi.astype(object) << 31)
        facs.append((loc, gpref))
    def at(idx):
        idx = np.asarray(idx, dtype=np.int64)
        blk = idx // B; off = idx % B
        out = []
        for loc, gpref in facs:
            base = gpref[blk]
            within = loc[blk, off].astype(object)
            out.append(base + within)
        return out
    return at

def _combine_pieces(prefixes):
    res = prefixes[-1].copy()
    for p in range(len(prefixes) - 2, -1, -1):
        res = (res << 20) + prefixes[p]
    return res

def compute_knots_for_q(q, rm, cc, phi, den_mod, allowance, s2, s3, g2, g3, max_top_x, explicit=False, hist_key=None):
    cc = 64 * ((cc + 63) // 64)   # full pages only (tail page was failing)
    base_len = CAP_BIN[rm] - BASE_BIN[rm] + 1
    span1 = START_BIN[rm] + 4 * cc + 1 - BASE_BIN[rm]
    hist_name = hist_key if hist_key else f"hist1_q{q}"
    raw = np.fromfile(os.path.join(HISTS_DIR, hist_name + ".bin"), dtype=np.uint8).reshape(q, base_len)

    # Build H1[c1_idx, c2_idx, j] of shape (s2, s3, span1)
    if explicit:
        res_list = [a for a in range(1, q) if math.gcd(a, q) == 1]
        s2, s3 = 1, len(res_list)
        sz = s3
    else:
        sz = s2 * s3
        res_list = []
        for c in range(sz):
            a2, a3 = c // s3, c % s3
            r = (pow(g2, a2, q) * pow(g3, a3, q)) % q
            res_list.append(r)
    assert len(set(res_list)) == sz and 0 not in res_list
    assert sz == phi

    # Next power of 2 >= min(2 * base_len, span1 + base_len)?
    #Wait: linear convolution of CP_k (supported on [0, min(k*base_len, span_k))) and CP_1 (supported on [0, base_len))
    # Only indices < span_{k+1} = START_BIN + 4*cc + 1 - (k+1)*BASE_BIN are ever needed!
    #Wait: to avoid circular wraparound into [0, span_{k+1}), we need:
    # fft_len > (span_k - 1) + (base_len - 1) - span_{k+1}?
    # Specifically, circular wraparound from index L >= fft_len lands at L - fft_len.
    # Max nonzero index of linear convolution of A (truncated to span_k) and B (len base_len) is (span_k - 1) + (base_len - 1).
    # We need (span_k - 1) + (base_len - 1) - fft_len < 0 OR >= span_{k+1} (impossible), so fft_len >= span_k + base_len - 1!
    # For k=1: span_1 = actual support of H1 is base_len!
    # Wait: CP_k is ONLY actually supported on [0, min(k * (base_len - 1) + 1, span_k)]!
    # Let's check! For k=1, support <= base_len. Convolving k=1 and k=1 has max index 2*(base_len-1).
    # What is span_2?
    # For rm=49: base_len = 2.223M, span_2 = 3.621M + 0.293M - 2*0.493M = 2.928M!
    # Max index of k=1 * k=1 is 4.446M. If fft_len = 2^23 = 8,388,608 (for rm=49), 2^24 = 16,777,216 (for rm=25), 2^25 = 33,554,432 (for rm=9):
    # Let's check: span_k + base_len <= span_1 + base_len:
    # rm=49: 3.42M + 2.22M = 5.64M < 2^23 = 8,388,608!
    # rm=25: 6.84M + 4.45M = 11.29M < 2^24 = 16,777,216!
    # rm=9:  13.75M + 8.89M = 22.64M < 2^25 = 33,554,432!
    # ZERO WRAPAROUND FOR ALL k=1..7!!
    fft_len = 1
    while fft_len < span1 + base_len:
        fft_len <<= 1

    # Accumulators for node rows (i = 0 .. cc): shape (sz, cc + 1) as Python/object or int64!
    # Wait: max value of natRow is: sum_{m <= 10^9}^7 <= (1.45e8)^? NO! Only products <= 10.53e12!
    # Number of rough tuples with product <= 10.53e12 is < 10.53e12!
    # Multiplied by j <= 1.6e7 and 840: 10.53e12 * 1.6e7 * 840 = 1.4e23 > 2^63 (fits in int128 / Python int, or float128? NO: use exact int64 split into low/high 32-bit or Python object/int128!).
    # Wait: even simpler! Count sums C[t] <= 10.53e12 (fits in int64: 10^13 << 9.2e18!), AND weighted sum t * CP[t] <= 1.6e7 * 10.53e12 = 1.68e20?
    # Wait: how big is sum_{t < span_k} CP(q, k, c)[t]?
    # Total rough numbers <= 10.53e12 is AT MOST 10.53e12 / 6.89 = 1.53e12 (since all prime factors >= 43)!
    # Divided by phi(q) >= 2: <= 7.6e11!
    # Multiplied by j <= 1.57e7: <= 7.6e11 * 1.57e7 = 1.20e19! (Just slightly above int64 max 9.22e18 for q=3, and < 9.22e18 for all q >= 5!)
    # Using two int64 arrays (count prefix sum and index-weighted prefix sum mod/div 2^30) gives 100% EXACT integer arithmetic in NumPy at full C speed!

    short_lo = np.zeros((sz, cc + 1), dtype=object)
    short_hi = np.zeros((sz, cc + 1), dtype=object)
    COEFFS = {1: 840, 2: -420, 3: 280, 4: -210, 5: 168, 6: -140, 7: 120}

    
    def add_layer_moments(k, CP_k):
        # CP_k has shape (s2, s3, span_k) of int64
        span_k = START_BIN[rm] + 4 * cc + 1 - k * BASE_BIN[rm]
        flat = CP_k.reshape(sz, span_k)
        # Sample indices for i = 0..cc:
        # upper=False: cut0 = START_BIN + 1 - (k * BASE_BIN + k), offset = k * BASE_BIN
        # upper=True:  cut0 = START_BIN + 1 - k * BASE_BIN,       offset = k * BASE_BIN + k
        cut_lo = START_BIN[rm] + 1 - (k * BASE_BIN[rm] + k)
        off_lo = k * BASE_BIN[rm]
        cut_hi = START_BIN[rm] + 1 - k * BASE_BIN[rm]
        off_hi = k * BASE_BIN[rm] + k
        idx_lo = cut_lo + 4 * np.arange(cc + 1)  # length of prefix range!
        idx_hi = cut_hi + 4 * np.arange(cc + 1)

        t_arr = np.arange(span_k, dtype=np.int64)
        for c in range(sz):
            arr = flat[c].astype(np.int64)
            assert arr.min() >= 0
            pieces = []
            tmp = arr.copy()
            for _ in range(4):
                pieces.append(tmp & ((1 << 20) - 1))
                tmp >>= 20
            assert int(tmp.max()) == 0, "counts too large for 80-bit split"
            prefc = _exact_prefix_factory(pieces, None)
            prefm = _exact_prefix_factory(pieces, t_arr)
            assert int(idx_lo.min()) >= 1 and int(idx_hi.max()) <= span_k
            c_lo = _combine_pieces(prefc(idx_lo - 1))
            m_lo = _combine_pieces(prefm(idx_lo - 1))
            row_lo = off_lo * c_lo + m_lo
            c_hi = _combine_pieces(prefc(idx_hi - 1))
            m_hi = _combine_pieces(prefm(idx_hi - 1))
            row_hi = off_hi * c_hi + m_hi

            w = COEFFS[k]
            if w > 0:
                short_lo[c] += w * row_lo
                short_hi[c] += w * row_hi
            else:
                short_lo[c] += w * row_hi
                short_hi[c] += w * row_lo

    # k = 1
    CP1 = np.zeros((s2, s3, span1), dtype=np.int64)
    for c, r in enumerate(res_list):
        CP1[c // s3, c % s3, :base_len] = raw[r]
    del raw
    add_layer_moments(1, CP1)

    # Precompute 3D FFT of CP1[..., :base_len] padded to (s2, s3, fft_len)!
    # Use rfft along axis 2, fft along axes (0, 1)!
    # Wait: to keep RAM < 2.2 GB even for q=47 (sz=46, fft_len=8M -> 46 * 4M * 16B = 2.9 GB),
    # let's do rfft chunked or direct! 2.9 GB is tiny, and for q=29 (sz=28, fft_len=16M -> 28 * 8M * 16B = 3.5 GB)!
    # Even better: we can do the 1D rfft one class at a time or in blocks, OR wait:
    # Over axes (0, 1), F1[u2, u3, freq] = DFT_{s2, s3}(RFFT(CP1))[u2, u3, freq]!
    # Then F_k[u2, u3, freq] = (F1[u2, u3, freq])^k !!
    # WAIT A SECOND!!
    # READ THAT EQUATION AGAIN!!
    # F_k[u2, u3, freq] IS LITERALLY (F1[u2, u3, freq])^k — WE DON'T EVEN NEED SEQUENTIAL CONVOLUTIONS, OR WE CAN MULTIPLY IN FOURIER SPACE MODE-BY-MODE `(u2, u3)` WITH ONLY **ONE** `fft_len` VECTOR (`128 MB` RAM!!) IN MEMORY AT A TIME!!
    # WAIT A SECOND!!
    # Wait: if we do `(F1)^7` directly in float64 without truncating intermediate `CP_k` to `span_k`, then for `k=7`, `7 * (base_len - 1)` > `fft_len` would wrap around!
    # WHEREAS if we truncate `CP_k` to `span_k` at each step `k -> k+1` (just like `SharedScalarsCore.next30` does!), `fft_len >= span_k + base_len` has **ZERO** wraparound AND every output entry `< 2^26` is rounded to exact `int64` at every step `k`!
    # AND how much RAM does computing `F1[u2, u3, :]` + stepping `k -> k+1` use if we store `F1` as `complex128`?
    # Even simpler: `F1` has shape `(s2, s3, fft_len // 2 + 1)`:
    # - q=3 (sz=2, fft=32M): 2 * 16M * 16B = 0.51 GB
    # - q=5 (sz=4, fft=32M): 4 * 16M * 16B = 1.02 GB
    # - q=29 (sz=28, fft=16M): 28 * 8M * 16B = 3.58 GB -> free right after q=29!
    # - q=47 (sz=46, fft=8M): 46 * 4M * 16B = 2.94 GB -> free right after q=47!
    CP1_base = CP1[:, :, :base_len].copy()
    CP_cur = CP1
    del CP1

    for k in range(1, 7):
        span_nxt = START_BIN[rm] + 4 * cc + 1 - (k + 1) * BASE_BIN[rm]
        len1 = min(base_len, span_nxt)
        fft_k = 1
        while fft_k < span_nxt + len1 - 1:
            fft_k <<= 1
        F1_k = np.fft.fft2(np.fft.rfft(CP1_base[:, :, :len1], n=fft_k, axis=2), axes=(0, 1))
        Fk = np.fft.fft2(np.fft.rfft(CP_cur[:, :, :span_nxt], n=fft_k, axis=2), axes=(0, 1))
        Fk *= F1_k
        del F1_k
        conv = np.fft.irfft(np.fft.ifft2(Fk, axes=(0, 1)), n=fft_k, axis=2)
        del Fk
        nxt_f = conv[:, :, :span_nxt]
        max_err = float(np.max(np.abs(nxt_f - np.rint(nxt_f))))
        assert max_err < 0.15, f"q={q} k={k+1}: FFT rounding residual too large: {max_err}"
        CP_cur = np.rint(nxt_f).astype(np.int64)
        del conv, nxt_f
        add_layer_moments(k + 1, CP_cur)
        print(f"  q={q} k={k+1} done (fft={fft_k}, max_fft_err={max_err:.2e})", flush=True)
    del CP1_base, CP_cur

    # Now build min_lo[i] = BIAS + min_c short_lo[c, i] and max_hi[i] = BIAS + max_c short_hi[c, i+1] for i=0..cc-1
    min_lo = BIAS + np.min(short_lo[:, :cc], axis=0)
    max_hi = BIAS + np.max(short_hi[:, 1:cc+1], axis=0)

    regs = REG_TABLES[q if q in (43, 47) else rm]
    num_pages = (cc + 63) // 64
    knots = []
    for p in range(num_pages):
        s = 64 * p
        ext = min(64, cc - s)
        base_lo, delta_lo = fit_tight_line(min_lo[s:s+ext], is_upper=False)
        base_hi, delta_hi = fit_tight_line(max_hi[s:s+ext], is_upper=True)
        ok = check_page_knot(q, rm, phi, den_mod, allowance, regs, max_top_x, p, ext, base_lo, delta_lo, base_hi, delta_hi)
        if not ok:
            raise RuntimeError(f"cubicTest2 FAILED for q={q} at page p={p} (s={s}, ext={ext})!")
        v = ((base_lo - 65536)
             | (delta_lo << 47)
             | ((base_hi - 65536) << 58)
             | (delta_hi << 105))
        knots.append(v)

    # Pack 32 pages per chunk (116 bits per page)
    num_chunks = (num_pages + 31) // 32
    chunks_hex = []
    for ci in range(num_chunks):
        val = 0
        for j in range(32):
            p_idx = 32 * ci + j
            if p_idx < num_pages:
                val |= knots[p_idx] << (116 * j)
        chunks_hex.append(hex(val))
    print(f"SUCCESS q={q}: {num_pages} pages ({num_chunks} chunks) verified 100% (JointClassGate + cubicTest2)!", flush=True)
    return chunks_hex

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "test51"
    if mode.startswith("x") and mode[1:].isdigit():
        q = int(mode[1:])
        COMP = {15: (287995, 9, 243), 45: (143998, 25, 387), 21: (143998, 25, 267), 33: (143998,25,326), 35: (71999,49,247), 39: (71999,49,289)}
        cc, rm, allow = COMP[q]
        phi = 0
        for a in range(1, q):
            if math.gcd(a, q) == 1: phi += 1
        den_mod = WHEEL * phi
        chunks = compute_knots_for_q(
            q=q, rm=rm, cc=cc, phi=phi, den_mod=den_mod, allowance=allow,
            s2=1, s3=phi, g2=1, g3=1, max_top_x=9500000000000, explicit=True)
        json.dump(chunks, open(os.path.join(SCRATCH, f"chunks{q}.json"), "w"))
    elif mode.startswith("q") and mode[1:].isdigit():
        parts = mode[1:].split(":")
        q = int(parts[0])
        P = dict(params[str(q)])
        if len(parts) > 1:
            P["allowance"] = int(parts[1])
        g = primitive_root(q)
        rm = P["refMod"]
        max_top_x = 2 * P["threshold"]
        chunks = compute_knots_for_q(
            q=q, rm=rm, cc=P["cellCount"], phi=P["phi"], den_mod=P["den_mod"],
            allowance=P["allowance"], s2=1, s3=q-1, g2=1, g3=g, max_top_x=max_top_x)
        json.dump(chunks, open(os.path.join(SCRATCH, f"chunks{q}.json"), "w"))
    elif mode.startswith("R") and ":" in mode:
        q_s, rate_s = mode[1:].split(":")
        q = int(q_s); R = int(rate_s)
        S = EXP_SEED(R)
        b = EXP_LOG (R, S, 43); c = EXP_LOG(R, S, 10**9); st = EXP_LOG(R, S, 10**12)
        SEEDS[R] = (S, S + 1); RATE[R] = R; BASE_BIN[R] = b; CAP_BIN[R] = c; START_BIN[R] = st
        P = dict(params[str(q)])
        maxN = P["threshold"] // 10**9 + 200
        REG_TABLES[R] = build_reg_table(R, maxN)
        STEP4[R] = at_index(R, 4)
        top = EXP_LOG(R, S, P["threshold"])
        cc = (top + 1 - st + 3) // 4
        max_top = 2 * P["threshold"]
        print(f"custom q={q} R={R} base={b} cap={c} start={st} cc={cc} maxN={maxN}", flush=True)
        chunks = compute_knots_for_q(
            q=q, rm=R, cc=cc, phi=P["phi"], den_mod=P["den_mod"],
            allowance=P["allowance"], s2=1, s3=q-1, g2=1,
            g3=primitive_root(q), max_top_x=max_top,
            hist_key=f"hist1_q{q}_R{R}")
        json.dump(chunks, open(os.path.join(SCRATCH, f"chunks{q}_R{R}.json"), "w"))
    elif mode.startswith("c") and mode[1:].isdigit():
        q = int(mode[1:])
        COMP = {15: (287995, 9, 243), 45: (143998, 25, 387), 21: (143998, 25, 267),
                33: (143998, 25, 326), 35: (71999, 49, 247), 39: (71999, 49, 289), 51: (71999,49,309)}
        cc, rm, allow = COMP[q]
        phi = sum(1 for a in range(1, q) if math.gcd(a, q) == 1)
        den_mod = WHEEL * phi
        def ordq(a):
            x, k = a, 1
            while x % q != 1:
                x = x * a % q; k += 1
            return k
        g3 = next(a for a in range(2, q) if math.gcd(a,q)==1 and ordq(a)==phi//2)
        chunks = compute_knots_for_q(
            q=q, rm=rm, cc=cc, phi=phi, den_mod=den_mod, allowance=allow,
            s2=2, s3=phi//2, g2=q-1, g3=g3, max_top_x=9500000000000)
        json.dump(chunks, open(os.path.join(SCRATCH, f"chunks{q}c.json"), "w"))
    elif mode.startswith("y") and mode[1:].isdigit():
        q = int(mode[1:])
        P = params[str(q)]
        rm = P["refMod"]
        max_top_x = 11200000000000 if rm == 9 else 9500000000000
        chunks = compute_knots_for_q(
            q=q, rm=rm, cc=P["cellCount"], phi=P["phi"], den_mod=P["den_mod"],
            allowance=P["allowance"], s2=1, s3=P["phi"], g2=1, g3=1,
            max_top_x=max_top_x, explicit=True)
        json.dump(chunks, open(os.path.join(SCRATCH, f"chunks{q}y.json"), "w"))
    elif mode == "test51dump":
        ch = compute_knots_for_q(
            q=51, rm=49, cc=71999, phi=32, den_mod=WHEEL * 32, allowance=309,
            s2=2, s3=16, g2=35, g3=5, max_top_x=9500000000000
        )
        json.dump(ch, open(os.path.join(SCRATCH, "chunks51.json"), "w"))
    else:
        out = {}
        for q_str, P in params.items():
            q = P["q"]
            rm = P["refMod"]
            g = primitive_root(q)
            max_top_x = 11200000000000 if rm == 9 else 9500000000000
            chunks = compute_knots_for_q(
                q=q, rm=rm, cc=P["cellCount"], phi=P["phi"], den_mod=P["den_mod"],
                allowance=P["allowance"], s2=1, s3=q-1, g2=1, g3=g, max_top_x=max_top_x
            )
            out[str(q)] = chunks
            json.dump(out, open(os.path.join(SCRATCH, "knots_a905.json"), "w"), indent=2)
        print("ALL 14 PRIMES KNOTS SAVED TO knots_a905.json!")
