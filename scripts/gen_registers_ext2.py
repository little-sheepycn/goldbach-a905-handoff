import math, sys

F = 281474976710656
SCALE = 1 << 160
wheel_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
wheel = 1
for p in wheel_primes:
    wheel *= p

def mu(n):
    c, d, t = 0, 2, n
    while d * d <= t:
        if t % d == 0:
            t //= d
            if t % d == 0: return 0
            c += 1
        d += 1
    if t > 1: c += 1
    return -1 if c % 2 else 1

def moeb(d):
    return 0 if math.gcd(d, wheel) != 1 else mu(d)

def pair_mul(a, b):
    return ((a[0] * b[0]) // SCALE, (a[1] * b[1] + SCALE - 1) // SCALE)

def at_index(S, j):
    res = (SCALE, SCALE); b = (S, S + 1); e = j
    while e > 0:
        if e & 1: res = pair_mul(res, b)
        b = pair_mul(b, b); e >>= 1
    return res

def upv(v): return (v + SCALE - 1) // SCALE

def exact_logbin(S, R, n):
    j = int(math.floor(R * math.log(n)))
    while upv(at_index(S, j + 1)[0]) <= n: j += 1
    while upv(at_index(S, j)[0]) > n: j -= 1
    return j

def tdiv(a, b):
    assert b > 0
    return a // b

def update(reg, m, j, d):
    il, iu, mass, ll, lu, nz = reg
    rlo, rhi = tdiv(F * m, d), -tdiv(-F * m, d)
    blo, bhi = (m * j, m * (j + 1)) if m >= 0 else (m * (j + 1), m * j)
    return (il + rlo, iu + rhi, mass + m, ll + blo, lu + bhi, nz + (0 if m == 0 else 1))

def compute_regs(S, R, maxN):
    reg = (0, 0, 0, 0, 0, 0)
    regs = [reg]; logs = {}
    for d in range(1, maxN + 1):
        m = moeb(d)
        if m != 0:
            j = exact_logbin(S, R, d)
            logs[d] = j
            reg = update(reg, m, j, d)
        regs.append(reg)
    return regs, logs

def emit_reg(t): return "⟨%d, %d, %d, %d, %d, %d⟩" % t

def bif(entries, var="n"):
    if len(entries) == 1: return emit_reg(entries[0][1])
    mid = len(entries) // 2
    return f"(bif Nat.blt {var} {entries[mid][0]} then {bif(entries[:mid], var)} else {bif(entries[mid:], var)})"

def steps(regs, start, end):
    out = [(start, regs[start])]
    for d in range(start + 1, end + 1):
        if regs[d] != regs[d - 1]: out.append((d, regs[d]))
    return out

HEADER = open(__file__.replace("gen_registers_ext2.py", "registers_ext_header.lean")).read()

def gen(S, S_expr, R_expr, unit_expr, maxN, name, path):
    regs, logs = compute_regs(S, int(R_expr), maxN)
    ent = steps(regs, 0, maxN)
    L = [HEADER]
    L.append(f"private def ext{name} (n : ℕ) : Reg :=")
    L.append("  " + bif(ent))
    L.append("")
    L.append(f"private def logs{name} : ℕ → ℕ")
    for d in range(1, maxN + 1):
        if d in logs: L.append(f"  | {d} => {logs[d]}")
    L.append("  | _ => 0")
    L.append("")
    bs = 200
    nb = (maxN + bs - 1) // bs
    L.append("set_option maxHeartbeats 0 in")
    L.append(f"private theorem v{name} : ValidR {S_expr} ext{name} logs{name} 0 {maxN} := by")
    for i in range(nb):
        s = i * bs; n = min(bs, maxN - s)
        L.append(f"  have b{i} : ValidR {S_expr} ext{name} logs{name} {s} {n} := batchR_ok (by decide +kernel)")
    expr = "b0"
    for i in range(1, nb): expr = f"appendR ({expr}) b{i}"
    L.append(f"  exact {expr}")
    L.append("")
    L.append(f"def table{name} : TableR {R_expr} {maxN} :=")
    L.append(f"  ofValid (S := {S_expr}) {unit_expr} ext{name} logs{name} (by decide) v{name}")
    L.append("")
    L.append("end SmallModAP.RegistersExt")
    text = "\n".join(L) + "\n"
    open(path, "w").write(text)
    print(f"wrote {path}: {len(text)} bytes, {len(ent)} change points, R={R_expr}, maxN={maxN}")

def gen_multi(cfgs, path):
    L = [HEADER]
    for (S, S_expr, R_expr, unit_expr, maxN, name) in cfgs:
        regs, logs = compute_regs(S, int(R_expr), maxN)
        ent = steps(regs, 0, maxN)
        L.append("set_option maxRecDepth 100000 in")
        L.append(f"private def ext{name} (n : ℕ) : Reg :=")
        L.append("  " + bif(ent))
        L.append("")
        L.append("set_option maxRecDepth 100000 in")
        L.append(f"private def logs{name} : ℕ → ℕ")
        for d in range(1, maxN + 1):
            if d in logs: L.append(f"  | {d} => {logs[d]}")
        L.append("  | _ => 0")
        L.append("")
        bs = 200
        nb = (maxN + bs - 1) // bs
        L.append("set_option maxHeartbeats 0 in")
        L.append(f"private theorem v{name} : ValidR {S_expr} ext{name} logs{name} 0 {maxN} := by")
        for i in range(nb):
            st = i * bs; n = min(bs, maxN - st)
            L.append(f"  have b{i} : ValidR {S_expr} ext{name} logs{name} {st} {n} := batchR_ok (by decide +kernel)")
        expr = "b0"
        for i in range(1, nb): expr = f"appendR ({expr}) b{i}"
        L.append(f"  exact {expr}")
        L.append("")
        L.append(f"def table{name} : TableR {R_expr} {maxN} :=")
        L.append(f"  ofValid (S := {S_expr}) {unit_expr} ext{name} logs{name} (by decide) v{name}")
        L.append("")
        print(f"  {name}: {len(ent)} change points, maxN={maxN}")
    L.append("end SmallModAP.RegistersExt")
    text = "\n".join(L) + "\n"
    open(path, "w").write(text)
    print(f"wrote {path}: {len(text)} bytes")

if __name__ == "__main__":
    if sys.argv[1] == "multi":
        S20 = 1461503031128142440576798787045083955581731809442
        S21 = 1461502334229356525811540510844591417150708459476
        gen_multi([(S21, "seed21", "2097152", "unit21", 10531, "21"),
                   (S20, "seed20", "1048576", "unit20", 9531, "20")], sys.argv[2])
    else:
        gen(int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[6], sys.argv[7])
