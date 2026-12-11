import json, math

path = "/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/params_4965.json"
params = json.load(open(path))

# Mesh constants from Task0ad539/Mesh.lean:
RATE = {9: 524288, 25: 262144, 49: 131072}
START_BIN = {9: 14486607, 25: 7243303, 49: 3621651}

new_ref = {8: 25, 13: 49, 17: 49, 23: 25, 29: 25}
for q, rm in new_ref.items():
    p = params[str(q)]
    p["refMod"] = rm
    R = RATE[rm]
    sb = START_BIN[rm]
    th = p["threshold"]
    # logBin R n = floor(R * log n)
    tb = int(math.floor(R * math.log(th)))
    # Verify exact boundary: exp(tb / R) <= th < exp((tb+1) / R)
    while math.exp((tb + 1) / R) <= th:
        tb += 1
    while math.exp(tb / R) > th:
        tb -= 1
    # cellCount: startBin + 4 * cellCount >= topBin + 1 (actually node(cellCount) >= threshold => nodeBin >= topBin + 1)
    # Check existing pattern from params:
    cc = (tb - sb + 4) // 4
    while sb + 4 * cc < tb + 1:
        cc += 1
    p["topBin"] = tb
    p["cellCount"] = cc
    print(f"Updated q={q:2d}: refMod={rm:2d}, topBin={tb}, cellCount={cc}, thresh={th}")

with open(path, "w") as f:
    json.dump(params, f, indent=2)

# Verify all 16 moduli
print("\nAll 16 moduli:")
for k, p in params.items():
    q = p["q"]
    rm = p["refMod"]
    print(f"q={q:2d} refMod={rm:2d} thresh={p['threshold']/1e12:5.2f}e12 topBin={p['topBin']:8d} cellCount={p['cellCount']:6d} allow={p['allowance']:3d}")
