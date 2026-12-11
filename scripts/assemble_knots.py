#!/usr/bin/env python3
"""Assemble per-prime knot chunks into knots_a905.json (handoff step 1 deliverable).

Chunks are produced on the cloud by compute_knots_a905.py:
  - standard rates:  chunks<q>.json
  - custom rates:    chunks<q>_R<rate>.json
Usage:  python3 assemble_knots.py [--cloud user@host]   (scp from cloud if given)
"""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
RATE_CHOICE = {3: 2**21, 5: 2**20, 7: 2**20, 11: 2**19, 13: 2**19, 17: 2**19}  # section 10
PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def main():
    argv = sys.argv[1:]
    cloud = None
    if "--cloud" in argv:
        cloud = argv[argv.index("--cloud") + 1]
    if cloud:
        files = []
        for q in PRIMES:
            if q in RATE_CHOICE:
                files.append(f"chunks{q}_R{RATE_CHOICE[q]}.json")
            else:
                files.append(f"chunks{q}.json")
        subprocess.run(["scp", "-q", "-i", "/home/ycn/下载/1.pem",
                        *[f"{cloud}:/data/knots/{f}" for f in files], HERE], check=True)
    out = {}
    missing = []
    for q in PRIMES:
        if q in RATE_CHOICE:
            fn = f"chunks{q}_R{RATE_CHOICE[q]}.json"
        else:
            fn = f"chunks{q}.json"
        p = os.path.join(HERE, fn)
        if not os.path.isfile(p):
            missing.append(fn); continue
        out[str(q)] = json.load(open(p))
    if missing:
        print("MISSING:", ", ".join(missing))
    dst = os.path.join(HERE, "knots_a905.json")
    json.dump(out, open(dst, "w"), indent=1)
    print(f"wrote {dst}: {len(out)} primes", ", ".join(f"q{q}:{len(v)}chunks" for q, v in out.items()))

if __name__ == "__main__":
    main()
