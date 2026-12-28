#!/usr/bin/env python3
"""Track OS: scale mismatch from step.rs gf output. Usage: mismatch.py scan1.txt scan2.txt ...
s = [ln g(f_(n+1), N) - ln g(f_n, 2N)] / (d ln g / d ln L), slope from g(f_n, 2N) / g(f_n, N).
s > 0: one decimation step coarsens the lattice by more than 2 (against OneStep in the scaling region).
One-loop + two-loop expectation: s = -0.0202 - 0.0605/kappa. Statistical errors only; gP and gC differ by lattice errors."""
import re, sys, math
from collections import defaultdict
D = defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        m = re.match(r"gf d 4 beta 8 n (\d+) N (\d+): plaq", l)
        if m:
            for c, *v in re.findall(r"c ([\d.]+) t2E \S+ gP ([\d.]+)\(([\d.]+)\) gC ([\d.]+)\(([\d.]+)\)", l):
                D[int(m[1]), int(m[2]), float(c)].append(tuple(map(float, v)))
def av(k, i):
    x = D[k]; w = [1/r[i+1]**2 for r in x]
    return sum(a*r[i] for a, r in zip(w, x))/sum(w), 1/math.sqrt(sum(w))
print(" n   2N    c    s(plaquette)      s(clover)")
for (n, M, c) in sorted(D):
    if M % 2 or not D.get((n+1, M//2, c)) or not D.get((n, M//2, c)) or c < 0.25: continue
    out = []
    for i in (0, 2):
        a, b, z = av((n+1, M//2, c), i), av((n, M, c), i), av((n, M//2, c), i)
        sl = math.log(b[0]/z[0])/math.log(2)
        out.append("%+.3f(%.3f)" % (math.log(a[0]/b[0])/sl, math.hypot(a[1]/a[0], b[1]/b[0])/sl))
    print(f"{n:3d} {M:4d} {c:5.2f}   " + "    ".join(out))
