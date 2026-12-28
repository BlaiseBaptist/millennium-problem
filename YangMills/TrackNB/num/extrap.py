#!/usr/bin/env python3
"""s(N) at b = 3, n = 19 -> N = infinity, linear in 1/N^p. Input: lines of gs.py on stdin. Statistical errors only."""
import sys, re, math
D = {}
for l in sys.stdin:
    m = re.match(r"\s*3 19\s+(\d+)\s+\d+\s+([\d.]+)\s+(\S+?)\(([\d.]+)\)\s+(\S+?)\(([\d.]+)\)", l)
    if m: D[float(m[2]), int(m[1])] = [(float(m[3]), float(m[4])), (float(m[5]), float(m[6]))]
for p in (2, 1):
    for c in sorted({k[0] for k in D}):
        o = []
        for q in (0, 1):
            pt = [(N**-p, *D[c, N][q]) for (cc, N) in sorted(D) if cc == c]
            w = [1/e**2 for _, _, e in pt]; S = sum(w); X = sum(a*x for a, (x, _, _) in zip(w, pt))/S; Y = sum(a*y for a, (_, y, _) in zip(w, pt))/S
            V = sum(a*(x-X)**2 for a, (x, _, _) in zip(w, pt)); B = sum(a*(x-X)*(y-Y) for a, (x, y, _) in zip(w, pt))/V
            o.append("%+.3f(%.3f) chi2 %.1f" % (Y-B*X, math.sqrt(1/S+X*X/V), sum(a*(y-Y-B*(x-X))**2 for a, (x, y, _) in zip(w, pt))))
        print(f"1/N^{p}  c {c:.2f}   plaquette {o[0]}   clover {o[1]}")
