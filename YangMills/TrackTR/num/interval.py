#!/usr/bin/env python3
"""Certified statements for whole intervals of couplings from the FULL lines of tr.rs. Usage: interval.py out1.txt out2.txt ...
ln Z(beta) is convex (exp(beta S) against a positive measure; for the decimated weight: the decorated lattice at 2 beta).
Upper bound between grid points: chord of the upper ends. Lower bound: the chord of a neighbouring cell, extended.
D = 2 ln Z(Lx2L) - ln Z(2Lx2L). All bounds are piecewise linear, so extrema are at grid points or crossings."""
import sys
P = {}
for f in sys.argv[1:]:
    for l in open(f):
        w = l.split()
        if w and w[0] == "FULL": P.setdefault((w[1], w[2], int(w[4])), {})[float(w[3])] = tuple(map(float, w[5:9]))
def bounds(pts, i, col):
    """on the cell [b_i, b_(i+1)]: (upper chord), [lower lines]; a line is (value at left end, value at right end). col: 0 for Lx2L, 2 for 2Lx2L"""
    b = sorted(pts); lo = lambda j: pts[b[j]][col]; up = lambda j: pts[b[j]][col + 1]
    low = []
    if i > 0:
        h, k = b[i] - b[i - 1], b[i + 1] - b[i]
        low.append((lo(i), lo(i) + k / h * (lo(i) - up(i - 1))))      # beta > b_i: slope >= that of the previous cell
    if i + 2 < len(b):
        h, k = b[i + 2] - b[i + 1], b[i + 1] - b[i]
        low.append((lo(i + 1) - k / h * (up(i + 2) - lo(i + 1)), lo(i + 1)))
    return (up(i), up(i + 1)), low
def extreme(lines, sign):
    """sign=+1: max over the cell of the min of the lines; sign=-1: min of the max"""
    xs = [0.0, 1.0]
    for a in lines:
        for c in lines:
            d = (a[1] - a[0]) - (c[1] - c[0])
            if d: 
                x = (c[0] - a[0]) / d
                if 0 < x < 1: xs.append(x)
    v = [(min if sign > 0 else max)(l[0] + x * (l[1] - l[0]) for l in lines) for x in xs]
    return max(v) if sign > 0 else min(v)
def D(pts, i, sign):
    (u2, low2), (u4, low4) = bounds(pts, i, 0), bounds(pts, i, 2)
    if sign > 0: return extreme([(2 * u2[0] - l[0], 2 * u2[1] - l[1]) for l in low4], +1)
    return extreme([(2 * l[0] - u4[0], 2 * l[1] - u4[1]) for l in low2], -1)
for k in sorted(P):
    pts = P[k]; b = sorted(pts)
    print(k, "grid points: " + "  ".join("%g:[%.3f,%.3f]" % (x, max(0, 2 * pts[x][0] - pts[x][3]), 2 * pts[x][1] - pts[x][2]) for x in b))
    if len(b) < 3: continue
    for i in range(len(b) - 1): print("   beta in [%g, %g]: %.4f <= D <= %.4f" % (b[i], b[i + 1], max(0, D(pts, i, -1)), D(pts, i, 1)))
f, g = P.get(("O4", "w", 8), {}), P.get(("O4", "m", 4), {})
bf, bg = sorted(f), sorted(g)
print("step D(f,8) <= D(g,4), f = Wilson weight at beta, g its decimation; common cells:")
for i in range(len(bf) - 1):
    if bf[i] in g and bf[i + 1] in g:
        a, c = D(f, i, 1), D(g, bg.index(bf[i]), -1)
        print("   beta in [%g, %g]: D(f,8) <= %.4f, D(g,4) >= %.4f  %s" % (bf[i], bf[i + 1], a, c, "CERTIFIED" if a < c else "no"))
