#!/usr/bin/env python3
"""Track BD: D(beta, L) from pairs.csv by integrating 96 L^4 (P_big - P_small), and the pair table.

D(b0) is the leading character expansion 6 (2L)^3 u^{4L} + (L=2 only) 96 u^8, u = I2(b)/I1(b), with 50%
error (Z2, U(1): the integral starts at 0 with D = 0). Trapezoid rule. 'stat' is the propagated
statistical error; 'grid' is the difference from a piecewise-parabolic rule, an estimate of the
discretisation error. Several replicas (last key) are combined with weights 1/error^2.
Usage: analyse.py [group] ...
"""
import collections, csv, math, os, sys
START = {("su2", 2): 1.0, ("su2", 3): 1.2, ("su2", 4): 1.5, ("su2", 6): 1.8, ("su2", 8): 2.0}
here = os.path.dirname(os.path.abspath(__file__))
raw = collections.defaultdict(list)
for r in csv.reader(open(os.path.join(here, "pairs.csv"))):
    raw[(r[0], int(r[1]), float(r[2]), r[3])].append((float(r[5]), max(float(r[6]), float(r[8]))))
def comb(v):
    w = [1 / e ** 2 for _, e in v]
    return sum(m * x for (m, _), x in zip(v, w)) / sum(w), sum(w) ** -0.5
def bessel(n, x):
    return sum((x / 2) ** (2 * k + n) / (math.factorial(k) * math.factorial(k + n)) for k in range(30))
def curve(g, L):
    pts = []
    for b in sorted({k[2] for k in raw if k[0] == g and k[1] == L}):
        if (g, L, b, "big") in raw and (g, L, b, "small") in raw and b >= START.get((g, L), 0):
            (p, e), (q, f) = comb(raw[(g, L, b, "big")]), comb(raw[(g, L, b, "small")])
            c = 96 * L ** 4
            pts.append((b, c * (p - q), c * math.hypot(e, f)))
    if g == "su2":
        if not pts or pts[0][0] != START[(g, L)]:
            return None  # the curve must start where D is known to be negligible
        b = pts[0][0]; u = bessel(2, b) / bessel(1, b)
        d0 = 6 * (2 * L) ** 3 * u ** (4 * L) + (96 * u ** 8 if L == 2 else 0)
    else:
        d0 = 0; pts = [(0.0, 0.0, 0.0)] + pts
    x = [p[0] for p in pts]; y = [p[1] for p in pts]; s = [p[2] for p in pts]
    out = {}; W = [0.0] * len(x); T = P = d0
    for i in range(len(x)):
        if i:
            h = x[i] - x[i - 1]
            W[i - 1] += h / 2; W[i] += h / 2
            T += h * (y[i] + y[i - 1]) / 2
            # parabola correction -h^3 y''/12, y'' from the divided differences at both ends
            dd = []
            for j in (i - 1, i):
                if 0 < j < len(x) - 1:
                    dd.append(2 * ((y[j + 1] - y[j]) / (x[j + 1] - x[j]) - (y[j] - y[j - 1]) / (x[j] - x[j - 1])) / (x[j + 1] - x[j - 1]))
            P += h * (y[i] + y[i - 1]) / 2 - h ** 3 * (sum(dd) / len(dd) if dd else 0) / 12
        out[x[i]] = (T, math.hypot(math.sqrt(sum((w * e) ** 2 for w, e in zip(W, s))), d0 / 2), P - T, y[i], s[i])
    return out
for g in sys.argv[1:] or ["su2"]:
    Ls = sorted({k[1] for k in raw if k[0] == g})
    C = {L: curve(g, L) for L in Ls}
    for L in [L for L in Ls if C[L] is None]:
        print(f"{g} L={L}: incomplete, first coupling missing; not integrated")
        del C[L]; Ls.remove(L)
    for L in Ls:
        print(f"\n{g} L={L}\n  beta      D     stat   grid     dD/db   err")
        for b, (T, s, gr, y, e) in C[L].items():
            print(f"  {b:5.3f} {T:8.3f} {s:6.3f} {gr:6.3f} {y:9.2f} {e:5.2f}")
    for L in Ls:
        if 2 * L in C:
            print(f"\n{g} pair ({L},{2*L})\n  beta   D(L)   +-     D(2L)   +-     Delta   sigma  Delta/sigma")
            for b in C[L]:
                if b in C[2 * L]:
                    a, c = C[L][b], C[2 * L][b]
                    s = math.hypot(a[1], c[1])
                    if s > 0:
                        print(f"  {b:5.3f} {a[0]:7.3f} {a[1]:5.3f} {c[0]:8.3f} {c[1]:5.3f} {a[0]-c[0]:8.3f} {s:6.3f} {(a[0]-c[0])/s:7.1f}")
