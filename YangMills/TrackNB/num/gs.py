#!/usr/bin/env python3
"""Track NB: s = log(a_(n+1)/(b a_n)) from gf.rs rows.   gs.py <gf.csv>... [-g]  (-g: also print the couplings)
g_n(L; c) = E/E_tree at sqrt(8t) = c L. L* solves g_n(L*) = g_(n+1)(N), interpolating ln g_n by a weighted quadratic in ln L over
the measured L in (0.4 bN, bN]; s = log(L*/(bN)). s > 0 is against the step inequality.
Errors: scatter of the independent chains (8 per job), so autocorrelation is included; propagated by resampling."""
import sys, math, csv
from collections import defaultdict
raw = defaultdict(lambda: defaultdict(list))
for f in [a for a in sys.argv[1:] if a[0] != '-']:
    for r in csv.reader(open(f)):
        k = int(r[0]), float(r[1]), int(r[2]), int(r[3])
        # packed rows (pack.py) hold the mean of a chain, with 'm<configs>' in the cfg column
        raw[k][f, r[4], r[6]] += [[float(x) for x in r[7:]]]*(int(r[5][1:]) if r[5][0] == 'm' else 1)
C = [.2, .25, .3, .35, .4]
S = {}
for k, ch in raw.items():
    m = [[sum(c)/len(v) for c in zip(*v)] + [len(v)] for v in ch.values()]
    n = len(m); w = [r[-1] for r in m]; W = sum(w)
    mu = [sum(a*r[j] for a, r in zip(w, m))/W for j in range(11)]
    er = [math.sqrt(sum((a*(r[j]-mu[j]))**2 for a, r in zip(w, m))*n/(n-1))/W for j in range(11)]
    S[k] = (mu, er, n, W)
if '-g' in sys.argv:
    for k in sorted(S):
        mu, er, n, W = S[k]
        print("b %d beta %g n %d N %2d  chains %d configs %d plaq %.5f(%.5f)" % (*k, n, W, mu[0], er[0]), " ".join("| c %.2f gP %.4f(%.4f) gC %.4f(%.4f)" % (C[i], mu[1+2*i], er[1+2*i], mu[2+2*i], er[2+2*i]) for i in range(5)))
import random
random.seed(1)
def lsq(x, y, w, t): # weighted quadratic through (x, y), x measured from x[-1]; returns x with value t
    X = [[1, a-x[-1], (a-x[-1])**2] for a in x]; k = min(3, len(x))
    A = [[sum(q*r[i]*r[j] for q, r in zip(w, X)) for j in range(k)]+[sum(q*r[i]*b for q, r, b in zip(w, X, y))] for i in range(k)]
    for i in range(k):
        p = max(range(i, k), key=lambda m: abs(A[m][i])); A[i], A[p] = A[p], A[i]
        for m in range(k):
            if m != i:
                f = A[m][i]/A[i][i]; A[m] = [u-f*v for u, v in zip(A[m], A[i])]
    c = [A[i][k]/A[i][i] for i in range(k)]+[0]*(3-k)
    z = min((j*.001 for j in range(-1500, 400)), key=lambda z: abs(c[0]+c[1]*z+c[2]*z*z-t)) # nearest value on a grid, then Newton
    for _ in range(20):
        d = c[1]+2*c[2]*z
        if d < .05: return None
        z -= max(-.1, min(.1, (c[0]+c[1]*z+c[2]*z*z-t)/d))
    return z
print(" b  n   N  bN   c      s(plaquette)      s(clover)     diff P-C  sizes used")
for (b, be, n, N) in sorted(S):
    if (b, be, n-1, b*N) not in S: continue
    Ls = sorted(L for (bb, bx, m, L) in S if (bb, bx, m) == (b, be, n-1) and 0.4*b*N < L <= b*N)
    if len(Ls) < 2: continue
    for i, c in enumerate(C):
        if c < .25: continue
        o = []
        for q in (1+2*i, 2+2*i):
            x = [math.log(L) for L in Ls]; D = [S[b, be, n-1, L] for L in Ls]; T = S[b, be, n, N]
            y = [math.log(d[0][q]) for d in D]; e = [d[1][q]/d[0][q] for d in D]; w = [1/(a*a+.003**2) for a in e] # .003: lattice error of single sizes
            t, et = math.log(T[0][q]), T[1][q]/T[0][q]
            z = lsq(x, y, w, t); B = [lsq(x, [random.gauss(a, f) for a, f in zip(y, e)], w, random.gauss(t, et)) for _ in range(300)]
            B = [a for a in B if a is not None]; m = sum(B)/len(B)
            o.append((z if z is not None else float('nan'), math.sqrt(sum((a-m)**2 for a in B)/len(B))))
        print(f"{b:2d} {n-1:2d}  {N:2d}  {b*N:2d}  {c:.2f}  {o[0][0]:+.3f}({o[0][1]:.3f})   {o[1][0]:+.3f}({o[1][1]:.3f})   {o[0][0]-o[1][0]:+.3f}   {Ls}")
