"""Track CP. Usage: python3 analyse.py tv.csv. See docs/tracks/CP.md, sections 1 to 3."""
import sys
from math import erf, exp, isqrt, log, sqrt
from collections import defaultdict
SIGMA = {2.2: .47, 2.3: .369, 2.4: .266, 2.5: .188}  # a sqrt(sigma), from memory
data = defaultdict(lambda: defaultdict(list))
for row in open(sys.argv[1]):
    _, g, b, D, n, rough, seed, i, kind, q, s2, raw, tv = row.strip().split(',')
    data[g, float(b), int(D), int(n), rough][int(kind), int(q)].append((float(s2), float(tv)))
M = 60
r3 = defaultdict(int)  # lateral vectors in Z^3 by squared length
for x in range(-M, M+1):
    for y in range(-M, M+1):
        for z in range(-M, M+1):
            t = x*x+y*y+z*z
            if t < M*M: r3[t] += 1
N = defaultdict(int)  # cells of the half space by squared distance from y
for x in range(1, M):
    for t, c in r3.items():
        if x*x+t < M*M: N[x*x+t] += c
a_of = lambda s2: erf(sqrt(max(s2, 0)/8))
def mean(v): m = sum(v)/len(v); return m, sqrt(sum((x-m)**2 for x in v)/max(1, len(v)-1)/len(v))
def one(d, kind):
    qs = sorted(q for k, q in d if k == kind); s = {q: mean([x for x, _ in d[kind, q]]) for q in qs}; tv = {q: mean([x for _, x in d[kind, q]])[0] for q in qs}
    low = {q: mean([a_of(x) for x, _ in d[kind, q]])[0] for q in qs}
    pts = [(sqrt(q), log(s[q][0]), s[q][1]/s[q][0]) for q in qs if q >= 2 and s[q][0] > 2*s[q][1]]
    fit = None
    if len(pts) >= 2:  # ln s2 = c - 2 d/xi, weights capped at 10%
        w = [1/max(e, .1)**2 for *_, e in pts]; W = sum(w); X = sum(p*x for p, (x, _, _) in zip(w, pts))/W; Y = sum(p*y for p, (_, y, _) in zip(w, pts))/W
        S = sum(p*(x-X)**2 for p, (x, _, _) in zip(w, pts)); k = -sum(p*(x-X)*(y-Y) for p, (x, y, _) in zip(w, pts))/S
        chi2 = sum(p*(y-Y+k*(x-X))**2 for p, (x, y, _) in zip(w, pts)); fit = (k, Y+k*X, sqrt(1/S), chi2, len(pts)-2)
    f = lambda x: a_of(exp(fit[1]-fit[0]*x))
    a = {}
    for q in qs:
        up = min(a_of(s[q][0]+s[q][1]), tv[q]) if s[q][0] > 2*s[q][1] or not fit else min(f(sqrt(q)), tv[q]); a[q] = min([up]+[a[p] for p in a])
    body = sum(c*a[max(q for q in qs if q < t)] for t, c in N.items() if t <= qs[-1]+1)
    tail = sum(c*f(sqrt(t-1)) for t, c in N.items() if t > qs[-1]+1) if fit and fit[0] > .05 else float('inf')
    return s, a, fit, body, tail, low[0]+low.get(2, 0), len(d[kind, 0])
for key in sorted(data):
    g, b, D, n, rough = key; d = data[key]; tot = 0; lo = 0
    print(f'\n{g} beta={b} D={D} n={n} {rough}')
    for kind in (0, 1):
        if (kind, 0) not in d: continue
        s, a, fit, body, tail, low, np = one(d, kind); tot += body+tail; lo += low
        print(' ', ['below', 'above'][kind], f'pairs={np}', ' '.join(f'q{q}:{s[q][0]:.4g}({s[q][1]:.2g})->{a[q]:.3f}' for q in s))
        if fit: print(f'    xi_a={2/fit[0]:.2f} (rate of s2 {fit[0]:.2f}+-{fit[2]:.2f}, chi2/dof {fit[3]:.1f}/{fit[4]}) chi_up={body:.1f}+tail {tail:.1f} chi_low={low:.2f}')
        else: print('    no fit', f'body={body:.1f} chi_low={low:.2f}')
    print(f'  n*_up={4*tot:.0f} n*_low={4*lo:.1f}', f'n*_up D a sqrt(sigma)={4*tot*D*SIGMA[b]:.0f}' if b in SIGMA and g == 'su2' else '')
