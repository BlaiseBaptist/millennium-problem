# Track GS: does the fitted action F have false maxima? Random hill climbing on the torus from Haar-like starts; compares F at the best point far from 1 with F(1), and with the true log K there (main images only).
import sys, math, random
random.seed(1)
def load(f):
    r = [l.split() for l in open(f)][1:]; return [([int(x) for x in l[:5]], float(l[5])) for l in r]
def F(c, t):
    n = len(t); x, y, u, v = (sum(g(a) for a in t)/n for g in (math.cos, math.sin, lambda a: math.cos(2*a), lambda a: math.sin(2*a))); g = (x, y*y, u, y*v, v*v); return sum(k*math.prod(q**p for q, p in zip(g, e)) for e, k in c)
def logK(t, T):
    n = len(t); p = list(t)
    while max(p)-min(p) > 2*math.pi: i, j = p.index(max(p)), p.index(min(p)); p[i] -= 2*math.pi; p[j] += 2*math.pi
    def term(q): return math.prod((lambda d: 1 if abs(d) < 1e-7 else d/math.sin(d))((q[a]-q[b])/2) for a in range(n) for b in range(a+1, n))*math.exp((e0-sum(x*x for x in q))/(4*T))
    e0 = sum(x*x for x in p); s = term(p)
    for a in range(n):
        for b in range(n):
            if a != b: q = p[:]; q[a] -= 2*math.pi; q[b] += 2*math.pi; s += term(q)
    return (math.log(s) if s > 0 else float('nan'))-e0/(4*T)
for f in sys.argv[1:]:
    c = load(f); s = f.split('/')[-1]; n = int(s.split('_')[0].strip('h')); k = float(s.split('_')[1][:-4]); T = 2/(n*(k+1/3)); one = F(c, [0]*n); k1 = logK([0]*n, T); best = {}
    for r in range(60):
        t = [random.uniform(-math.pi, math.pi) for _ in range(n)]; m = sum(t)/n; t = [a-m for a in t]; cur = F(c, t); st = 0.5
        for i in range(2500):
            a, b = random.sample(range(n), 2); d = random.gauss(0, st); q = t[:]; q[a] += d; q[b] -= d; v = F(c, q)
            if v > cur: t, cur = q, v
            else: st = max(1e-3, st*0.998)
        x = sum(math.cos(a) for a in t)/n
        if x < 0.95: best[round(cur-one, 2)] = (round(x, 3), round(logK(t, T)-k1, 2))
    top = sorted(best.items(), reverse=True)[:3]; print(f"{s}: F at false or side maxima relative to F(1), with (Re tr/N, true log K): {top if top else 'none, every climb ends at 1'}")
