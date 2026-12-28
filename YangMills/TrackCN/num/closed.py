"""Track CN: is the two-sided cone closed under ONE convolution f*g with f, g arbitrary members?  Evidence only.
Member: v' = kappa exp(int_x^1 r), r = -v''/v' = h(theta) g(theta), g as in orbit.py, h piecewise constant with values in a set.
  mode I1    : h in {0, 1, 5, 30} (only the lower side I1 is asked)      mode I2 : h in {-5,-1,0,1} (only the upper side I2)
  mode both  : h in {0, 1} (extreme members of the two-sided cone)       mode sym: as both, with g = f
CRITERION, fixed before running: the class is not closed if some case misses its own bound(s) by more than 1e-6 and still does so on the
grid N = 320. Otherwise "no counterexample found".
Usage: closed.py mode seconds seed
"""
import sys, time, random, orbit as o
from gmpy2 import mpfr, exp
mode, sec, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed)
def setup(N):
    o.N = N; pi = o.pi; o.th = [pi*i/N for i in range(1, N)]; o.xs = [o.cos(t) for t in o.th]; o.s2 = [1-x*x for x in o.xs]
    o.T = [o.tab(x) for x in o.xs]; o.T1 = o.tab(mpfr(1)); o.Tm = o.tab(mpfr(-1)); o.UT = list(zip(*[t[0] for t in o.T]))
    o.g = [(1-t*o.cos(t)/o.sin(t))/(t*o.sin(t)) for t in o.th]
def member(k, br, val):      # log v' and v on the nodes; exact integral of g over a theta interval is log(theta/sin)
    F = lambda t: o.log(t/o.sin(t)) if t > 0 else mpfr(0)
    lp = []
    for t in o.th:
        s = mpfr(0); a = mpfr(0)
        for b, h in zip(br+[4.0], val):
            b = min(mpfr(b), t)
            if b > a: s += h*(F(b)-F(a)); a = b
        lp.append(s)
    # v(theta) = -k int_0^theta exp(lp) sin; trapezoid is enough: any v with this shape is a member up to O(1/N^2)
    v = []; acc = mpfr(0); prev = mpfr(0); d = o.pi/o.N
    for t, l in zip(o.th, lp):
        cur = k*exp(l)*o.sin(t); acc += (prev+cur)/2*d; prev = cur; v.append(-acc)
    return [exp(max(y, mpfr(-400))) for y in v]
vals = dict(I1=[0, 1, 5, 30], I2=[-5, -1, 0, 1], both=[0, 1], sym=[0, 1])[mode]
def draw():
    m = rnd.choice([0, 1, 1, 2, 3]); br = sorted(rnd.uniform(0.05, 3.1) for _ in range(m)); val = [rnd.choice(vals) for _ in range(m+1)]
    return (round(10**rnd.uniform(-1.3, 1.3), 4), br, val)
def test(p, q):
    a, b = o.coef(member(*p)), o.coef(member(*q)); return o.data([x*y for x, y in zip(a, b)])
def bad(d): return (mode != 'I2' and d['A'] < -1e-6) or (mode != 'I1' and d['R'] > 1+1e-6)
setup(160); t0 = time.time(); n = 0; wA = wR = None; sus = []
while time.time()-t0 < sec:
    p = draw(); q = p if mode == 'sym' else draw(); d = test(p, q); n += 1
    if wA is None or d['A'] < wA[0]: wA = (float(d['A']), p, q)
    if wR is None or d['R'] > wR[0]: wR = (float(d['R']), p, q)
    if bad(d): sus.append((max(float(-d['A']), float(d['R'])-1), p, q))
print(mode, "cases", n, "failures", len(sus)); print(" min A", wA); print(" max R", wR)
if sus:
    setup(320); sus.sort(key=lambda s: -s[0])
    for s in sus[:3]+sus[len(sus)//2:len(sus)//2+2]:
        d = test(s[1], s[2]); print("  recheck N=320: A %.3e R-1 %.3e k %.3f still bad %s  %s" % (float(d['A']), float(d['R'])-1, float(d['k']), bad(d), s))
