"""Track CN. Evidence only.  shape.py dist | shape.py step seconds seed
dist: along orbits, with k the width: W = osc over theta of [log f - k cos] / 2 (best Wilson weight of the same width, free constant),
  H = the same against the heat kernel of the same width, S = the same against the orbit from Wilson 24 at the same width (that orbit is
  brought to width k by one last step with a tuned power).  Wall = theta where f/f(1) < 1e-12 is left out; none is for k < 5.
  cost = H * plaq(L), plaq(L) = 6 (2 * 8 + 16) L^4, the trivial bound on the change of the defect D (sup norm per plaquette).
step: criterion fixed before running: the two-sided cone 0 <= -v''/v' <= g is NOT kept by the full step f -> (f^4)^{*4} if some member with
  piecewise constant h in {0,1} misses a bound by more than 1e-6 at N = 160 and again at N = 320.
"""
import sys, time, orbit as o
from gmpy2 import mpfr, log, exp
if sys.argv[1] == 'dist':
    W = lambda b: [exp(b*x) for x in o.xs]
    def width(c): O = o.ev(c, o.T1); return O[1]/O[0]
    def vals(c): return [log(o.ev(c, t)[0]) for t in o.T]
    def heatw(k):
        a, b = mpfr('0.01'), mpfr(60)
        for _ in range(60):
            m = (a*b)**0.5
            if width(o.heat(m)) > k: a = m
            else: b = m
        return vals(o.heat(a))
    def osc(u, v, top):
        d = [a-b for a, b in zip(u, v) if a-top > -27.6]; return float((max(d)-min(d))/2)
    ref = []; c = o.coef(W(24))
    for n in range(100):
        w = [o.ev(c, t)[0] for t in o.T]; k = width(c); ref.append((k, w))
        if k < 0.01: break
        c = o.step(w, 4, 4)
    def refat(k):
        w = [r for r in ref if r[0] > k][-1][1] if ref[0][0] > k else ref[0][1]; a, b = mpfr(0), mpfr(8)
        for _ in range(45):
            m = (a+b)/2
            if width(o.step(w, m, 4)) > k: b = m
            else: a = m
        return vals(o.step(w, a, 4))
    for name, w0 in [("wilson 8", W(8)), ("wilson 5", W(5)), ("heat 1/8", [o.ev(o.heat(mpfr(1)/8), t)[0] for t in o.T]), ("4x+2x^2", [exp(4*x+2*x*x) for x in o.xs])]:
        c = o.coef(w0); print(name)
        for n in range(45):
            v = vals(c); k = width(c); top = log(o.ev(c, o.T1)[0])
            if n in (1, 2, 3, 5, 8, 12, 16, 20) or k < 1.6:
                H = osc(v, heatw(k), top); wl = osc(v, [k*x for x in o.xs], top)
                print(f"  n {n:2d} k {float(k):7.4f} W {wl:.2e} W/k^2 {wl/float(k)**2:.3f} H {H:.2e} H/k^2 {H/float(k)**2:.4f} S {osc(v, refat(k), top):.1e} cost L=8 {H*6*32*8**4:.1e}", flush=True)
            if k < 0.01: break
            c = o.step([exp(a) for a in v], 4, 4)
else:
    sec, seed = sys.argv[2], sys.argv[3]; sys.argv = ['x', 'both', '0', seed]
    import closed as q
    def full(p): return o.data(o.step(q.member(*p), 4, 4))
    t0 = time.time(); n = 0; sus = []; A = R = None
    while time.time()-t0 < float(sec):
        p = q.draw(); d = full(p); n += 1; a, r = float(d['A']), float(d['R'])
        if A is None or a < A[0]: A = (a, float(d['k']), p)
        if R is None or r > R[0]: R = (r, float(d['k']), p)
        if q.bad(d): sus.append((max(-a, r-1), p))
    print("full step: cases", n, "failures", len(sus), "\n min A (value, width after)", A, "\n max R", R)
    if sus:
        q.setup(320); sus.sort(key=lambda s: -s[0])
        for s in sus[:4]:
            d = full(s[1]); print("  recheck A %.3e R-1 %.3e k %.4f still bad %s" % (float(d['A']), float(d['R'])-1, float(d['k']), q.bad(d)), s)
