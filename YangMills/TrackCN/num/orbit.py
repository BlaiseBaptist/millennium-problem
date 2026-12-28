"""Track CN: orbits of f -> (f^z)^{*B} on class functions of SU(2), B = b^2, in 300-bit arithmetic. Evidence only.
Needs gmpy2. Usage: orbit.py [quick]

x = cos(theta), v = log f as a function of x, kappa = v'(1) = -(log f)''(0) (the width).  c_n = normalized coefficient of the
n-dimensional character, f = sum n c_n chi_n.

CRITERIA, fixed before the first run. For every start and every step n >= 1 (and n = 0 for the start itself):
 I1  log f concave in x:             A = min over x of -v''/v'            holds if A >= 0 (and v' > 0)
 I2  log f convex in theta^2:        R = max over x of (-v''/v') / g(theta), g = (1 - theta cot)/(theta sin); holds if R <= 1
     (the Gaussian exp(-theta^2/2t) has R = 1 exactly, Wilson has R = 0; g(0) = 1/3)
 I3  c_n log-concave in n:           min of 2 log c_n - log c_(n-1) - log c_(n+1)        holds if >= 0
 I4  -log c_n/(n^2-1) nonincreasing: max of the ratio of successive terms minus 1        holds if <= 0  (heat kernel: 0)
 I5  (Delta f)/f nondecreasing in theta (first-order total positivity of the kernel):  min of the derivative in theta
An invariant is a candidate if it holds at every step n >= 1 of every orbit started from Wilson or heat kernel; it is called KEPT if no orbit
of any start has it at step n and loses it at step n+1. One loss kills "kept by the step".
Starts: Wilson 0.5, 2, 8, 24; heat kernel t = 1/8, 1; bad ones: exp(beta x + c x^2), exp(beta((1+x)/2)^p), two-term mixtures.
"""
import sys, gmpy2
from gmpy2 import mpfr, cos, sin, log, exp
gmpy2.get_context().precision = 300
N = 160; pi = gmpy2.const_pi()
th = [pi*i/N for i in range(1, N)]; xs = [cos(t) for t in th]; s2 = [1-x*x for x in xs]
# U_{n-1}(x) and two derivatives, n = 1..N-1
def tab(x):
    U = [mpfr(1), 2*x]; D = [mpfr(0), mpfr(2)]; E = [mpfr(0), mpfr(0)]
    for k in range(2, N-1):
        U.append(2*x*U[-1]-U[-2]); D.append(2*U[k-1]+2*x*D[-1]-D[-2]); E.append(4*D[k-1]+2*x*E[-1]-E[-2])
    return U, D, E
T = [tab(x) for x in xs]; T1 = tab(mpfr(1)); Tm = tab(mpfr(-1))
def dot(a, b): return gmpy2.fsum([p*q for p, q in zip(a, b)])
UT = list(zip(*[t[0] for t in T]))
def coef(w):                       # normalized c_n of the weight w given on the nodes
    ws = [a*b for a, b in zip(w, s2)]
    c = [dot(ws, UT[n-1])/n for n in range(1, N)]
    return [a/c[0] for a in c]
def ev(c, tabs):                   # f, f', f'' in x
    nc = [(i+1)*a for i, a in enumerate(c)]
    return [dot(nc, t) for t in tabs]
def step(w, z, B): return [a**B for a in coef([exp(z*log(y)) for y in w])]
g = [(1-t*cos(t)/sin(t))/(t*sin(t)) for t in th]
def data(c):
    P = [ev(c, t) for t in T]; O = ev(c, T1); M = ev(c, Tm)
    q = lambda p: -(p[2]/p[1]-p[1]/p[0])
    r = [q(p) for p in P]; k = O[1]/O[0]
    r1 = q(O)
    A = min(min(r), r1, q(M)); vp = min(min(p[1]/p[0] for p in P), k, M[1]/M[0])
    Rs = [a/b for a, b in zip(r, g)]; R = max(max(Rs), 3*r1); Rm = min(min(Rs), 3*r1)
    big = [i for i, a in enumerate(c) if a > mpfr(10)**-60]
    lc = [log(c[i]) for i in range(len(big)) if c[i] > 0]
    I3 = min([2*lc[i]-lc[i-1]-lc[i+1] for i in range(1, len(lc)-1)] or [mpfr(9)])
    L = [-lc[i]/((i+1)**2-1) for i in range(1, len(lc))]
    I4 = max([L[i+1]/L[i]-1 for i in range(len(L)-1)] or [mpfr(-9)])
    lap = [((1-x*x)*p[2]-3*x*p[1])/p[0] for x, p in zip(xs, P)]
    I5 = min(b-a for a, b in zip(lap, lap[1:]))*N/pi
    neg = min(c[:max(len(big), 3)]) < 0
    return dict(k=k, vp=vp, A=A, R=R, Rm=Rm, I3=I3, I4=I4, I5=I5, neg=neg, w=[p[0] for p in P])
def heat(t): return [exp(-t*(n*n-1)/2) for n in range(1, N)]
def orbit(name, w, z, B, nmax, every, kmin=0.02):
    e = mpfr(10)**-30; lost = {}; prev = None; c = coef(w); out = []
    for n in range(nmax+1):
        d = data(c)
        h = dict(I1=d['A'] >= -e and d['vp'] > 0, I2=d['R'] <= 1+e and d['vp'] > 0, I3=d['I3'] >= -e, I4=d['I4'] <= e, I5=d['I5'] >= -e)
        if prev:
            for a in h:
                if prev[a] and not h[a]: lost.setdefault(a, (n, float(d['k'])))
        prev = h
        if n < 3 or n % every == 0 or d['k'] < 1.5:
            print(f"  n {n:3d} k {float(d['k']):8.4f} v'>0 {d['vp'] > 0!s:5} A {float(d['A']):+.3e} R in [{float(d['Rm']):+.4f},{float(d['R']):+.4f}] I3 {float(d['I3']):+.2e} I4 {float(d['I4']):+.2e} I5 {float(d['I5']):+.2e} neg {d['neg']}", flush=True)
        if d['k'] < kmin or d['k'] > 40: break
        zz = z(float(d['k'])) if callable(z) else z
        c = step(d['w'], zz, B)
    print(f"{name}: LOST {lost if lost else 'nothing'}", flush=True)
if __name__ == "__main__":
    W = lambda F: [exp(F(x)) for x in xs]
    tuned = lambda k: mpfr(4-0.6/max(k, 0.6))
    S = [("wilson 8, b=2", W(lambda x: 8*x), 4, 4), ("wilson 24, b=2", W(lambda x: 24*x), 4, 4), ("wilson 2, b=2", W(lambda x: 2*x), 4, 4), ("wilson 0.5, b=2", W(lambda x: x/2), 4, 4),
         ("wilson 8, tuned", W(lambda x: 8*x), tuned, 4), ("wilson 8, b=3", W(lambda x: 8*x), 9, 9),
         ("heat 1/8", [ev(heat(mpfr(1)/8), t)[0] for t in T], 4, 4), ("heat 1", [ev(heat(mpfr(1)), t)[0] for t in T], 4, 4),
         ("6x-2x^2", W(lambda x: 6*x-2*x*x), 4, 4), ("4x+2x^2", W(lambda x: 4*x+2*x*x), 4, 4), ("2x+4x^2", W(lambda x: 2*x+4*x*x), 4, 4), ("6((1+x)/2)^8", W(lambda x: 6*((1+x)/2)**8), 4, 4),
         ("mix 16,1", [exp(16*(x-1))+exp(x-1)/20 for x in xs], 4, 4)]
    for s in S:
        print(s[0]); orbit(*s, 130, 12)
