"""Zeros of the partition function in the complex hopping, fixed-length doublet, unitary gauge.
Link weight exp(kappa/2 tr U) for SU(2), exp(kappa cos t) for U(1).

Criteria, fixed before the first run:
 PASS (worth a conjecture): along the family K_n the zero nearest the positive axis keeps a distance
   from the axis for SU(2) (last value > 0.8 of the value two doublings before) and not for U(1).
 FAIL: it moves to the positive axis for both groups.
 CIRCLE: all zeros on the imaginary axis for one plaquette at every beta, else no circle theorem.

K_n: every triangle of the complete graph carries a plaquette, beta = infinity. Then U = g_x g_y^-1 and
Z is the O(N) model on K_n, N = 4 or 2, kappa = K/n:
 Z = const e^(-K/2) sum_m c_m 2^m (N/2)_m (K/n)^m,  c_m = coefficients of z(h)^n,  z(h) = E exp(h.s)."""
from mpmath import mp, mpf, mpc, besseli, rf, factorial, findroot, arg, pi, fabs
mp.dps = 50

def newton(f, z):
    try: r = findroot(f, z, tol=mpf(10)**-20, maxsteps=40)
    except Exception: return None
    return r

def nearest(N, n, M):
    a = [1/(mpf(4)**m*factorial(m)*rf(mpf(N)/2, m)) for m in range(M)]   # z(h) = sum a_m h^(2m)
    c, e = a, n                                                           # n a power of two: repeated squaring,
    while e > 1:                                                          # all terms positive, no cancellation
        c = [sum(c[k]*c[m-k] for k in range(m+1)) for m in range(M)]; e //= 2
    w = [c[m]*mpf(2)**m*rf(mpf(N)/2, m)/mpf(n)**m for m in range(M)]
    assert min(w) > 0
    def f(K):
        s = mpc(0)
        for x in reversed(w): s = s*K+x
        return s
    found = []
    for re in (0.8, 1.05, 1.2):
        for im in (0.1, 0.2, 0.3, 0.42, 0.6, 0.9, 1.4):
            r = newton(f, mpc(N*re, N*im))
            if r is not None and r.imag > 1e-9 and r.real > 0 and fabs(r) < 6*N and all(fabs(r-q) > 1e-8 for q in found): found.append(r)
    return min(found, key=lambda r: arg(r)) if found else None

def plaq(group, beta, k):
    if group == 2:   # sum over d = 2j+1 of d b_d (a_d/d)^4, normalised by the first b
        return sum(d*d*(besseli(d, beta)/besseli(1, beta) if beta != mp.inf else 1)*(2*besseli(d, k)/k)**4 for d in range(1, 18))
    b = lambda j: besseli(j, beta)/besseli(0, beta) if beta != mp.inf else 1
    return besseli(0, k)**4+2*sum(b(j)*besseli(j, k)**4 for j in range(1, 18))

if __name__ == "__main__":
    print("K_n, beta = infinity: zero in K = n kappa with the smallest angle; mean-field K_c = N")
    for N, g in ((4, "SU(2)"), (2, "U(1)")):
        for n in (4, 8, 16, 32, 64, 128):
            r = nearest(N, n, 90+2*n if n < 128 else 420)
            print(g, n, "none found" if r is None else f"K = {float(r.real):.4f} + {float(r.imag):.4f} i   angle {float(arg(r)*180/pi):.2f} deg", flush=True)
    mp.dps = 20
    print("one plaquette, four links: zeros in kappa, 0 < |kappa| < 9, Re >= 0, Im > 0")
    for g, name in ((2, "SU(2)"), (1, "U(1)")):
        for beta in (mpf('0.5'), mpf(2), mpf(8), mpf(32), mp.inf):
            f = lambda k: plaq(g, beta, k)
            found = []
            for re in (0.4, 0.8, 1.2, 1.6):
                for im in (1.7, 2.3, 3, 3.8, 4.5, 5.2, 6, 6.8, 7.6, 8.4):
                    r = newton(f, mpc(re, im))
                    if r is not None and r.imag > 1e-6 and r.real > -1e-8 and fabs(r) < 9 and all(fabs(r-q) > 1e-6 for q in found): found.append(r)
            print(name, "beta", float(beta), " ".join(f"{abs(float(r.real)):.3f}+{float(r.imag):.3f}i" for r in sorted(found, key=lambda r: float(fabs(r)))), flush=True)
