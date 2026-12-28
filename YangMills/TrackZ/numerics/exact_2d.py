#!/usr/bin/env python3
"""Track Z numerics (evidence only): the scale bound in exactly solvable 2D models.

Defect analogue: D_L = 2 log Z(L x 2L) - log Z(2L x 2L) on 2D tori.
R_L = sup_beta  dD_{2L}/dbeta / (D_L + D_{2L}).  The scale bound says R_L is bounded in L.

* 2D gauge theories (no transition): Z(area A) = sum_n lam_n^A up to an extensive factor,
  lam = tanh(beta) for Z2, I_n/I_0 for U(1), I_n/I_1 (n >= 2) for SU(2).
* 2D Ising (transition at K_c = 0.4407): Kaufman's formula, checked against brute force.
Standard library only. Run: python3 -I exact_2d.py
"""
import math, itertools, functools

def bessel_i(n, x):
    t = (x / 2) ** n / math.factorial(n); s = t; k = 0
    while True:
        k += 1; t *= (x / 2) ** 2 / (k * (k + n)); s += t
        if t < 1e-17 * s: return s

@functools.lru_cache(maxsize=None)
def levels(group, beta):
    """log lam_n and d(log lam_n)/dbeta for the excited levels, with multiplicities."""
    if group == "z2":
        return [(math.log(math.tanh(beta)), 2 / math.sinh(2 * beta), 1)]
    n0, mult = (0, 2) if group == "u1" else (1, 1)
    out = []
    I = lambda n: bessel_i(n, beta)
    dl0 = (I(abs(n0 - 1)) + I(n0 + 1)) / (2 * I(n0))
    for n in range(n0 + 1, n0 + 60):
        ln = math.log(I(n) / I(n0))
        out.append((ln, (I(n - 1) + I(n + 1)) / (2 * I(n)) - dl0, mult))
        if ln < -40: break
    return out

def lse(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))

def gauge_logs(group, beta, a):
    """(log D(a), log dD(a)/dbeta) with D(a) = 2 log S(a) - log S(2a), S(a) = 1 + sum lam^a."""
    lv = levels(group, beta)
    le1 = lse([a * l + math.log(m) for l, _, m in lv]); le2 = lse([2 * a * l + math.log(m) for l, _, m in lv])
    e1, e2 = math.exp(le1), math.exp(le2)
    logD = math.log(2 * math.log1p(e1) - math.log1p(e2)) if le1 > -30 else math.log(2) + le1
    # dD = 2a * sum_n (w_n(a) - w_n(2a)) * dl_n,  w_n(a) = lam_n^a / S(a)
    terms = [m * dl * (math.exp(a * l) / (1 + e1) - math.exp(2 * a * l) / (1 + e2)) for l, dl, m in lv]
    s = sum(terms)
    if le1 > -30 and s > 0: logdD = math.log(2 * a * s)
    else: logdD = math.log(2 * a) + lse([a * l + math.log(m * dl) for l, dl, m in lv])
    return logD, logdD

def gauge_R(group, L, betas):
    best = 0.0
    for b in betas:
        lD1, _ = gauge_logs(group, b, 2 * L * L)
        lD2, ldD2 = gauge_logs(group, b, 8 * L * L)
        best = max(best, math.exp(ldD2 - lse([lD1, lD2])))
    return best

def ising_logZ(K, m, n):
    """Kaufman: log of sum over spins of exp(K sum_bonds s s') on the m x n torus."""
    c = math.cosh(2 * K) / math.tanh(2 * K)
    def gam(r):
        if r == 0: return 2 * K + math.log(math.tanh(K))
        return math.acosh(c - math.cos(math.pi * r / n))
    def lc(x): x = abs(x); return x + math.log1p(math.exp(-2 * x))
    def ls(x): x = abs(x); return x + math.log(-math.expm1(-2 * x)) if x > 0 else -math.inf
    odd = [gam(2 * r + 1) for r in range(n)]; even = [gam(2 * r) for r in range(n)]
    t = [(sum(lc(m * g / 2) for g in odd), 1), (sum(ls(m * g / 2) for g in odd), 1),
         (sum(lc(m * g / 2) for g in even), 1),
         (sum(ls(m * g / 2) for g in even), -1 if even[0] < 0 else 1)]
    mx = max(x for x, _ in t)
    return mx + math.log(sum(s * math.exp(x - mx) for x, s in t)) - math.log(2) + (m * n / 2) * math.log(2 * math.sinh(2 * K))

def ising_brute(K, m, n):
    tot = 0.0
    for cfg in itertools.product((-1, 1), repeat=m * n):
        e = sum(cfg[i * n + j] * (cfg[i * n + (j + 1) % n] + cfg[((i + 1) % m) * n + j]) for i in range(m) for j in range(n))
        tot += math.exp(K * e)
    return math.log(tot)

def ising_D(K, L): return 2 * ising_logZ(K, L, 2 * L) - ising_logZ(K, 2 * L, 2 * L)

def ising_R(L, Ks, h=1e-5):
    best = (0.0, 0.0)
    for K in Ks:
        den = ising_D(K, L) + ising_D(K, 2 * L)
        if den < 1e-4: continue
        r = (ising_D(K + h, 2 * L) - ising_D(K - h, 2 * L)) / (2 * h) / den
        best = max(best, (r, K))
    return best

if __name__ == "__main__":
    print("Kaufman vs brute force (max abs difference of log Z):",
          max(abs(ising_logZ(K, m, n) - ising_brute(K, m, n)) for K in (0.2, 0.44, 0.7) for m, n in ((2, 4), (3, 4), (4, 4), (4, 2), (3, 3))))
    print("Ising defect at K=0.2, 0.44, 0.8 for L=8:", [round(ising_D(K, 8), 4) for K in (0.2, 0.44, 0.8)], " log 2 =", round(math.log(2), 4))
    Ls = [1, 2, 4, 8, 16, 32]
    print("\nR_L = sup_beta dD_2L/(D_L + D_2L)")
    print("L        " + "".join(f"{L:>10d}" for L in Ls))
    for g, bmax in (("z2", 6.0), ("u1", 200.0), ("su2", 200.0)):
        betas = [bmax * i / 400 for i in range(1, 401)]
        print(f"2D {g:5s} " + "".join(f"{gauge_R(g, L, betas):10.4f}" for L in Ls))
    Ks = [0.2 + 0.6 * i / 1200 for i in range(1201)]
    rs = [ising_R(L, Ks) for L in Ls]
    print("2D Ising " + "".join(f"{r:10.4f}" for r, _ in rs))
    print("  at K = " + "".join(f"{k:10.4f}" for _, k in rs))
