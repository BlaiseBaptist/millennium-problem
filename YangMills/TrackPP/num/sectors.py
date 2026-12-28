"""Track PP: sectors of the topological charge. Plain Python, a few seconds.

Theory P(p): the SU(2) weight times [p divides Q]. As a trace, Z_p(box) = p * Z(box) * Prob_box(p | Q).
D_p = 2 log Z_p(2L x (4L)^3) - log Z_p((4L)^4).

Criteria, fixed before the run.
(1) Flow identity. On a finite connected graph with a Z_p variable c on each edge, #{c : div c = n} is
    p^(E-V+1) if sum n = 0 mod p, else 0. PASS: exact equality for every n on every graph tried.
(2) Kill. In a model of the charge with susceptibility chi and D of SU(2) itself set to 0, PASS if the smallest L with
    D_p <= 0.05 grows without bound in p, and D_p >= log p + 2 log Prob_short(Q = 0) at every point.
    FAIL if D_p <= 0.05 at a bounded L for all p.
(3) Photon phase. Maxwell theory with a theta term, all flux sums, two box shapes. PASS ("positivity does not object to a
    photon") if 0 <= Z(theta)/Z(0) <= 1 at every g^2 and theta. FAIL: any violation; then positivity would exclude a photon.
"""
import itertools, math

print("(1) flow identity")
def torus(sides):
    V = list(itertools.product(*map(range, sides))); ix = {v: i for i, v in enumerate(V)}; E = []
    for v in V:
        for m, s in enumerate(sides):
            w = list(v); w[m] = (w[m] + 1) % s; E.append((ix[v], ix[tuple(w)]))
    return len(V), E
for sides, p in (((4,), 3), ((2, 2), 2), ((2, 2), 3), ((2, 3), 2), ((2, 2, 1), 2)):
    V, E = torus(sides); cnt = {}
    for c in itertools.product(range(p), repeat=len(E)):
        d = [0] * V
        for (a, b), x in zip(E, c): d[b] += x; d[a] -= x
        k = tuple(x % p for x in d); cnt[k] = cnt.get(k, 0) + 1
    ok = all(cnt.get(n, 0) == (p ** (len(E) - V + 1) if sum(n) % p == 0 else 0) for n in itertools.product(range(p), repeat=V))
    print("  torus", sides, "p =", p, "PASS" if ok else "FAIL")

print("(2) L in units chi^(-1/4); D of SU(2) set to 0")
def prob(kind, V, p):
    """log Prob(p | Q) and log Prob(Q = 0), from the theta side or the charge side, whichever converges fast."""
    if kind == "gauss":                     # Z(theta) = periodic Gaussian: Prob(Q) ~ exp(-Q^2 / 2V)
        def th(a):                          # log sum_n exp(-a n^2)
            return math.log1p(2 * sum(math.exp(-a * n * n) for n in range(1, 60))) if a >= 1 else 0.5 * math.log(math.pi / a) + th(math.pi ** 2 / a)
        return th(p * p / (2 * V)) - th(1 / (2 * V)), -th(1 / (2 * V))
    s = lambda q: sum(math.exp(-V * (1 - math.cos(2 * math.pi * k / q))) for k in range(q)) / q   # dilute gas
    return math.log(s(p)), math.log(s(max(4096, p)))
bad = 0
for kind in ("gauss", "dilute"):
    print("  " + kind + ":  p | D_p at L = 0.25, 0.5, 1, 2, 4 | smallest L that passes | same / sqrt(p)")
    for p in (1, 2, 4, 16, 64, 256, 1024):
        def D(L):
            global bad
            a, z = prob(kind, 128 * L ** 4, p); b, _ = prob(kind, 256 * L ** 4, p)
            d = math.log(p) + 2 * a - b
            if d < math.log(p) + 2 * z - 1e-9: bad += 1
            return d
        L = 0.02
        while D(L) > 0.05: L *= 1.01
        print("  %5d |" % p, " ".join("%6.3f" % D(x) for x in (.25, .5, 1, 2, 4)), "| %7.2f | %.3f" % (L, L / math.sqrt(p)))
print("  lower bound violated at", bad, "points")

print("(3) Maxwell theory: r = Z(theta)/Z(0) and shift of D")
def pair(a, b, t):                          # sum over m, m' of exp(-a m^2 - b m'^2 + i t m m'), summed over m' by Poisson
    N = int(math.sqrt(40 / a)) + 2; tot = 0.0
    for m in range(-N, N + 1):
        if b >= 1: s = 1 + 2 * sum(math.exp(-b * n * n) * math.cos(t * m * n) for n in range(1, 8))
        else: s = math.sqrt(math.pi / b) * sum(math.exp(-(t * m + 2 * math.pi * k) ** 2 / (4 * b)) for k in range(-int(abs(t * m) / 6.28) - 6, int(abs(t * m) / 6.28) + 7))
        tot += math.exp(-a * m * m) * s
    return tot
lo, hi = 9, -9
for g2 in (0.1, 0.5, 1, 3, 2 * math.pi, 20, 100):
    K = 2 * math.pi ** 2 / g2; row = []
    for j in range(1, 9):
        t = 2 * math.pi * j / 8
        s = (pair(2 * K, K / 2, t) / pair(2 * K, K / 2, 0)) ** 3; c = (pair(K, K, t) / pair(K, K, 0)) ** 3
        lo = min(lo, s, c); hi = max(hi, s, c); row.append((s, c, 2 * math.log(s) - math.log(c)))
    print("  g^2 = %-7.4g theta = pi: r_short %.6f r_cube %.6f shift of D %+.4f;  theta = 2 pi: %.6f %.6f" % (g2, *row[3], *row[7][:2]))
print("  range of r: %.9f to %.12f" % (lo, hi), "PASS" if lo >= 0 and hi <= 1 + 1e-9 else "FAIL")
