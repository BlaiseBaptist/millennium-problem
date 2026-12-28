"""One plaquette, gauge-invariant states. H = a(-Lap) + b(1 - cos t), a = g2/2, b = 1/g2, so the
harmonic frequency is 1. Trial vacuum psi = exp((B/2) cos t), B = 2r/g2: harmonic frequency r.
H_psi = a(-Lap + psi^-1 Lap psi). delta(c) = - inf spec(H - E0 - c H_psi).
SU(2): class functions, u = sin(t) f on (0, pi). U(1): all functions on the circle.

Harmonic prediction for c r^2 < 1: d(c) = (1 - c r - sqrt((1-c)(1-c r^2)))/2 per mode.

CRITERIA, fixed before the run.
A. The small-graph test can tell SU(2) from U(1) (PASS) if at the smallest g2 delta_SU2(c) differs from
   3 delta_U1(c) by more than 5% for some listed (r, c) with c r^2 < 1. Otherwise FAIL: no power.
B. The bound c r^2 <= 1 is real (PASS) if for the listed (r, c) with c r^2 > 1 delta at least doubles
   from g2 = 1/16 to g2 = 1/64 for both groups. Otherwise FAIL.
"""
from math import sqrt


def low(d, e, f):
    """Lowest eigenvalue of a symmetric matrix with diagonals d, e (off 1), f (off 2): LDL^T, bisection."""
    n = len(d)

    def pos(s):
        d1 = d2 = l1p = 0.0  # pivots i-1, i-2; first subdiagonal multiplier of row i-1
        for i in range(n):
            l2 = f[i - 2] / d2 if i >= 2 else 0.0
            l1 = (e[i - 1] - (l2 * d2 * l1p if i >= 2 else 0.0)) / d1 if i >= 1 else 0.0
            p = d[i] - s - l1 * l1 * d1 - l2 * l2 * d2
            if p <= 0:
                return False
            d2, d1, l1p = d1, p, l1
        return True

    hi = min(d)
    lo = min(d[i] - sum(abs(x) for x in (
        e[i] if i < n - 1 else 0, e[i - 1] if i else 0,
        f[i] if i < n - 2 else 0, f[i - 2] if i > 1 else 0)) for i in range(n)) - 1
    for _ in range(70):
        m = (lo + hi) / 2
        if pos(m):
            lo = m
        else:
            hi = m
    return lo


def matrix(group, g2, r, wH, wK, n):
    """wH H + wK H_psi"""
    a, b, B = g2 / 2, 1 / g2, 2 * r / g2
    dim = 3 if group == "SU2" else 1
    kin = a * (wH + wK)
    const = wH * b + wK * a * B * B / 8
    cos1 = -wH * b - wK * a * dim * B / 2      # coefficient of cos t
    cos2 = -wK * a * B * B / 8                 # coefficient of cos 2t
    if group == "SU2":
        ks = range(1, n + 1)
        d = [kin * (k * k - 1) + const for k in ks]
        d[0] -= cos2 / 2
    else:
        ks = range(-n, n + 1)
        d = [kin * k * k + const for k in ks]
    m = len(d)
    return d, [cos1 / 2] * (m - 1), [cos2 / 2] * (m - 2)


def delta(group, g2, r, c):
    n = int(16 / sqrt(g2)) + 40
    if c * r * r > 1:
        n *= 4
    e0 = low(*matrix(group, g2, r, 1, 0, n))
    k0 = low(*matrix(group, g2, r, 0, 1, n))
    assert abs(k0) < 1e-6 * max(1, 1 / g2), k0      # psi is the ground state of H_psi, energy 0
    return e0 - low(*matrix(group, g2, r, 1, -c, n))


def harm(r, c):
    return (1 - c * r - sqrt((1 - c) * (1 - c * r * r))) / 2


g2s = [1, 1 / 4, 1 / 16, 1 / 64, 1 / 256]
print("A. c r^2 < 1.   r    c     g2      dU1        dSU2       dSU2/(3 dU1)   dU1/harmonic")
worst = 0
for r, c in [(0.25, 0.5), (0.5, 0.5), (0.5, 0.9), (0.8, 0.5), (1.3, 0.5), (3, 0.1)]:
    for g2 in g2s:
        u, s = delta("U1", g2, r, c), delta("SU2", g2, r, c)
        print(f"            {r:5} {c:5} {g2:8.5f} {u:10.6f} {s:10.6f} {s/(3*u):10.4f} {u/harm(r,c):12.4f}")
    worst = max(worst, abs(s / (3 * u) - 1))
print("A:", "PASS" if worst > 0.05 else "FAIL (no power)", f"largest deviation {worst:.4f}")
print("B. c r^2 > 1.   r    c     g2      dU1        dSU2")
ok = True
for r, c in [(2, 0.5), (3, 0.2), (3, 0.5)]:
    v = {}
    for g2 in g2s:
        v[g2] = delta("U1", g2, r, c), delta("SU2", g2, r, c)
        print(f"            {r:5} {c:5} {g2:8.5f} {v[g2][0]:10.4f} {v[g2][1]:10.4f}")
    ok &= all(v[1 / 64][i] >= 2 * v[1 / 16][i] for i in (0, 1))
print("B:", "PASS" if ok else "FAIL")
