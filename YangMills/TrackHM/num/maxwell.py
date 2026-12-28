"""Free photon on Z^3, two polarizations, omega = khat. Local (plaquette) trial weight: frequency s khat^2.
Parent energy of the true vacuum per site: mean of 2 (khat - s khat^2)^2 / (4 khat). Lattice units.
Best s, and s = 1/khat(k0) matched at a long wavelength. No pass or fail: it only gives the size."""
from math import sin, pi
n = 48
w = [4 * sin(pi * (i + .5) / n) ** 2 for i in range(n)]
ks = [(a + b + c) ** .5 for a in w for b in w for c in w]
m = lambda p: sum(k ** p for k in ks) / len(ks)
m1, m2, m3 = m(1), m(2), m(3)
f = lambda s: (m1 - 2 * s * m2 + s * s * m3) / 2
s = m2 / m3
print(f"best s = {s:.4f}, defect per site = {f(s):.4f}, zero-point energy per site = {m1:.4f}")
for x in (4, 16, 64):
    print(f"s = {x}: defect per site = {f(x):.1f}, largest c allowed by c r^2 <= omega^2: {1/(x*x*12):.2e}")
