#!/usr/bin/env python3
"""Task 4. From the measured S2 per unit area (s2.rs) to the number of reduced states on a leg. Not certified.
Lower bound (a theorem given S2): capture of weight 1-e needs rank >= (1-e)^2 exp(S2).
Estimate: independent cells, two straddling plaquettes per unit area, each excited with probability p, one multiplet per excitation pattern, 4 states each:
exp(-S2 per cell) = (1-p)^2 + p^2/4. Number of patterns with at most K excitations, K the least number that captures 1-e."""
from math import *
def solve(s2):
    a, b = 0.0, 0.4
    for _ in range(80):
        p = (a + b) / 2
        if -log((1 - p) ** 2 + p * p / 4) < s2 / 2: a = p
        else: b = p
    return a
eps = 1e-3   # error 0.02 in ln Z shared by at least 16 cut bonds
print("beta  s2/area  p     region                       area  lower bound  S1(multiplets, nats)  patterns for 1-e")
for beta, s in ((1.0, .0039), (1.6, .0503), (2.0, .195), (2.3, .548)):
    p = solve(s)
    for nm, A in (("2^3 cube", 24), ("4x4x8, half of a 4x8x8 slice", 64), ("4^3 cube, leg of a 4^4 tile", 96), ("4x8x8, half of an 8^3 slice", 128)):
        N = 2 * A; c = 0.0; k = 0; n = 0
        while True:
            c += comb(N, k) * p ** k * (1 - p) ** (N - k); n += comb(N, k)
            if c >= 1 - eps: break
            k += 1
        h = -(p * log(p) + (1 - p) * log(1 - p))
        print("%.1f  %.4f  %.4f  %-28s %4d  10^%.1f       %.1f                  10^%.1f" % (beta, s, p, nm, A, (s * A + 2 * log(1 - eps)) / log(10), N * h, log10(n)))
