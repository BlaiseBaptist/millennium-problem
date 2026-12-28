"""One-loop flow of SU(2) with one doublet, V = lam (phi^+ phi)^2, t = log(mu):
 16 pi^2 dg2/dt = -(43/3) g2^2,   16 pi^2 dlam/dt = 24 lam^2 - 9 g2 lam + (9/8) g2^2.
 rho = lam/g2, dtau = g2 dt/(16 pi^2):  drho/dtau = 24 rho^2 + (16/3) rho + 9/8  (no real zero).
How far can g2 grow towards the infrared before rho falls from +infinity to 0, or to -infinity?"""
from math import atan, sqrt, pi, exp
a, b, c = 24, 16/3, 9/8
s = sqrt(4*a*c-b*b)
print("discriminant", b*b-4*a*c)
for name, T in (("rho = 0", 2/s*(pi/2-atan(b/s))), ("rho = -infinity", 2*pi/s)):
    R = exp(43/3*T)
    k = 16*pi**2*3/43/R          # v/Lambda = exp(k/g0^2), beta = 4/g0^2
    print(f"{name}: g2(v)/g2(cutoff) <= {R:.5g};  v/Lambda >= exp({k:.4g}/g0^2) = exp({k/4:.4g} beta)")
# direct integration as a check: start at rho = 1e6
rho, L, h = 1e6, 0.0, 0.0
while rho > 0:
    F = a*rho*rho+b*rho+c; h = 1e-4*(1+abs(rho))/F
    m = rho-h/2*F; rho -= h*(a*m*m+b*m+c); L += h*43/3
print(f"direct integration to rho = 0: ratio {exp(L):.5g}")
