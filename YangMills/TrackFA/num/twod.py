# 2D SU(2) torus, exact: Z = sum_n lam_n^A, Z_tw = sum_n (-1)^(n-1) lam_n^A, lam_n = I_n(b)/I_1(b), n = 2j+1.
# Counting of Gaussian directions predicts Z_tw/Z ~ c * beta^(-1/2) in 2D (3/2 in 4D).
from decimal import Decimal as D, getcontext
import math
getcontext().prec = 60
def lams(b, N):
    v = [D(0)] * (N + 2)
    v[N] = D(1)
    for n in range(N, 1, -1):          # I_{n-1} = I_{n+1} + (2n/b) I_n
        v[n - 1] = v[n + 1] + D(2 * n) / D(b) * v[n]
    return [v[n] / v[1] for n in range(1, N)]
for A in (4, 16):
    prev = None
    for b in (50, 100, 200, 400, 800, 1600):
        lam = lams(b, 700)
        Z = sum(l ** A for l in lam)
        Zt = sum((-1) ** i * l ** A for i, l in enumerate(lam))
        r = float(Zt / Z)
        slope = None if prev is None else math.log(r / prev[1]) / math.log(b / prev[0])
        print(A, b, r, slope)
        prev = (b, r)
