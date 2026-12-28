# Track SP: change of D when the plaquettes are moved one direction at a time (evidence only). Reads the table of oneloop.rs.
#   python3 substeps.py oneloop.txt
# phi(S) = kappa * (D[directions S moved] - D[none]) at weak coupling, one loop, L^2 >> kappa; art = lattice errors at fixed box.
import math, re, sys
from collections import defaultdict
tab = defaultdict(dict); b = N = None
for l in open(sys.argv[1]):
    m = re.match(r"b (\d) N (\d+)", l)
    if m: b, N = int(m[1]), int(m[2]); continue
    m = re.match(r"coarse directions (\d), of these in the plane (\d) .*: C - C0 = (\S+)", l)
    if m: tab[b, int(m[1]), int(m[2])].setdefault(N, []).append(float(m[3]))
def lim(b, s, g):  # 1/N^2 fit through the two largest sizes, polarisations averaged
    t = tab[b, s, g]; n1, n2 = sorted(t)[-2:]; c1, c2 = (sum(t[n])/len(t[n]) for n in (n1, n2))
    return (c2*n2**2 - c1*n1**2)/(n2**2 - n1**2)
# derivatives of D (half time T, sides 2T) by the coupling of an electric or a magnetic plane
r = range(-8, 9); dT = -4.5 - 6*sum((lambda x: x/math.sinh(x))(math.pi*math.sqrt(i*i+j*j+k*k)) for i in r for j in r for k in r if (i, j, k) != (0, 0, 0))
GE, GB = (1.5 - dT)/6, (1.5 + dT)/6
print(f"dD/dlog T = {dT:.3f}, G_E = {GE:.3f}, G_B = {GB:.3f}")
def E(b, S, p):
    s, g = len(S), len(S & p); return (lim(b, s, g) if s else 0) - (b**g - 1)/(3*b**(s-g))
def phi(b, S):
    return GE*sum(E(b, S, {0, i}) for i in (1, 2, 3)) + GB*sum(E(b, S, {1, 2, 3} - {i}) for i in (1, 2, 3))
def h(b, S, L):  # exact Gaussian constant, half time bL, sides 2bL
    a = [b if i in S else 1 for i in range(4)]; n = [b*L//a[0]] + [2*b*L//a[i] for i in (1, 2, 3)]
    q = [[(2*math.sin(math.pi*k/n[i])/a[i])**2 for k in range(n[i])] for i in (1, 2, 3)]; t = 0
    for x in q[0]:
        for y in q[1]:
            for z in q[2]:
                if x+y+z > 0: t -= 6*math.log(math.tanh(n[0]*math.asinh(a[0]*math.sqrt(x+y+z)/2)))
    return t
for b in (2, 3):
    print(f"\nb = {b}\nS (0 = time)      phi     " + "  ".join(f"art L={L}" for L in (2, 4, 8 if b == 2 else 6)))
    for S in [set(), {1}, {1, 2}, {1, 2, 3}, {0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}]:
        print(f"{str(sorted(S)):14s} {phi(b, S):8.3f}   " + "  ".join(f"{h(b, S, L)-h(b, set(), L):+8.4f}" for L in (2, 4, 8 if b == 2 else 6)),
              "  E:", " ".join(f"{E(b, S, p):+.3f}" for p in ({0, 1}, {0, 3}, {1, 2}, {2, 3})))

# The same with the anisotropy divided out: mean of E over the six planes (true coupling after the sub-steps, minus before).
from itertools import combinations, permutations
PL = [set(p) for p in combinations(range(4), 2)]
def seq(b, order, k, p):  # Migdal's own order: each direction is moved and then integrated before the next; plane p after k directions
    w, d = 1.0, 0.0
    for i in order[:k]:
        if i in p: d += (b-1)/(3*w); w /= b
        else: w *= b
    S = set(order[:k]); return (lim(b, k, len(S & p)) if k else 0) - d
for b in (2, 3):
    print(f"\nb = {b}: mean of E after 1..4 directions, all moves first:", " ".join(f"{sum(E(b, set(range(k)), p) for p in PL)/6:+.4f}" for k in range(1, 5)))
    print("   Migdal's order:", " ".join(f"{sum(seq(b, (0,1,2,3), k, p) for p in PL)/6:+.4f}" for k in range(1, 5)))
    for o in [(1,2,3,0), (1,2,0,3), (1,0,2,3), (0,1,2,3)]:
        ph = [GE*sum(seq(b, o, k, {0, i}) for i in (1,2,3)) + GB*sum(seq(b, o, k, {1,2,3}-{i}) for i in (1,2,3)) for k in range(5)]
        print("   order", o, "phi:", " ".join(f"{x:+.3f}" for x in ph))
