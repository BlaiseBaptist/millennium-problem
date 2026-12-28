"""Checks of the pilot sdp.py on the 2D family (data file from: loops 2 2 9 FILE). usage: test_sdp.py FILE"""
import sys
from math import factorial as f
from sdp import load, blocks, forms, solve
I = lambda n, x: sum((x/2)**(2*k+n)/f(k)/f(k+n) for k in range(30))
fam, G, M, E, V = load(sys.argv[1]); B, _ = blocks(fam, G, M); F = forms(B, M, len(V))
def bracket(E, beta):
    r = [solve(F, E, len(V), beta, s) for s in (1, -1)]
    return r[0].obj_val, -r[1].obj_val, str(r[0].status), str(r[1].status)
for beta in (0.2, 0.5, 1.0):
    ex = I(2, beta)/I(1, beta); lo, hi, a, b = bracket(E, beta)
    print(f"right equations  beta {beta}: [{lo:.6f}, {hi:.6f}] exact {ex:.6f}", "contains it" if lo <= ex <= hi else "MISSES IT", a, b)
    W = [[(i, x*(2/3 if x == -3 else 1), y) for i, x, y in e] for e in E]    # wrong Casimir: -2 for -3
    lo, hi, a, b = bracket(W, beta)
    print(f"wrong equations  beta {beta}: [{lo:.6f}, {hi:.6f}]", "contains it" if lo <= ex <= hi else "misses it, as it should", a, b)
