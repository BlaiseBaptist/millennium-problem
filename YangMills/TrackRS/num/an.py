# Analysis of rows.txt: tests A (defect) and B (length), least slack. Rules in criteria.txt.
import sys
from math import *
R, D, W = {}, {}, {}
def add(t, key, v, e):   # weighted mean of repeats
    if key in t: a, b = t[key]; w, x = 1/b**2, 1/e**2; v, e = (a*w+v*x)/(w+x), (w+x)**-.5
    t[key] = (v, e)
for fn in (sys.argv[1:] or ["rows.txt"]):
    for l in open(fn):
        a, b = l.split("|"); a = a.split(); b = b.split(); n = int(a[1]); k = float(a[2])
        W[n, k, a[3]] = float(b[0])
        if a[0] == "D": add(D, (n, k, a[3], int(a[4])), float(b[1]), float(b[2]))
        else: add(R, (n, k, a[3], int(a[4])), log(float(b[1])), float(b[2])/float(b[1]))
def lag(xs, x): return [prod((x-b)/(a-b) for b in xs if b != a) for a in xs]
def near(xs, x, m): return sorted(sorted(xs, key=lambda y: abs(y-x))[:m])
def interp(t, x, m):     # t: {x: (v, e)}; value, error
    xs = near(t, x, m); c = lag(xs, x)
    return sum(a*t[y][0] for a, y in zip(c, xs)), sqrt(sum((a*t[y][1])**2 for a, y in zip(c, xs)))
def solve(t, y, m, lo, hi, sign):     # t monotone (sign=+1 increasing), find x with t(x)=y
    f = lambda x: sign*(interp(t, x, m)[0]-y)
    if f(lo) > 0 or f(hi) < 0: return None
    for _ in range(50):
        c = (lo+hi)/2
        if f(c) < 0: lo = c
        else: hi = c
    return lo
def psi(n, k): n = max(n, 3); return (2*pi*k-log(1+k))/(n-2)
def slk(k): return log(k/(1+k))-1/log(3+k)
def mstar(n, k, ks, b=2): return (log(b)-psi(n, k)+psi(n, ks))/(slk(k)-slk(ks))
def margin(n, k, kk, b): return log(b)-psi(n, k)+psi(n, kk)
ns = [n for n in (3, 4, 2) if any(x[0] == n for x in W)]
for n in ns:
    ks = sorted({x[1] for x in W if x[0] == n and x[2] == "base"})
    print(f"\n=== O({n}) TEST B: s(sigma)[sys], needed <= 0; xi = R*N at the largest N")
    for k in ks:
        t = {log(N): v for (a, b, c, N), v in R.items() if (a, b, c) == (n, k, "base")}
        if len(t) < 4: continue
        Nm = max(t); print(f"k={k:<5} xi~{exp(t[Nm][0]+Nm):6.2f}")
        for kind in ("p2", "p3", "t0", "t1", "t5"):
            if (n, k, kind) not in W: continue
            kk = W[n, k, kind]; b = 3 if kind == "p3" else 2; o = []
            for N in (8, 16, 32, 64):
                if (n, k, kind, N) not in R or log(b*N) > Nm+1e-9: continue
                y, e = R[n, k, kind, N]; lo, hi = log(8), Nm
                x = solve(t, y, 4, lo, hi, -1); x3 = solve(t, y, 3, lo, hi, -1)
                if x is None: o.append(f"{N}: out of range"); continue
                sl = (interp(t, x+.02, 4)[0]-interp(t, x-.02, 4)[0])/.04
                er = sqrt(e**2+interp(t, x, 4)[1]**2)/abs(sl)
                o.append(f"{N}: {x-log(b*N):+.3f}({er:.3f})[{abs(x-(x3 or x)):.3f}]")
            print(f"   {kind} k'={kk:.4f} margin {margin(n,k,kk,b):+.3f} | "+"  ".join(o))
    print(f"\n=== O({n}) TEST A: X = D(f_n,2L)-D(f_n+1,L), needed <= 0")
    Ls = {L: {b: v for (a, b, c, l), v in D.items() if a == n and l == L and c == "base"} for L in (4, 8, 16, 32)}
    for k in ks:
        row = [f"{L}: {Ls[L][k][0]:.4f}({Ls[L][k][1]:.4f})" for L in Ls if k in Ls[L]]
        if not row: continue
        print(f"k={k:<5} D  "+"  ".join(row))
        for kind in ("p2", "t0", "t1", "t5"):
            if (n, k, kind) not in W: continue
            kk = W[n, k, kind]; o = []
            for L in (4, 8, 16):
                if k not in Ls[2*L] or len(Ls[L]) < 5 or kk < min(Ls[L])-.001: continue
                v, e = interp(Ls[L], kk, 4); v3 = interp(Ls[L], kk, 3)[0]; a, b = Ls[2*L][k]
                X, s, y = a-v, hypot(b, e), abs(v-v3)
                verdict = "BAD" if X > 3*s+y and a-3*b > .0385 else "ok" if X < -2*s-y else "?"
                o.append(f"{L}: {X:+.4f}({s:.4f})[{y:.4f}]{verdict}")
            print(f"   {kind} k'={kk:.4f} | "+"  ".join(o))
        o = []
        for L in (4, 8, 16):
            if k in Ls[2*L] and len(Ls[L]) > 4:
                y, e = Ls[2*L][k]; r = []
                for q in (y, y+e*1.4):
                    x = solve(Ls[L], q, 4, min(Ls[L]), k+.02, 1); r.append(x)
                if None not in r: o.append(f"{L}: k*={r[0]:.4f}({r[1]-r[0]:.4f}) M*={mstar(n,k,r[0]):+.2f}({abs(mstar(n,k,r[1])-mstar(n,k,r[0])):.2f})")
        print("   least slack, by D | "+"  ".join(o))
