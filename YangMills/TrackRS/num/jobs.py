# job list; xi = rough correlation lengths from the pilot: lattices beyond 20 xi (base) and steps beyond N = 10 xi are left out
X = {3: {.5:.9,.6:1.3,.7:1.8,.8:2.7,.9:4,1.:6.4,1.1:11,1.2:21,1.35:60,1.5:99,1.75:99,2.:99},
     4: {.6:.7,.8:1.2,1.:1.9,1.2:3,1.4:5.2,1.6:9,1.8:16,2.:28,2.3:60,2.6:99},
     2: {.4:1,.5:2.5,.55:4.5,.6:10,.65:40,.7:99,.75:99,.8:99,.9:99,1.:99,1.25:99,1.5:99,2.:99}}
sw = lambda N: 8000 if N < 48 else 3000 if N < 96 else 1500
def lengths(n):
    for k, xi in X[n].items():
        for N in (8, 12, 16, 24, 32, 48, 64, 96, 128):
            if N <= max(20*xi, 32): print(f"R {n} {k} base {N} {sw(N)} 12 11")
        for kind in ("p2", "p3", "t0", "t1", "t5"):
            for N in (8, 16, 32, 64):
                if N <= max(10*xi, 16): print(f"R {n} {k} {kind} {N} {sw(N)} 12 12")
def defects(n):
    for k, xi in X[n].items():
        weak = k >= {3: 1.5, 4: 2.3, 2: 1.25}[n]
        for L, ns in ((4, 40000), (8, 100000 if weak else 60000), (16, 60000 if weak else 40000), (32, 24000)):
            if L <= max(8*xi, 8) and (L < 32 or not weak): print(f"D {n} {k} base {L} {2*L} {ns} 18 41")
for n in (3, 4, 2): lengths(n)
for n in (3, 4, 2): defects(n)
