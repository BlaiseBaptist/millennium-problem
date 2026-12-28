# O(2) plain step in the massless phase: high statistics for Y = log R(f,2N) - log R(f',N)
for k in (.7, .75, .8, .9):
    for N, s in ((16, 400000), (32, 200000), (64, 120000)):
        print(f"R 2 {k} p2 {N} {s} 24 31"); print(f"R 2 {k} base {2*N} {s//2} 24 32")
