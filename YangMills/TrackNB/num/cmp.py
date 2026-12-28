#!/usr/bin/env python3
"""cmp.py <a,b,..> <c,d,..>: chain means of the couplings at equal (b, beta, n, N) in two groups of files, difference in sigma"""
import sys, csv, math
from collections import defaultdict
def load(fs):
    R = defaultdict(lambda: defaultdict(list))
    for f in fs.split(','):
        for r in csv.reader(open(f)): R[tuple(r[:4])][f, r[4], r[6]] += [[float(x) for x in r[7:]]]*(int(r[5][1:]) if r[5][0] == 'm' else 1)
    o = {}
    for k, ch in R.items():
        m = [[sum(c)/len(v) for c in zip(*v)] for v in ch.values()]; n = len(m)
        o[k] = [(sum(c)/n, math.sqrt(sum((x-sum(c)/n)**2 for x in c)/n/(n-1))) for c in zip(*m)]
    return o
A, B = load(sys.argv[1]), load(sys.argv[2]); N = ["plaq"]+[q+c for c in (".2", ".25", ".3", ".35", ".4") for q in ("gP", "gC")]
for k in sorted(set(A) & set(B), key=lambda k: (int(k[2]), int(k[3]))):
    print("b %s beta %s n %s N %2s " % k, " ".join("%s %+.1f" % (N[j], (A[k][j][0]-B[k][j][0])/math.hypot(A[k][j][1], B[k][j][1])) for j in range(11)))
