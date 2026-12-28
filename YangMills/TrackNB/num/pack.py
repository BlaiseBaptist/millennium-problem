#!/usr/bin/env python3
"""pack.py <gf.csv> > <packed.csv>: one row per chain (mean over its configurations), readable by gs.py"""
import sys, csv
from collections import defaultdict
D = defaultdict(list)
for r in csv.reader(open(sys.argv[1])): D[(*r[:5], r[6])].append([float(x) for x in r[7:]])
for k, v in D.items(): print(",".join([*k[:5], f"m{len(v)}", k[5]]+["%.5f" % (sum(c)/len(v)) for c in zip(*v)]))
