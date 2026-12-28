#!/usr/bin/env python3
"""Cost law: least chi per step for a given total cut error in D, from the theta(chi) tables and conversion factors. law.py file"""
import sys, re
from math import log, exp, sqrt
runs, cur = [], None
for l in open(sys.argv[1]):
    if l.startswith("# O") or l.startswith("# Z"): cur = {"name": l.split()[1], "par": float(re.search(r"par=(\S+)", l)[1]), "L": int(re.search(r" L=(\d+)", l)[1]), "tab": [], "leg": []}; runs.append(cur)
    elif "theta(chi):" in l and "share" not in l: cur["tab"].append([tuple(map(float, x.split(":"))) for x in l.split("):")[1].split()])
    elif l.startswith("step"): cur["leg"].append(int(re.search(r"leg=(\d+)", l)[1])); cur.setdefault("S", []).append(float(re.search(r"S=(\S+)", l)[1]))
    elif "share per unit" in l: cur["conv"] = [float(x) for x in re.findall(r"\d+: (\S+)", l)]
    elif l.startswith("L="): cur["mass"] = float(re.search(r"mass=(\S+)", l)[1])
def need(tab, th):
    for (a, x), (b, y) in zip(tab, tab[1:]):
        if y <= th: return a if x <= th else exp(log(a) + (log(x) - log(th)) / (log(x) - log(y)) * (log(b) - log(a)))
    (a, x), (b, y) = tab[-3], tab[-1]; p = log(x / y) / log(b / a); return b * (y / th) ** (1 / p)
for tot in (0.2, 0.01):
    print("total cut error in D:", tot); pts = {}
    for r in runs:
        if "conv" not in r: continue
        n = len(r["conv"]); c = [need(t, tot / n / v) if t else 4 for t, v in zip(r["tab"], r["conv"])]
        m = max(range(n), key=lambda i: c[i]); xi = 1 / r["mass"]
        print("  %s beta=%g L=%d xi=%.2f L/xi=%.1f  chi per step: %s  max %d at leg %d, S=%.2f" % (r["name"], r["par"], r["L"], xi, r["L"] / xi, " ".join("%d" % x for x in c), c[m], r["leg"][m], max(r["S"])))
        pts.setdefault(r["name"], []).append((xi, c[m]))
    for k, p in pts.items():
        if len(p) < 3: continue
        for nm, f in (("power of xi", lambda x: log(x)), ("exp of log^2(1+xi)", lambda x: log(1 + x) ** 2)):
            X = [f(x) for x, _ in p]; Y = [log(y) for _, y in p]; n = len(p); mx, my = sum(X) / n, sum(Y) / n
            s = sum((x - mx) * (y - my) for x, y in zip(X, Y)) / sum((x - mx) ** 2 for x in X); a = my - s * mx
            print("  fit %s, %s: chi = %.0f * exp(%.2f f), worst miss %.0f%%" % (k, nm, exp(a), s, 100 * max(abs(exp(a + s * x - y) - 1) for x, y in zip(X, Y))))
