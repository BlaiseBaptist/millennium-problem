# O(2): loss k-k' of the plain step b=2 on the orbit (Villain-like weight), and the box beyond which it beats the lattice term
# h(L)-h(2L) ~ 0.477/L^2 of the Gaussian defect: 0.5*(k-k')/k > 0.477/L^2 (vortex running neglected, so a lower bound on L)
from math import *
G=512; T=[2*pi*i/G for i in range(G)]
def lam(f): return [sum(f[i]*cos(l*T[i]) for i in range(G))/G for l in range(40)]
def syn(a): return [a[0]+2*sum(a[l]*cos(l*t) for l in range(1,40)) for t in T]
def width(a): return 2*sum(l*l*a[l] for l in range(1,40))/(a[0]+2*sum(a[1:]))
def step(a):
    f=[x*x for x in syn(a)]; b=lam(f); return [max(x/b[0],0)**2 for x in b]
for k0 in (.7,.75,.8,.9,1.,1.25,1.5,2.):
    k=k0*1.0
    a=[exp(-l*l/(2*k)) for l in range(40)]
    for _ in range(4): a=step(a)
    w=width(a); w2=width(step(a))
    print("k=%.5f loss=%.3e  L > %.0f"%(w,w-w2,sqrt(.477*2*w/(w-w2)) if w2<w else 0))
