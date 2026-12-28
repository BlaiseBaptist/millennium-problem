# U(1), beta -> infinity: D(L) = 1.5 log(2 pi beta) + C(L), zero modes and gauge orbits included. log Z = beta Np - (3V-3)/2 log(2 pi beta) + log(V)/2 - sum' log phat^2
from math import *
from itertools import product
def s(dims):
    p=[[2-2*cos(2*pi*k/n) for k in range(n)] for n in dims]; return sum(log(sum(q)) for q in product(*p) if sum(q)>1e-9)
def s(dims):  # same sum, equal momenta grouped
    def lev(n):
        d={}
        for k in range(n): x=round(2-2*cos(2*pi*k/n),12); d[x]=d.get(x,0)+1
        return d
    def conv(a,b):
        d={}
        for x,m in a.items():
            for y,n in b.items(): z=round(x+y,10); d[z]=d.get(z,0)+m*n
        return d
    e=conv(lev(dims[0]),lev(dims[1])); f=conv(lev(dims[2]),lev(dims[3]))
    return fsum(m*n*log(x+y) for x,m in e.items() for y,n in f.items() if x+y>1e-9)
C={}
for t in (1,2,4,8,16,32):
    a,b=(t,2*t,2*t,2*t),(2*t,)*4; V=a[0]*a[1]**3; C[t]=log(V)-0.5*log(2*V)-2*s(a)+s(b); print("L=%g C=%.4f  D(beta=4)=%.3f"%(t/2,C[t],1.5*log(8*pi)+C[t]))
for t in (1,2,4,8,16):
    d=C[t]-C[2*t]; print("L=%g -> %g: U(1) drop %.4f, coupling shift / beta %.4f, below 0.0568 for beta < %.1f"%(t/2,t,d,d/1.5,0.0568/(d/1.5) if d>0 else inf))
