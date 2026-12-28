"""Track TN: box values D(kappa, L) along the orbit from D rows. Usage: box.py <out.csv>
D = integral of dD/ds along the path from strong coupling (D = 0 at the lower end). delta comparison: D(f_n, 2L) - D(f_(n+1), L)."""
import sys,math; from an_d import nodes; from jobs import gl,LO,HI
X=nodes(sys.argv[1])
def seg(a,b,n,L):
    v=e=0
    for s,w in gl(n):
        x=X[a,b,s,L]; v+=w*x[0]; e+=(w*x[1])**2
    return v,e
V={}
for L,path in ((2,LO),(3,LO),(4,HI),(6,HI)):
    v=e=0
    for a,b,n in path:
        if L==6 and a=="s5_1": continue
        try: x=seg(a,b,n,L)
        except KeyError: print("missing",L,a,b); break
        if b.startswith("s10"): V[L,b]=(v+x[0],math.sqrt(e+x[1])); continue
        v+=x[0]; e+=x[1]; V[L,b]=(v,math.sqrt(e))
for k in V: print("D(L=%d, %s) = %.2f +- %.2f"%(*k,*V[k]))
for L in (2,3):
    for k in ("2.25","2.75","3.5"):
        for M in (5,10):
            a,b=(2*L,"s5_"+k),(L,f"s{M}_{k}n")
            if a in V and b in V: d,e=V[a][0]-V[b][0],math.hypot(V[a][1],V[b][1]); print(f"L {L} -> {2*L}  kappa {k} M {M}: difference {d:+.2f} +- {e:.2f}  {'REFUTED' if d>3*e else 'supported' if d<-2*e else 'undecided'}")
