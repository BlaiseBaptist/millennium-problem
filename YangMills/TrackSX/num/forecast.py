# Track SX: forecast of D(beta,2) for the doubling chain. ESTIMATE, not a bound. Leading counts by hand (SX.md), state counts from TrackCAP/num/count.txt.
# Seconds per element: measured at 0.8 and 0.94 (out_elem.txt, one thread, threshold 1e-7), interpolated or guessed elsewhere.
from math import *
def I(n,x): return sum((x/2)**(2*k+n)/(factorial(k)*factorial(k+n)) for k in range(40))
N={0:1,2:12,4:198,6:3364,8:47127,10:605772,12:6946688,14:71592708,16:668178225,18:5680663872,20:44284419642}
TRUE=480          # leading value of D
PLAIN=1304+1360+140   # loss of the chain with sectors only: 4x326 + 2x680 + 3D part of the lower bound
RITZ=200+140      # with excited levels subtracted by trial states (first order vacuum overlap)
print("beta  q        true    chain   +levels | base error x16 | D <= (levels) width | pair orbits, days on 4 threads")
for b,sec in [(0.7,4),(0.8,5),(0.85,7),(0.94,12),(1.0,18),(1.05,24)]:
    u=I(2,b)/I(1,b); q=u**8; h=lambda x: log(2*I(1,x)/x); A=2*exp(24*(h(2*b)-2*h(b)))   # factor 2: guess for int M^2 psi^2 / int M^2
    out=[]
    for m in (6,8,10):
        k=u**(m+2); S=sum(N[E]*u**E*(u**10 if E<=2 else k) for E in N if E<=m)*2*A; Q=k*A*sum(N[E]*u**E for E in N if E>m)
        n=sum(N[E] for E in N if E<=m); out.append((16*(S+Q), n*n/6144, n*n/6144*sec/4/86400))
    for j,(e,p,d) in enumerate(out):
        tot=(TRUE+RITZ)*q+e; print(f"{b:.2f} {q:.2e} {TRUE*q:.4f} {(TRUE+PLAIN)*q:.4f} {(TRUE+RITZ)*q:.4f} | S0 E<={6+2*j}: {e:.4f} | D <= {tot:.4f} width {tot-TRUE*q:.4f} {'PASS' if tot<=0.0105 else 'no'} | {p:.1e} {d:.2f}")

print("\nLargest beta (step 0.002) by the guessed factor g in int M^2 psi^2 <= g int M^2; element errors not included")
h=lambda x: log(2*I(1,x)/x)
def tot(b,m,g):
    u=I(2,b)/I(1,b);q=u**8;A=g*exp(24*(h(2*b)-2*h(b)));k=u**(m+2)
    S=sum(N[E]*u**E*(u**10 if E<=2 else k) for E in N if E<=m)*2*A;Q=k*A*sum(N[E]*u**E for E in N if E>m)
    return RITZ*q+16*(S+Q),q
bs=[0.6+0.002*i for i in range(250)]
for g in (1,2,4):
    for m in (6,8,10): print(f"g={g} S0 E<={m}: D<=0.0105 up to {max(b for b in bs if tot(b,m,g)[0]+TRUE*tot(b,m,g)[1]<=.0105):.3f}, width<=0.005 up to {max(b for b in bs if tot(b,m,g)[0]<=.005):.3f}")
print("\nOther designs: beta, weight w of a single plaquette in an absolute-value expansion (2u times the L6 norm of chi), powers of ten lost on 128 sites, links to keep on the slice 2x4x4")
for b in (0.8,0.94,1.0):
    u=I(2,b)/I(1,b); w=2*u*5**(1/6); x=96*(h(2*b)-2*h(b)); print(b,round(w,3),round(128*(6*log(1+w)-3*log(2))/log(10),1),round((x+log(1e4))/-log(u),1))
print("w = sqrt 2 - 1 at beta",min(b/1000 for b in range(500,900) if 2*I(2,b/1000)/I(1,b/1000)*5**(1/6)>=sqrt(2)-1))
