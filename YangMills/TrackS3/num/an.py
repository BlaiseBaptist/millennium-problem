"""Track S3: verdicts by CRITERIA.txt from box_*.txt (D rows) and flow.txt (G rows). Python, no packages."""
import math,glob,os,sys
from ref import D as nomono
H=os.path.dirname(os.path.abspath(__file__)); T={}
for f in glob.glob(H+"/box_*.txt"):
    for l in open(f):
        _,g,L,k,v,e=l.split(); T.setdefault((g,int(L)),{})[float(k)]=(float(v),float(e))
KM={3:.6}
def val(g,L,k):
    t=T[g,L]; ks=sorted(t); lo=ks[0]
    if k<lo: return (0.0,t[lo][1]) if abs(t[lo][0])<.06+2*t[lo][1] else None
    if k>ks[-1]: return None
    i=min(range(len(ks)),key=lambda i:abs(ks[i]-k)); a=max(0,min(len(ks)-4,i-1 if ks[i]>k else i-1)); p=ks[a:a+4]; v=e=0
    for x in p:
        c=1
        for y in p:
            if y!=x: c*=(k-y)/(x-y)
        v+=c*t[x][0]; e+=c*t[x][1]     # errors along one path are nearly fully correlated
    return v,abs(e)
def solve(k,M):
    if M is None: return None
    y=math.log(k)+M*math.log(k/(1+k))-math.log(2); a,b=1e-6,k
    for _ in range(100):
        x=(a+b)/2
        if math.log(x)+M*math.log(x/(1+x))>y: b=x
        else: a=x
    return a
plain={}
for l in open(H+"/steps.txt"):
    w=l.split(); plain[w[0],float(w[2])]=float(w[5])
print("## D(kappa, L)")
for k in sorted(T): print(*k,"  ".join("%g: %.3f(%.3f)"%(x,*T[k][x]) for x in sorted(T[k])))
print("## U(1) against the closed form without monopoles (constant fixed by it, no fit)")
for (g,L) in sorted(T):
    if g=="u" and L in (2,3,4): print(L,"  ".join("%g: %.3f / %.3f"%(k,T[g,L][k][0],nomono(k,L)) for k in sorted(T[g,L]) if k>=1))
print("## steps: D(k, 2L) - max(D(k', L), 0.05), sigma, verdict")
for L in (2,3,4):
    for M in (None,1,2):
        for g in "su":
            o=[]
            for k in sorted(T.get((g,2*L),{})):
                if k<1: continue
                kp=plain[g,k] if M is None else solve(k,M); b=val(g,L,kp)
                if b is None: continue
                a=T[g,2*L][k]; d=a[0]-max(b[0],.05); e=math.hypot(a[1],b[1]); o.append("%g: %+.3f(%.3f)%s"%(k,d,e," REFUTED" if d>3*e and d>.03 else " ok" if d<-2*e else " ?"))
            print(f"L {L}->{2*L} {'plain' if M is None else 'M=%d'%M} {'SU2' if g=='s' else 'U1 '}  "+"  ".join(o))
print("## largest width with D <= 0.05 (linear interpolation), and D at equal L/(kappa - 0.065)")
for g in "su":
    for L in (2,3,4,6,8):
        t=T.get((g,L)); 
        if not t: continue
        ks=sorted(t); r=[(a,b) for a,b in zip(ks,ks[1:]) if t[a][0]<=.05<t[b][0]]
        if r: a,b=r[-1]; k=a+(b-a)*(.05-t[a][0])/(t[b][0]-t[a][0]); print(g,L,"kappa_end %.2f  L/kappa %.2f"%(k,L/k))
for x in (.8,1.0,1.2): print("x",x,"  ".join("L%d: %s"%(L,"%.3f(%.3f)"%v if (v:=val("s",L,L/x+.065)) else "-") for L in (2,3,4,6,8) if ("s",L) in T))
print("## flow coupling, SU(2): s = [ln(N u(k',N)) - ln(2N u(k,2N))]/slope, c = 0.3 (columns plaquette, clover)")
G={}
for l in open(H+"/flow.txt"):
    w=l.split(); v=list(map(float,w[4:])); G[w[1],int(w[2])]=[(v[2*j],v[2*j+1]) for j in range(7)]
for k in ("16","12","8","6","5","4","3"):
    for t in "pt":
        try:
            r=[]
            for N in (8,6):
                q=[]
                for j in (3,4):
                    a,b=G[f"s{k}{t}",N][j],G[f"s{k}",2*N][j]; sl=math.log(G[f"s{k}",16][j][0]/G[f"s{k}",12][j][0])/math.log(16/12); q.append((math.log(a[0]/b[0])/sl,math.hypot(a[1]/a[0],b[1]/b[0])/sl))
                r.append(q)
            (p,sp),(c,sc)=r[0]; m=(p+c)/2; sg=max(sp,sc); m6=(r[1][0][0]+r[1][1][0])/2; sy=max(abs(p-c)/2,abs(m-m6)); K=float(k)
            ref=p>3*sp and c>3*sc and m-sy-2*sg>0; pr=(.565/K if t=="p" else -.935/K)
            print(f"kappa {k:>2} {'plain' if t=='p' else 'M=1  '}  s {p:+.3f} {c:+.3f}  sigma {sg:.3f}  sys {sy:.3f}  N=6: {m6:+.3f}  one loop {pr:+.3f}  {'REFUTED' if ref else 'supported' if m+sy+2*sg<0 else 'undecided'}{'' if 2*sg+sy<abs(pr) else ' (no power)'}")
        except KeyError as x: print("missing",x)
