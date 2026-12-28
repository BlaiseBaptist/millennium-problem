#!/usr/bin/env python3
"""Exact certificate for beta0 = 16/25, radius 7. Writes the Lean table to argv[1] if given.
The float solver in gen.py proposes values; everything after 'EXACT' is integer or Fraction arithmetic."""
import sys, math
from fractions import Fraction as Fr
from gen import build, solve
N=10**9; b0=Fr(16,25); q=b0/4; s=Fr(2001,2000); th=Fr(1999,2000); RHO=7
D,NB=build(RHO); r=solve(float(b0),RHO,float(s),float(th),D,NB,mt=4e-6)
S=r['S']; F=r['F']; nb=r['nb']; d=r['d']
# --- EXACT
kap=Fr(math.ceil(r['K0']*float(b0)/24*(1+2e-6)*10**6),10**6)
W=lambda k,i:(1843*k-100*i)/Fr(1827)
def lin(f):   # coefficients of Xk,Tk,Xi,Ti
    return [f(*[Fr(int(a==b)) for b in range(4)]) for a in range(4)]
YB=lambda X,T:((s/4+s*kap)*T+q*X)/th
R=lambda Xk,Tk,Xi,Ti: s*(Xk-((s/4)*W(Ti,Tk)+kap*Ti)/th)+Fr(2,3)*YB(Xi,Ti)
c=s*q/th
Y=lambda Xk,Tk,Xi,Ti:(R(Xk,Tk,Xi,Ti)-c*R(Xi,Ti,Xk,Tk))/(1-c*c)
YA=lambda Xk,Tk,Xi,Ti: Y(Xk,Tk,Xi,Ti)-Fr(2,3)*YB(Xi,Ti)
g=lambda Xk,Tk,Xi,Ti:(s/4)*W(Tk,Ti)+q*Y(Xk,Tk,Xi,Ti)+kap*Tk
cg=lin(g); ca=lin(YA); cy=lin(Y)
den=lambda L: math.lcm(*[x.denominator for x in L])
Dg=den(cg); Da=den(ca)
print("kappa",kap,"g",[float(x) for x in cg],"YA",[float(x) for x in ca],"Dg",Dg,"Da",Da,"Y",[float(x) for x in cy])
# round the float values up a little, then repair by exact upward sweeps
T=[math.ceil(t*N) for t in r['T']]; X=[math.ceil(x*N*(1+3e-6))+5 for x in r['X']]; T[0]=N
ta=max(T[n] for n in nb[0]); xa=max(X[n] for n in nb[0])
def sums(n,ks):
    """returns (A lhs, B sum of g over normal, has base, count)"""
    A=0;G=Fr(0);h=0;m=0
    for k in ks:
        if k==0: h+=1
        else: A+=W(T[k],T[n]); G+=cg[0]*X[k]+cg[1]*T[k]+cg[2]*X[n]+cg[3]*T[n]; m+=1
    return A,G,h,m
Zi=0; tl=0
for n in nb[0]:
    A,G,h,m=sums(n,nb[n]); assert h==1
    Zi=max(Zi,math.ceil((G+kap*N)/th)); tl=max(tl,math.ceil(q*A))
K0=6*(s*Fr(ta,N)+b0*(s/4+Fr(Zi,N))); K2=6*(s*Fr(ta,N)+b0*Fr(xa,N))
assert b0*K0/24<=kap, (float(b0*K0/24),float(kap))
K0=24*kap/b0
xd=math.ceil(N*(K0/6+K2/6+b0/48*6*Fr(ta,N)*K0)/th); print("xd",xd,"old",X[0]); X[0]=xd
yd=s*Fr(xd,N)/th+Fr(1,10**6); g0=s/4+q*yd+kap
bad=0; sl=[9,9,9,9]
def rel(l,r): return float((r-l)/r) if r else 0
for n in range(1,F+1):
    ks=nb[n] if n<F else [F]*6
    A,G,h,m=sums(n,ks)
    a=(q*(A+h*N)<=T[n]); bb=(G+h*g0*N<=th*X[n]); 
    sl[0]=min(sl[0],rel(q*(A+h*N),T[n])); sl[1]=min(sl[1],rel(G+h*g0*N,th*X[n]))
    for k in ks:
        if k==0: continue
        w=1843*T[k]-100*T[n]; ya=ca[0]*X[k]+ca[1]*T[k]+ca[2]*X[n]+ca[3]*T[n]
        sl[2]=min(sl[2],float(w)/1843/T[k]); sl[3]=min(sl[3],float(ya)/X[k])
        if w<0 or ya<=0: bad+=1
    if not(a and bb): bad+=1
print("bad",bad,"slack",sl)
print("ta",ta,"xa",xa,"Z",Zi,"tl",tl,"xd",xd,"T0",T[F],"X0",X[F],"sites",F,"max|x|",max(abs(z) for u in S for z in u[0]))
ex=float(6*b0*tl/N)*math.pi/2
print("row with exp<=1/(1-x)",6*float(b0)**2*float(s)*Zi/N*5*math.pi**2/96/(1-ex))
# --- Lean table
MA=4; Cc=2**24
a=[int(x*Dg) for x in cg]; e=[int(x*Da) for x in ca]
assert a[2]<0 and a[3]<0 and e[2]<0 and e[3]<0
G0=math.ceil(g0*N*Dg); kD=int(kap*Dg); assert kD==kap*Dg
enc=lambda t,x: t*2**32+x
FAR=enc(T[F],X[F]); V1=enc(T[0],X[0])
key=lambda l: sum((l[0][i]+16)<<(5*i) for i in range(4))+(l[1]<<20)
from gen import nbrs, color
def ci(k): return k%2+2*((k>>5)%2)+4*((k>>10)%2)+8*((k>>15)%2)+16*(k>>20)
OFF=[[] for _ in range(64)]
for p in range(16):
    for mu in range(4):
        l=(tuple((p>>i)&1 for i in range(4)),mu)
        if color(*l) in (2,3): OFF[ci(key(l))]=[Cc+key(m)-key(l) for m in nbrs(l)]
val={key(u):enc(T[n],X[n]) for n,u in enumerate(S)}; bk=key(S[0])
def sh(v): return v>>32, v%2**32
def row(k,v):
    ks=[k+o-Cc for o in OFF[ci(k)]]; raw=[val.get(j,0) for j in ks]; w=[x or FAR for x in raw]
    Ti,Xi=sh(v); nn=[sh(x) for x in w if x!=V1]; h=len(w)-len(nn); m=len(nn)
    co=all(1<=((k>>(5*i))%32)<=30 for i in range(4))
    P=sum(a[0]*X_+a[1]*T_ for T_,X_ in nn); Q=m*(-a[2]*Xi-a[3]*Ti); A=sum(1843*T_ for T_,_ in nn)
    ok=co and len(ks)==6 and (v==FAR or all(raw))
    if k==bk: return ok and v==V1
    ok&= v!=V1 and all(100*Ti<=1843*T_ and -e[2]*Xi-e[3]*Ti+1<=e[0]*X_+e[1]*T_ for T_,X_ in nn)
    ok&= 4*(A+h*1827*N)<=25*1827*Ti+400*m*Ti
    ok&= 2000*(P+h*G0)<=1999*Dg*Xi+2000*Q
    if h: ok&= Ti<=ta and Xi<=xa and 2000*(P+kD*N)<=1999*Dg*Zi+2000*Q and 4*A<=25*1827*tl+400*m*Ti
    return ok
assert all(row(k,v) for k,v in val.items()); print("integer rows ok",len(val))
if len(sys.argv)>1:
    items=sorted(val.items()); DEP=5; out=[]; defs=[]
    def tree(L,dep):
        if not L: return "e"
        m=len(L)//2; l=tree(L[:m],dep+1); r_=tree(L[m+1:],dep+1); t=f"(n {l} {L[m][0]} {L[m][1]} {r_})"
        if dep==DEP: defs.append(t); return f"t{len(defs)-1}"
        return t
    top=tree(items,0)
    con=dict(cA0=a[0],cA1=a[1],cA2=-a[2],cA3=-a[3],cE0=e[0],cE1=e[1],cE2=-e[2],cE3=-e[3],cD=Dg,cG=G0,cK=kD,cTa=ta,cXa=xa,cZ=Zi,cTl=tl,FAR=FAR,V1=V1,bk=bk)
    print({k:v for k,v in con.items()}, "Da",Da,"kappa",kap)
    with open(sys.argv[1],'w') as f:
        f.write("import YangMills.TrackMM.TabD\n\n/-! # Track MM: the table of the certificate, written by `num/cert.py` -/\n\nnamespace YangMills.TrackMM\n\nopen BT\n\nset_option maxRecDepth 100000\n\n")
        for i,t in enumerate(defs):
            t=t.replace(" (n","\n(n"); f.write(f"def t{i} : BT := {t}\n\n")
        f.write("def tab : BT := "+top+"\n\nend YangMills.TrackMM\n")
    open(sys.argv[1]+'.off','w').write("def offs : List (List ℕ) := ["+",\n  ".join("["+", ".join(map(str,o))+"]" for o in OFF)+"]\n")
    print(len(defs),"chunks")
if len(sys.argv)>2:
    tops=[]
    def ex(L,dep,cnt=[0]):
        if dep==DEP: cnt[0]+=1; return f"t{cnt[0]-1}.all p"
        m=len(L)//2; l=ex(L[:m],dep+1); r_=ex(L[m+1:],dep+1); tops.append(L[m])
        return f"(p {L[m][0]} {L[m][1]} && ({l} && {r_}))"
    E_=ex(items,0)
    with open(sys.argv[2],'w') as f:
        f.write("import YangMills.TrackMM.Tab\n\n/-!\n# Track MM (6): the kernel checks the table\n\nOne theorem for each part, so that the kernel frees its cache in between. No `native_decide`.\nWritten by `num/cert.py`.\n-/\n\nnamespace YangMills.TrackMM\n\nset_option maxRecDepth 100000\n\n")
        for i in range(len(defs)): f.write(f"theorem tc{i} : t{i}.all (rowchk tab) = true := by decide +kernel\n")
        for i,(k,v) in enumerate(tops): f.write(f"theorem tr{i} : rowchk tab {k} {v} = true := by decide +kernel\n")
        f.write("\ntheorem all_tab (p : ℕ → ℕ → Bool) : tab.all p =\n  "+E_.replace(" && (","\n   && (")+" := rfl\n\n")
        f.write("/-- **The certificate.** -/\ntheorem cert : tab.all (rowchk tab) = true := by\n  rw [all_tab]\n  simp only ["+", ".join([f"tc{i}" for i in range(len(defs))]+[f"tr{i}" for i in range(len(tops))])+", Bool.and_self]\n\nend YangMills.TrackMM\n")
