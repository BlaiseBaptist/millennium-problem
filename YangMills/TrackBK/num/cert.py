# class certificate, mirrors Lean defs
import itertools
PB=None
import re,sys
def tab(fn,name):
    s=open(fn).read(); i=s.index('def '+name+' '); t=s[i:i+1400]
    d={}
    for m in re.finditer(r'\| (true|false), (true|false), (true|false), (true|false) => (\d)',t):
        k=tuple(x=='true' for x in m.groups()[:4])
        if k not in d: d[k]=int(m.group(5))
    return d
R=__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../")
B=tab(R+"TrackSC/Colour.lean",'patB'); C=tab(R+'TrackSD/Colours.lean','patC'); D=tab(R+'TrackSD/Colours.lean','patD')
assert len(B)==16 and len(C)==16
F=[B,C]
def par(q,d): return tuple(q[k]^(d[k]%2==1) for k in range(4))
def stp(d,m,k):
    d=list(d); d[m]+=k; return tuple(d)
def mnb(f,q,m,t):
    y=stp(m[0],t[0],-1) if t[1] else m[0]
    for l in [(y,m[1]),(stp(y,t[0],1),m[1]),(y,t[0]),(stp(y,m[1],1),t[0])]:
        if f[par(q,l[0])]==l[1]: return l
    return m
def nbs(q,m,col): # col colour of m; returns opposite
    return [mnb(F[1-col],q,m,(mu,s)) for mu in range(4) if mu!=m[1] for s in (False,True)]
from collections import Counter
pats={}
geo={}
for q in itertools.product((False,True),repeat=4):
  for col in (0,1):
    base=((0,0,0,0),F[col][q])
    W=[Counter({base:1})]
    for n in range(3):
        c=Counter()
        for m,k in W[-1].items():
            for x in nbs(q,m,(col+n)%2): c[x]+=k
        W.append(c)
    def cl(m):
        if m==base: return 1
        if W[1][m]: return 2
        if W[2][m]: return {1:3,2:4}[W[2][m]]
        if W[3][m]: return {1:5,2:6,4:7}[W[3][m]]
        return 0
    nodes={}
    for n in range(1,4):
        for m in W[n]:
            nodes[m]=(col+n)%2
    nodes[base]=col
    allm=dict(nodes)
    for m,c in nodes.items():
        for x in nbs(q,m,c): allm[x]=1-c
    for m,c in allm.items():
        if m==base: continue
        P=tuple(sorted(cl(x) for x in nbs(q,m,c)))
        pats.setdefault(cl(m),set()).add(P)
    geo[(q,col)]=(base,cl,allm)
print({k:len(v) for k,v in pats.items()})
import math
from fractions import Fraction as Fr
b=Fr(11,20); s=Fr(101,100)
def solve():
    T=[0.012]+[1.]+[.17,.035,.056,.013,.016,.0225]; X=[.3,1.43,.95,.46,.6,.3,.33,.4]
    bb=float(b); ss=float(s)
    for it in range(4000):
        K=6*(ss*T[2]+bb*X[2])
        T2=list(T);X2=list(X)
        T2=[0]*8;T2[1]=1.;X2=[0]*8
        X2[1]=K/3+bb/48*6*T[2]*K
        for k in range(8):
            if k==1: continue
            for P in pats[k]:
                A=sum(T[c] for c in P);Bx=sum(X[c] for c in P)
                T2[k]=max(T2[k],bb/4*A)
                X2[k]=max(X2[k],ss*A/4+ss*bb*Bx/4+bb*A*K/24)
        T=[t*(1+2e-5) if i!=1 else 1. for i,t in enumerate(T2)];X=[x*(1+2e-5) for x in X2]
        # floor for far
        T[0]=max(T[0],0.005)
    return T,X
T,X=solve()
print(T);print(X)
N=10**6
Ti=[math.ceil(t*N) for t in T];Xi=[math.ceil(x*N) for x in X]
Ti[1]=N
print('Ti',Ti);print('Xi',Xi)
Kh=6*(s*Fr(Ti[2],N)+b*Fr(Xi[2],N))
print('Kh',float(Kh))
ok=all(True for _ in [0])
sl=1e9; hom=0;Y=0
for k in range(8):
    if k==1: continue
    for P in pats[k]:
        A=Fr(sum(Ti[c] for c in P),N);Bx=Fr(sum(Xi[c] for c in P),N)
        assert b/4*A<=Fr(Ti[k],N),(k,P)
        v=s*A/4+s*b*Bx/4+b*A*Kh/24
        assert v<=Fr(Xi[k],N),(k,P)
        sl=min(sl,float(Fr(Xi[k],N)-v))
        hom=max(hom,float((s*b*Bx/4+b*A*6*b*Fr(Xi[2],N)/24)/Fr(Xi[k],N)))
        if k==2: Y=max(Y,float(s*(A-1)/4+s*b*(Bx-Fr(Xi[1],N))/4+b*A*Kh/24))
assert Kh/3+b/48*6*Fr(Ti[2],N)*Kh<=Fr(Xi[1],N)
hom=max(hom,float((6*b*Fr(Xi[2],N)*(Fr(1,3)+b/8*Fr(Ti[2],N)))/Fr(Xi[1],N)))
print('slack',sl,'hom',hom,'Y',Y,'row',6*float(b*b*s)*Y)
