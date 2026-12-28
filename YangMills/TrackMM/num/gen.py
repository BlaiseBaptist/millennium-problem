#!/usr/bin/env python3
"""Supersolution for one base link (the other 31 are equivalent by symmetry).
gen.py B0 RHO [S THETA]   B0, S, THETA fractions. Float search, then exact check with integers scaled by N."""
import itertools, sys, math
from fractions import Fraction as Fr
from collections import deque
dirs=(0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0); sh=(0,3,5,6)
def pc(x): return sum((x[i]%2)<<i for i in range(4))
COL={(p,mu):next(c for c in range(4) if dirs[p^sh[c]]==mu) for p in range(16) for mu in range(4)}
color=lambda x,mu: COL[(pc(x),mu)]
def add(x,m,k=1): y=list(x); y[m]+=k; return tuple(y)
def nbrs(l):
    x,mu=l; c=color(x,mu); out=[]
    for nu in range(4):
        if nu==mu: continue
        for s in (-1,0):
            y=add(x,nu,s)
            for l2 in [(y,mu),(add(y,mu),nu),(add(y,nu),mu),(y,nu)]:
                if l2!=l and color(*l2)==5-c: out.append(l2)
    assert len(out)==6; return out
BASE=((0,0,0,0),1)
def build(rho):
    D={BASE:0};q=deque([BASE]);NB={}
    while q:
        u=q.popleft()
        if D[u]>rho: continue
        for v in nbrs(u):
            if v not in D: D[v]=D[u]+1; q.append(v)
    for u in D: NB[u]=nbrs(u)
    return D,NB
def solve(b,rho,s,th,D,NB,it=20000,mt=1e-7):
    S=list(D); ix={u:n for n,u in enumerate(S)}; F=len(S)          # F = far
    nb=[[ix.get(v,F) for v in NB[u]] for u in S]; d=[D[u] for u in S]
    inn=[n for n in range(F) if 1<=d[n]<=rho]; shell=[n for n in range(F) if d[n]==rho+1]
    # orbits only to save time
    q=b/4; f=1-2*q*q/3; o=1-q*q
    T=[q**k for k in d]+[q**(rho+1)]
    for _ in range(it):
        T2=T[:]; far=0
        for n in inn+shell:
            v=sum((1. if d_==0 else (f*T[k]-q*T[n]/3)/o) for k,d_ in ((k,(d[k] if k<F else 9)) for k in nb[n]))*q*(1+mt)
            if d[n]>rho: far=max(far,v)
            else: T2[n]=v
        far=max(far,6*q*(f-q/3)/o*T[F]) 
        for n in shell+[F]: T2[n]=far
        T2[0]=1.; e=max(abs(a-b_) for a,b_ in zip(T,T2)); T=T2
        if e<1e-12: break
        if max(T[1:])>1: return None
    ad=nb[0]; ta=max(T[n] for n in ad); X=[1.5*.7**k for k in d]+[.1]; X[0]=1.; Z=.3; c=1/(1-(s*q)**2)
    tl=max(T[n] for n in ad)-q
    for _ in range(it):
        xa=max(X[n] for n in ad); K0=6*(s*ta+b*(s/4+Z)); K2=6*(s*ta+b*xa); kap=b*K0/24; xd=(K0/6+K2/6+b/48*6*ta*K0)/th*(1+1e-7)
        W=lambda k,i:(f*T[k]-q*T[i]/3)/o
        YB=lambda i:((s/4)*T[i]+q*X[i]+s*kap*T[i])/th
        Rr=lambda i,k: s*(X[k]-((s/4)*W(i,k)+kap*T[i])/th)+2/3*YB(i)      # edge i->k
        Y=lambda i,k:(Rr(i,k)-s*q/th*Rr(k,i))/(1-(s*q/th)**2)
        X2=X[:]; far=0; zz=0
        for n in inn+shell+[F]:
            v=0
            for k in (nb[n] if n<F else [F]*6):
                v+= (s/4+q*s*xd/th+kap) if k==0 else (s/4)*W(k,n)+q*Y(n,k)+kap*T[k]
            if n<F and d[n]==1: zz=max(zz,v-s/4-q*s*xd/th)
            v=v/th*(1+1e-7)
            if n==F or d[n]>rho: far=max(far,v)
            else: X2[n]=v
        for n in shell+[F]: X2[n]=far
        X2[0]=xd; Z2=zz/th*(1+1e-7); e=max(abs(a-b_) for a,b_ in zip(X,X2)); X=X2; Z=Z2
        if max(X)>60: return None
        if e<1e-10: break
    M=math.exp(6*b*tl*math.pi/2); cP=5*math.pi**2/96
    return dict(S=S,ix=ix,nb=nb,d=d,T=T,X=X,Z=Z,ta=ta,xa=xa,xd=xd,K0=K0,tl=tl,M=M,row1=6*b*b*s*Z,row=6*b*b*s*Z*cP*M,row465=6*b*b*s*Z*.4650*M,F=F)
if __name__=="__main__":
    s=float(Fr(sys.argv[3])) if len(sys.argv)>3 else 1.0005; th=float(Fr(sys.argv[4])) if len(sys.argv)>4 else .9995
    for rho in map(int,sys.argv[2].split(',')):
        D,NB=build(rho)
        for bb in sys.argv[1].split(','):
            r=solve(float(Fr(bb)),rho,s,th,D,NB)
            print(bb,rho,len(D),None if r is None else {k:round(r[k],4) for k in ('ta','tl','xa','xd','K0','Z','M','row1','row','row465')},"T0,X0",None if r is None else (round(r['T'][-1],5),round(r['X'][-1],4)),flush=True)
