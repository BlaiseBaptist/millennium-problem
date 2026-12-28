#!/usr/bin/env python3
"""Supersolution with values constant beyond walk distance rho. Floating point, evidence only.
Usage: trunc.py S betas rhos s [ke]. Prints row1 = 6 beta^2 s yy (variance constant 1) and the density bound M."""
import numpy as np, sys
sys.argv_saved=sys.argv[:]; S,bs,rh,s=int(sys.argv[1]),sys.argv[2],sys.argv[3],float(sys.argv[4]); ke=len(sys.argv)<=5 or sys.argv[5]!='0'
sys.argv=['feas.py',str(S),'0']
exec(open(__file__.replace('trunc.py','feas.py')).read().split('def solve')[0])
W0=np.zeros((n,R),dtype=np.int64); W0[reps,ar]=1; D=np.full((n,R),99); D[reps,ar]=0; w=W0
for d in range(1,12):
    w=w[nb].sum(1); D=np.where((D==99)&(w>0),d,D)
print("links per base link within distance d:",[int((D<=d).sum()/R) for d in range(9)])
adj=D==1
def run(b,rho,it=6000):
    q=b/4; far=D>rho; f=1-2*q*q/3
    T=np.where(D==0,1.,0.)
    def cut(Z): 
        if far.any(): Z=np.where(far,Z[far].max(),Z)
        return Z
    for _ in range(it):
        A=T[nb].sum(1)
        T2=q*f*A/(1+q*q)
        A1=A-1; t1=q*(1+(f*A1-5*q*T/3)/(1-q*q)); T2=np.where(adj,t1,T2); T2=cut(T2); T2[reps,ar]=1
        d=abs(T2-T).max(); T=T2
        if T[adj].max()>1: return None
        if d<1e-13: break
    ta=T[adj].max(); A=T[nb].sum(1)
    Wf=lambda k,i:(f*k-q*i/3)/(1-q*q)           # W(i->k) from T(k),T(i)
    X=np.zeros((n,R)); K=6.;c=1/(1-s*s*q*q)
    Tn=T[nb]; eq=eqk
    for _ in range(it):
        xd=X[reps,ar].max(); xa=X[adj].max(); xe=xa-(q*xd if ke else 0)
        K=6*(s*ta+b*xe); kap=b*K/24
        Xn=X[nb]; Ti=T[:,None,:]; Xi=X[:,None,:]
        We=np.where(eq,1.,Wf(Tn,Ti)); Wr=Wf(Ti,Tn)
        Rf=lambda xk,xi,tk,ti,wr: xk-(s/4)*wr-kap*ti/3+(2/3)*((s/4)*ti+q*xi)
        Re=Rf(Xn,Xi,Tn,Ti,Wr); Rr=Rf(Xi,Xn,Ti,Tn,Wf(Tn,Ti))
        Ye=np.where(eq,xd,s*(Re-s*q*Rr)*c)
        X2=((s/4)*We+q*Ye).sum(1)+kap*A
        X2=cut(X2); X2[reps,ar]=K/3+b/48*6*ta*K
        d=abs(X2-X).max(); X=X2
        if X.max()>60: return None
        if d<1e-10: break
    yy=xa-s/4-q*xd
    ell=6*b*(ta-q); M=np.exp(ell*np.pi/2)
    return dict(ta=ta,K=K,xd=xd,xa=xa,row1=6*b*b*s*yy,M=M,T0=T[far].max() if far.any() else 0,X0=X[far].max() if far.any() else 0)
for b in map(float,bs.split(',')):
    for r in map(int,rh.split(',')):
        o=run(b,r); print(b,"rho",r,None if o is None else {k:round(float(v),4) for k,v in o.items()},flush=True)
