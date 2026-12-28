#!/usr/bin/env python3
"""Feasibility: full (class-free) fixed points of variants of the BK recursion. Floating point, evidence only.
Usage: feas.py S beta,beta,...
Variants: bt = walks that turn back weighted 2/3; ke = K uses the bound for the edge's own coupling;
tan = second energy tangential (M_p orthogonal to A_p)."""
import numpy as np, itertools, sys
S=int(sys.argv[1]); betas=[float(b) for b in sys.argv[2].split(',')]
dirs=(0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0); sh=(0,3,5,6)
def color(x,mu):
    p=sum((x[i]%2)<<i for i in range(4))
    return next(c for c in range(4) if dirs[p^sh[c]]==mu)
def add(x,m): y=list(x); y[m]=(y[m]+1)%S; return tuple(y)
sites=list(itertools.product(range(S),repeat=4)); B={}; L=[]
for x in sites:
    for m in range(4):
        if color(x,m) in (1,2): B[(x,m)]=len(L); L.append((x,m))
n=len(L); nb=[[] for _ in range(n)]
for x in sites:
    for m in range(4):
        for k in range(m+1,4):
            f=[B[l] for l in ((x,m),(add(x,m),k),(add(x,k),m),(x,k)) if l in B]
            nb[f[0]].append(f[1]); nb[f[1]].append(f[0])
nb=np.array(nb); assert all(len(set(r))==6 for r in nb.tolist())
rev=np.array([[int(np.where(nb[nb[i,a]]==i)[0][0]) for a in range(6)] for i in range(n)])
reps=np.array([i for i in range(n) if all(c<2 for c in L[i][0])]); R=len(reps); ar=np.arange(R)
eqk=(nb[:,:,None]==reps[None,None,:])            # nb == j
I=np.arange(n)[:,None]
def solve(b,bt,ke,tan,w=1.0,it=4000):
    q=b/4; f=2/3 if bt else 1.0
    T=np.zeros((n,R)); T[reps,ar]=1; W=np.where(eqk,1.,0.)
    for _ in range(it):
        s=W.sum(1); T2=q*s; T2[reps,ar]=1
        back=W[nb,rev]                          # W[k, k->i]
        W2=q*(s[nb]-back+f*T2[:,None,:]); W2=np.where(eqk,1.,W2)
        d=abs(W2-W).max(); T,W=T2,W2
        if d<1e-12: break
        if T.max()>5: return None
    s=W.sum(1); adjT=T[nb[reps],ar[:,None]].max()
    loopT=adjT-q                                # tangential: direct term gone
    Sadj=max(T[nb[r],a].sum() for a,r in enumerate(reps))
    X=np.zeros((n,R)); Y=np.zeros((n,6,R)); K=6.; 
    for _ in range(it):
        diag=X[reps,ar].max()
        Xadj=X[nb[reps],ar[:,None]].max()
        Xe=Xadj-(q*w*diag if ke or tan else 0)-(w/4 if tan else 0)
        K=6*w*((loopT if tan else adjT)+b*max(Xe,0))
        XT=(w/4)*W+q*w*Y
        sx=XT.sum(1); X2=sx+q*s*K/6
        X2[reps,ar]=K/3+b/48*Sadj*K
        back=XT[nb,rev]
        Y2=sx[nb]-back+f*((w/4)*T[:,None,:]+q*w*X2[:,None,:])+q*s[nb]*K/6
        Y2=np.where(eqk,X2[reps,ar][None,None,:],Y2)
        d=abs(Y2-Y).max(); X,Y=X2,Y2
        if X.max()>50: return None
        if d<1e-9: break
    yy=X[nb[reps],ar[:,None]].max()-w/4-q*w*X[reps,ar].max()
    ell=6*b*loopT; M=np.exp(ell*np.pi/2)
    return dict(adjT=adjT,loopT=loopT,K=K,diag=X[reps,ar].max(),Xadj=X[nb[reps],ar[:,None]].max(),yy=yy,row1=6*b*b*yy*w,M=M,row=6*b*b*yy*w*M/3)
if __name__=="__main__":
    for nm,o in (("BK",(0,0,0)),("ke",(0,1,0)),("bt+ke",(1,1,0)),("bt+tan",(1,1,1))):
        for b in betas:
            r=solve(b,*o); print(nm,b,"diverges" if r is None else {k:round(float(v),4) for k,v in r.items()},flush=True)
