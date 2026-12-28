#!/usr/bin/env python3
"""Row bound when pairs (x, y) are grouped by walk counts, on a torus of even side S (no wrap for S >= 10).
Usage: classes.py betas S"""
import numpy as np, itertools, sys
betas=[float(b) for b in sys.argv[1].split(',')]; S=int(sys.argv[2])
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
nb=np.array(nb); reps=[i for i in range(n) if all(c<2 for c in L[i][0])]
W=[np.zeros((n,len(reps)),np.int32)]; W[0][reps,range(len(reps))]=1
for _ in range(5): W.append(W[-1][nb].sum(1))
def scheme(f):
    key=np.full((n,len(reps)),9999)
    for d in (5,4,3,2,1,0):
        w=W[d]; m=(w>0)
        key[m]=(100000*(d+1)+f(d,w))[m] if d<=4 and f(d,w) is not None else key[m]
    ids=np.unique(key); cl=np.searchsorted(ids,key)
    T=[]
    cn=np.sort(cl[nb],axis=1)
    for k in range(len(ids)):
        m=cl==k; c=np.moveaxis(cn,1,2)[m]; T.append(np.unique(c,axis=0))
    return ids,T,[int((cl==k).sum()/len(reps)) for k in range(len(ids))]
def solve(b,ids,T,sg=1.0):
    """t: two-point bounds; X: covariance bounds; row: D -> D influence. sg: weight ratio between neighbours."""
    q=b/4; K=len(ids); eq=list(ids).index(100001); ad=[k for k in range(K) if ids[k]//100000==2][0]
    t=np.zeros(K); t[eq]=1
    for _ in range(3000): t=np.array([1. if k==eq else q*t[T[k]].sum(1).max() for k in range(K)])
    Sm=np.array([t[T[k]].sum(1).max() for k in range(K)]); X=np.zeros(K)
    for _ in range(8000):
        k6=6*(t[ad]+b*X[ad])
        Y=np.array([.25*Sm[k]+q*(sg*X[T[k]].sum(1).max()+Sm[k]*k6/6) for k in range(K)])
        Y[eq]=k6*(1/3+b*t[ad]/8)
        if Y.max()>1e3: return None
        X=Y
    Xp=.25*(Sm[ad]-1)+q*(sg*max(X[r].sum()-X[eq] for r in T[ad])+Sm[ad]*k6/6)
    return t,X,6*b*b*Xp*sg
if __name__=="__main__":
    one=lambda w: np.ones_like(w)
    schemes={"coarse F":lambda d,w: w if d<=3 else one(w),"F counts":lambda d,w: w,"O one, F none":lambda d,w: w if d<3 else (one(w) if d==3 else None),"F none":lambda d,w: w if d<=3 else None}
    for nm,f in schemes.items():
        ids,T,c=scheme(f); print(nm,"classes",len(ids),"patterns",sum(map(len,T)),list(zip(ids.tolist(),c)))
        for b in betas:
            print("  ",b,[None if r is None else round(r[2],4) for r in (solve(b,ids,T),solve(b,ids,T,1.01))])
