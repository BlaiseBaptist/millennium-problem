#!/usr/bin/env python3
"""Fixed point of the linear system for the B-C spin model given the D-links (no boundary).
tau(x,y) >= |E<x,Ny>|, X(x,y) >= |Cov(<x,Ny>,G)|, G a signed sum of unit bilinears over all faces.
Row = 6 beta^2 X' bounds the D -> D influence (trivial variance constant 1); < 1 is needed."""
import numpy as np, itertools, sys
S=int(sys.argv[2]) if len(sys.argv)>2 else 4
dirs=(0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0); sh=(0,3,5,6)
def color(x,mu):
    p=sum((x[i]%2)<<i for i in range(4))
    for c in range(4):
        if dirs[p^sh[c]]==mu: return c
def add(x,m): y=list(x); y[m]=(y[m]+1)%S; return tuple(y)
sites=list(itertools.product(range(S),repeat=4))
B={};L=[]
for x in sites:
    for m in range(4):
        if color(x,m) in (1,2): B[(x,m)]=len(L); L.append((x,m))
n=len(L); nb=[[] for _ in range(n)]
for x in sites:
    for m in range(4):
        for k in range(m+1,4):
            f=[B[l] for l in ((x,m),(add(x,m),k),(add(x,k),m),(x,k)) if l in B]
            assert len(f)==2
            nb[f[0]].append(f[1]); nb[f[1]].append(f[0])
nb=np.array(nb); assert nb.shape==(n,6)
A=np.zeros((n,n)); 
for i in range(n): A[i,nb[i]]+=1
C2=A@A
print("n",n,"max mult",A.max(),"common nbrs",sorted(set((C2-6*np.eye(n)).ravel())))
def solve(beta,verbose=False):
    q=beta/4; I=np.eye(n,dtype=bool)
    t=np.where(I,1.,0.)
    for _ in range(3000):
        t2=q*(A@t); t2=np.minimum(t2,t2.T); t2[I]=1
        if abs(t2-t).max()<1e-12: break
        t=t2
    X=np.zeros((n,n))
    At=A@t
    for it in range(3000):
        g=.2*((A*t).sum(1)+beta*(A*X).sum(1))
        X2=.25*At+q*(A@X+At*g[:,None])
        X2=np.minimum(X2,X2.T)
        Q=g+.8*(.25*(A*t).sum(1)+q*(A*X).sum(1))+q*(2/3)*(A*t).sum(1)*g
        X2[I]=Q
        if X2.max()>1e3: return t,None,None
        if abs(X2-X).max()<1e-10: X=X2;break
        X=X2
    # final: face p=(x,y), epsilon_p=0, <Ny,My> constant
    Xp=.25*(At-1)+q*((A@X)-X[I][None,:]+At*g[:,None])
    Xp=np.where(A>0,np.minimum(Xp,Xp.T),0)
    return t,X,Xp.max()
if __name__=="__main__":
    for b in map(float,sys.argv[1].split(',')):
        t,X,xp=solve(b)
        if X is None: print(b,"diverges"); continue
        o=~np.eye(n,dtype=bool)
        print(b,"tau adj %.4f nonadj %.4f"%(t[A>0].max(),t[(A==0)&o].max()),"X adj %.4f non %.4f diag %.4f"%(X[A>0].max(),X[(A==0)&o].max(),np.diag(X).max()),"X' %.4f row %.4f"%(xp,6*b*b*xp))
