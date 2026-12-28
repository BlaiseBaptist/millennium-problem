# 2D torus of area A=L*S: Z = sum_r lam_r^A.  defect = 2 log Z(A) - log Z(2A), exact character sums
import numpy as np
from scipy.special import ive
def scan(name,lam,betas,As):
    for A in As:
        F=[]
        for b in betas:
            l=lam(b); x=l/l[0]
            F.append(2*np.log(np.sum(x**A))-np.log(np.sum(x**(2*A))))
        F=np.array(F); d=np.diff(F)
        print(name,"A",A,"F(end) %.5f"%F[-1],"min dF %.3e"%d.min(),"at beta %.3f"%betas[d.argmin()])
b=np.linspace(0.001,40,4000)
scan("SU2",lambda b: ive(np.arange(1,400),b),b,[2,8,32,128])
for N in (2,3,4,5):
    k=np.arange(N)
    def lam(b,N=N):
        w=np.exp(-b*(1-np.cos(2*np.pi*k/N))); return np.array([np.mean(w*np.cos(2*np.pi*k*r/N)) for r in range(N)])
    scan("Z%d"%N,lam,b,[2,8,32,128])
# finite nonabelian: (class sizes, character table, action char)
s3=(np.array([1,3,2]),np.array([[1,1,1],[1,-1,1],[2,0,-1]]),2)
q8=(np.array([1,1,2,2,2]),np.array([[1,1,1,1,1],[1,1,1,-1,-1],[1,1,-1,1,-1],[1,1,-1,-1,1],[2,-2,0,0,0]]),4)
for nm,(cs,ch,f) in dict(S3=s3,Q8=q8).items():
    def lam(b):
        w=cs*np.exp(-b*(1-ch[f]/ch[f][0]))/cs.sum()
        return (ch@w)/ch[:,0]
    scan(nm,lam,b,[2,8,32,128])
# 4D box L=1,S=(2,1,1), Z2
q=np.exp(-4*np.linspace(0,5,50001))
F=np.log(8)+6*np.log1p(q)-np.log(1+6*q+q*q)-2*np.log(1+6*q*q+q**4)
i=F.argmax(); print("Z2 1x2x1x1 max F-log8",F[i]-np.log(8),"beta",np.linspace(0,5,50001)[i],"end",F[-1]-np.log(8))
