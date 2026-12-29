"""Track NM: D(f, L) from the S rows of nm.rs. Usage: an_swap.py <csv>... [-b]
Per lane and cycle: x = mean of the integrals of H ds on the way up and down, bin by bin in s, minus fitted control variates (coefficients per bin from all lanes of the same run
except the lane itself, so the fit does not bias x). Error: scatter over lanes (all cycles of a lane averaged), so autocorrelation is included."""
import csv,sys,math,collections,os
os.environ.setdefault('OMP_NUM_THREADS','1'); os.environ.setdefault('VECLIB_MAXIMUM_THREADS','1')
import numpy as np
R=collections.defaultdict(dict)
for f in [a for a in sys.argv[1:] if a[0]!='-']:
    for r in csv.reader(open(f)):
        if r and r[0]=="S":
            try: v=np.array(r[9:],float).reshape(32,5)
            except ValueError: continue
            R[r[1],int(r[2]),int(r[3]),int(r[4])][r[5],r[6],int(r[7]),int(r[8])]=v
def ana(d):
    ks=[k[:3] for k in d if k[3]==0 and k[:3]+(1,) in d]
    X=np.array([(d[k+(0,)]+d[k+(1,)])/2 for k in ks]) # both rows hold sum H ds with ds > 0
    Y=np.array([(d[k+(1,)]-d[k+(0,)])/2 for k in ks]); lane=[k[:2] for k in ks]; L=sorted(set(lane)); idx=np.array([L.index(l) for l in lane])
    raw=X[:,:,0].sum(1); out=np.zeros(len(ks)); 
    G=idx%8 if len(L)>=8 else idx
    for g in set(G):
        tr=G!=g; te=~tr
        for b in range(32):
            A=X[tr,b,1:]; y=X[tr,b,0]; B=A-A.mean(0); c=np.linalg.solve(B.T@B+1e-12*np.eye(4),B.T@(y-y.mean())) if tr.sum()>12 else np.zeros(4)
            out[te]+=X[te,b,0]-X[te,b,1:]@c
    def st(v):
        m=np.array([v[idx==i].mean() for i in range(len(L))]); return m.mean(),m.std(ddof=1)/math.sqrt(len(m))
    return st(out),st(raw),st(Y[:,:,0].sum(1)),len(L),len(ks),X,out.std(ddof=1)
if __name__=="__main__":
    for k in sorted(R):
        a,r,w,n,c,X,sd=ana(R[k]); print("%-9s d=%d L=%d M=%d  D = %.3f +- %.3f   raw %.3f +- %.3f   dissipated %.3f +- %.3f   lanes %d cycles %d sd/cycle %.2f  cv means/err max %.1f"%(*k,*a,*r,*w,n,c,sd,max(abs(X[:,b,j].sum()/math.sqrt((X[:,b,j]**2).sum())) for b in range(32) for j in range(1,5))))
        if "-b" in sys.argv: print("  bin mean H ds:"," ".join("%.0f"%x for x in X[:,:,0].mean(0))); print("  bin sd:"," ".join("%.2f"%x for x in X[:,:,0].std(0)))
