"""Track GD: D(k, L) = int_0^1 da <I_swapped - I_glued> from the a-runs. Usage: integ.py <csv>... [nb=10] [grid=std] [v=1]"""
import sys,collections
import numpy as np
from an import read,reduce
from nodes import nodes,GR
def table(fs,nb=10,grid=None):
    P=collections.defaultdict(dict)
    for (tag,g,L,k,a,o,c),rows in read(fs).items():
        y=[r for r in rows]; P[tag,g,L,k][a]=reduce2(y,nb)
    return P
def reduce2(rows,nb):
    a=np.array(rows); key=a[:,0]*1000+a[:,1]; out=[]; rp=[]
    for k in np.unique(key):
        b=a[key==k]; b=b[np.argsort(b[:,2])]; m=max(1,len(b)//nb); q=len(b)//m; x=b[:q*m].reshape(q,m,-1).mean(1); out.append(x); rp.append(x.mean(0))
    x=np.concatenate(out); g=x[:,4:11]; s=x[:,11:18]; y=s[:,3]-g[:,3]; Z=np.stack([s[:,2]-g[:,2],s[:,1]-g[:,1],g[:,2]+s[:,2]],1); raw=(y.mean(),y.std(ddof=1)/len(y)**.5); r=raw; f=np.arange(len(y))%4
    if len(y)>=16 and Z.std()>0:
        o=np.zeros(len(y))
        for j in range(4):
            t=f!=j; B=Z[t]-Z[t].mean(0); c=np.linalg.lstsq(B,y[t]-y[t].mean(),rcond=None)[0]; o[~t]=y[~t]-Z[~t]@c
        r=(o.mean(),o.std(ddof=1)/len(o)**.5)
    h=len(y)//len(rp); first=np.array([v[:h//2,14].mean()-v[:h//2,7].mean() for v in out]) if h>1 else np.zeros(1); last=np.array([v[h//2:,14].mean()-v[h//2:,7].mean() for v in out]) if h>1 else np.zeros(1)
    dr=(first-last); rep=np.array([v[14]-v[7] for v in rp])
    return dict(I=r[0],e=r[1],raw=raw,erep=rep.std(ddof=1)/len(rep)**.5 if len(rep)>1 else float('nan'),n=len(a)*a[0,3],drift=(dr.mean(),dr.std(ddof=1)/len(dr)**.5 if len(dr)>1 else 0),d=s[:,6].mean(),cz=max(abs(Z[:,j].mean())/max(Z[:,j].std(ddof=1)/len(y)**.5,1e-30) for j in range(3)))
def integral(p,grid):
    A,W=nodes(*GR[grid]); K=np.array(list(p)); s=0;v=0;vr=0;vp=0;raw=0;miss=0; rows=[]
    for a,w in zip(A,W):
        i=np.argmin(abs(np.log(K/a)))
        if abs(np.log(K[i]/a))>1e-3: miss+=1; continue
        q=p[K[i]]; s+=w*q['I'];v+=(w*q['e'])**2;raw+=w*q['raw'][0];vr+=(w*q['raw'][1])**2;vp+=(w*q['erep'])**2; rows.append((a,w,q))
    return dict(D=s,e=v**.5,raw=raw,eraw=vr**.5,erep=vp**.5,miss=miss,rows=rows,cost=sum(w*q['e']*q['n']**.5 for a,w,q in rows))
if __name__=="__main__":
    op=dict(x.split('=') for x in sys.argv[1:] if '=' in x); fs=[x for x in sys.argv[1:] if '=' not in x]
    for k,p in sorted(table(fs,int(op.get('nb',10))).items()):
        r=integral(p,op.get('grid','std')); print("%-8s %-4s L%-2d k%-8s D = %8.3f +- %.3f (replicas %.3f)  raw %8.3f +- %.3f  missing %d  sum w sd1 %.0f"%(*k,r['D'],r['e'],r['erep'],r['raw'],r['eraw'],r['miss'],r['cost']))
        if 'v' in op:
            for a,w,q in r['rows']: print("     a %.2e  a<I> %8.3f +- %.3f  part %7.3f +- %.3f  sd1 of part %.1f  drift %.2f+-%.2f  z %.1f d %.3f"%(a,a*q['I'],a*q['e'],w*q['I'],w*q['e'],w*q['e']*q['n']**.5,a*q['drift'][0],a*q['drift'][1],q['cz'],q['d']))
