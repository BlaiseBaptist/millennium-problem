"""Track GD: reduce the rows of gd. For each point: dD/dkappa = <H_swapped - H_glued> and dD/da-type integrand <I_s - I_g>, with control variates fitted on the blocks.
Error: replicas x blocks are binned in time (nb bins per replica), scatter over all bins."""
import csv,sys,collections,os,gzip
os.environ.setdefault('VECLIB_MAXIMUM_THREADS','2')
import numpy as np
def read(fs,tag=None):
    R=collections.defaultdict(list)
    for f in fs:
        for r in csv.reader(gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
            if len(r)!=25 or (tag and r[0]!=tag): continue
            R[(r[0],r[1],int(r[2]),r[3],float(r[4]),int(r[5]),int(r[6]))].append([float(x) for x in r[7:]])
    return R
def reduce(rows,nb=10,cv=True,col=0):
    a=np.array(rows); key=a[:,0]*1000+a[:,1]; n=a[0,3]; out=[]
    for k in np.unique(key):
        b=a[key==k]; b=b[np.argsort(b[:,2])]; m=max(1,len(b)//nb); q=len(b)//m
        out.append(b[:q*m].reshape(q,m,-1).mean(1))
    x=np.concatenate(out); g=x[:,4:11]; s=x[:,11:18]; tot=len(a)*n*(a[0,4] if False else 1) # columns: seed rep block n | H z1 z2 I Ps Pt d | same
    y=s[:,col]-g[:,col]; Z=np.stack([s[:,1]-g[:,1],s[:,2]-g[:,2],s[:,1]+g[:,1],s[:,2]+g[:,2]],1)
    def st(v): return v.mean(),v.std(ddof=1)/np.sqrt(len(v))
    raw=st(y); r=raw
    if cv and len(y)>12:
        # cross-fitted in 4 groups: no bias from the fit
        o=np.zeros(len(y)); f=np.arange(len(y))%4
        for j in range(4):
            t=f!=j; B=Z[t]-Z[t].mean(0); c=np.linalg.lstsq(B,y[t]-y[t].mean(),rcond=None)[0]; o[~t]=y[~t]-Z[~t]@c
        r=st(o)
    ga=st(g[:,col]); zz=[st(Z[:,j]) for j in range(4)]
    return dict(D=r[0],e=r[1],raw=raw[0],eraw=raw[1],eg=ga[1],tot=tot,nb=len(y),z=max(abs(z[0]/max(z[1],1e-30)) for z in zz),Ps=st(g[:,4]),Pt=st(g[:,5]),PsB=st(s[:,4]),PtB=st(s[:,5]),d=s[:,6].mean(),I=st(s[:,3]-g[:,3]))
if __name__=="__main__":
    fs=[f for f in sys.argv[1:] if '=' not in f]; op=dict(x.split('=') for x in sys.argv[1:] if '=' in x)
    for k,v in sorted(read(fs,op.get('tag')).items()):
        r=reduce(v,int(op.get('nb',10))); print("%-6s %s L%d k%s a%.3g or%d c%d  dD %9.3f +- %.3f raw %9.3f +- %.3f  eH %.3f | sd1 %.0f raw %.0f | I %.3f+-%.3f | P %.6f(%.1e) %.6f d %.3f z/err %.1f n%d"%(*k,r['D'],r['e'],r['raw'],r['eraw'],r['eg'],r['e']*(r['tot']*(k[5]+1))**.5,r['eraw']*(r['tot']*(k[5]+1))**.5,*r['I'],r['Ps'][0],r['Ps'][1],r['PsB'][0],r['d'],r['z'],r['nb']))
