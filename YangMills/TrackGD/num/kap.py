"""Track GD: D(k, L) = D(k0, L) + int_{k0}^k dk' <H_swapped - H_glued> on Gauss-Legendre panels in the width k.
Usage: kap.py nodes <edges> <n per panel> -> node list ; kap.py <csv>... L=.. edges=.. n=.. [grp=su2] [D0=0] -> D at the panel edges"""
import sys,collections
import numpy as np
from an import read,reduce
def gl(ed,n):
    out=[]
    for p,q,m in zip(ed[:-1],ed[1:],n):
        x,w=np.polynomial.legendre.leggauss(m); out.append(((q-p)/2*x+(p+q)/2,w*(q-p)/2))
    return out
name=lambda k:"%.6f"%k
def lagr(x,t): # integrals from the left edge t[0] to t[1] of the interpolating polynomial through nodes x
    n=len(x); V=np.vander(x-t[0],n,increasing=True); r=np.array([(t[1]-t[0])**(j+1)/(j+1) for j in range(n)]); return np.linalg.solve(V.T,r)
class Curve:
    """panel-wise polynomial through the measured derivatives; value and covariance at any width"""
    def __init__(s,fs,L,ed,n,grp='su2',D0=0.,e0=0.,nb=10,tags=None):
        R=collections.defaultdict(list)
        for (tag,g,l,k,a,o,c),rows in read(fs).items():
            if g==grp and l==L and a==1 and (tags is None or tag in tags): R[float(k) if not k.startswith('wil') else k]+=[[x[0]+1000*o]+x[1:] for x in rows]
        s.ed=list(ed); s.P=[]; s.D0=D0; s.e0=e0; s.k=[];s.v=[];s.e=[];s.miss=[];s.q=[]
        for x,w in gl(ed,n):
            i=[]
            for k in x:
                m=[r for r in R if isinstance(r,float) and abs(r-k)<2e-6]
                if not m: s.miss.append(k); s.k.append(k);s.v.append(0.);s.e.append(0.); i.append(len(s.k)-1); continue
                q=reduce(R[m[0]],nb); s.k.append(k);s.v.append(q['D']);s.e.append(q['e']);s.q.append((k,q)); i.append(len(s.k)-1)
            s.P.append((x,i))
        s.v=np.array(s.v);s.e=np.array(s.e)
    def w(s,k):
        w=np.zeros(len(s.k))
        for j,(x,i) in enumerate(s.P):
            a,b=s.ed[j],s.ed[j+1]
            if k<=a: break
            w[i]+=lagr(x,(a,min(b,k)))
        return w
    def D(s,k): w=s.w(k); return s.D0+w@s.v,(s.e0**2+((w*s.e)**2).sum())**.5
if __name__=="__main__":
    if sys.argv[1]=="nodes": print(",".join(name(k) for x,w in gl([float(x) for x in sys.argv[2].split(',')],[int(x) for x in sys.argv[3].split(',')]) for k in x)); sys.exit()
    op=dict(x.split('=') for x in sys.argv[1:] if '=' in x); fs=[x for x in sys.argv[1:] if '=' not in x]; ed=[float(x) for x in op['edges'].split(',')]; n=[int(x) for x in op['n'].split(',')]
    c=Curve(fs,int(op['L']),ed,n,op.get('grp','su2'),float(op.get('D0',0))); print("missing",[round(x,4) for x in c.miss])
    for k,q in c.q: print("  k %.4f  dD/dk %8.3f +- %.3f  sd1 %.0f  z/err %.1f  P %.5f d %.3f"%(k,q['D'],q['e'],q['e']*q['tot']**.5,q['z'],q['Ps'][0],q['d']))
    for e in ed: print("  D(%.4f) = %.3f +- %.3f"%(e,*c.D(e)))
