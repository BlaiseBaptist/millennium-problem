"""Track NM, Test B: s(N) and its limit. Usage: an_b.py <G rows of tn.rs/nm.rs>... -- <gf.rs rows>...
s = log(L*/(bN)), g_n(L*) = g_(n+1)(N); ln g_n: weighted quadratic in ln L through the measured L in [0.4 bN, bN]. Fit s = s_inf + slope/N^p.
Errors: scatter of independent chains; all means resampled together (plaquette and clover fully correlated), so sizes shared by several N are treated correctly."""
import sys,csv,math,collections
import numpy as np
i=sys.argv.index("--"); D=collections.defaultdict(lambda: collections.defaultdict(list))
# step error of the old TN rows removed (flowstep.py); NOCORR=1 leaves it in
import os; COR={} if os.environ.get('NOCORR') else {(r[0],int(r[1])):[float(x) for x in r[2:]] for r in csv.reader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'flowstep_corr.csv')))}
for f in sys.argv[1:i]:
    for r in csv.reader(open(f)):
        if r and r[0]=="G": q=COR.get((r[1],int(r[2])),[1]*7) if "TrackTN" in f else [1]*7; D[r[1],int(r[2])][f,r[3],r[4]].append((float(r[5]),[float(x)*y for x,y in zip(r[6:13],q)]))
for f in sys.argv[i+1:]:
    for r in csv.reader(open(f)):
        if r and r[0]=="3" and r[1]=="8": D["t"+r[2],int(r[3])][f,r[4],r[6]].append((float(r[5][1:]) if r[5][0]=="m" else 1.,[float(x) for x in r[7:18]]))
S={}
for k,ch in D.items():
    m=np.array([np.average([v for _,v in c],axis=0,weights=[w for w,_ in c]) for c in ch.values()]); W=np.array([sum(w for w,_ in c) for c in ch.values()]); mu=np.average(m,axis=0,weights=W); n=len(m)
    S[k]=(np.log(mu),np.sqrt(((W[:,None]*(m-mu))**2).sum(0)*n/(n-1))/W.sum()/mu)
rng=np.random.default_rng(1)
def sN(Y,f,g,b,N,j):
    Ls=sorted(L for w,L in S if w==f and .4*b*N<=L<=b*N); x=np.log(np.array(Ls)/(b*N)); y=np.array([Y[f,L][j] for L in Ls]); w=1/np.hypot([S[f,L][1][j] for L in Ls],.003)
    c=np.polyfit(x,y,2,w=w); t=Y[g,N][j]; z=-.15
    for _ in range(40): z-=np.clip((np.polyval(c,z)-t)/max(.05,2*c[0]*z+c[1]),-.1,.1)
    return z
def run(f,g,b,Ns,cs):
    keys=[k for k in S if k[0] in (f,g)]
    def allv(Y): return {(N,c):[sN(Y,f,g,b,N,1+2*q+d) for d in (0,1)] for N in Ns for c,q in cs.items()}
    v=allv({k:S[k][0] for k in keys}); B=[allv({k:S[k][0]+S[k][1]*rng.normal() for k in keys}) for _ in range(400)]
    sd=lambda h: np.std([h(x) for x in B]); out=[]
    for c in cs: print("  c %.2f"%c," ".join("N=%d %+.3f(%.3f)/%+.3f(%.3f)"%(N,v[N,c][0],sd(lambda x:x[N,c][0]),v[N,c][1],sd(lambda x:x[N,c][1])) for N in Ns))
    err={(N,c,d):max(.002,sd(lambda x:np.mean(x[N,c]) if d==2 else x[N,c][d])) for N in Ns for c in cs for d in (0,1,2)}
    def lim(x,c,d,p=2,ns=Ns): return np.polyfit([n**-p for n in ns],[np.mean(x[n,c]) if d==2 else x[n,c][d] for n in ns],1,w=[1/err[n,c,d] for n in ns])
    def show(c,d,p,ns=Ns):
        h=lim(v,c,d,p,ns); chi=sum(((np.mean(v[n,c]) if d==2 else v[n,c][d])-np.polyval(h,n**-p))**2/err[n,c,d]**2 for n in ns); return h[1],sd(lambda x:lim(x,c,d,p,ns)[1]),chi
    for p in (2,1):
        for c in cs: print("  1/N^%d c %.2f"%(p,c)," ".join(nm+" %+.3f(%.3f) chi2 %.1f"%show(c,d,p) for nm,d in (("P",0),("C",1),("mean",2))))
    s,e,_=show(.3,2,2); c2=[c for c in cs if c!=.3][0]; parts=(abs(show(.3,0,2)[0]-show(.3,1,2)[0])/2,abs(show(.3,2,2,Ns[1:])[0]-s) if len(Ns)>2 else 9,abs(show(c2,2,2)[0]-s)); sy=max(parts); s1,e1,_=show(.3,2,1)
    print("  s_inf %+.3f sigma %.3f sys %.3f (P-C %.3f, no N=6 %.3f, c %.3f): %s; 1/N fit %+.3f(%.3f) %s"%(s,e,sy,*parts,"REFUTED" if s-3*e-sy>0 else "supported" if s+2*e+sy<0 else "undecided",s1,e1,"robust" if s1+2*e1<0 else "not robust"))
A={.3:2,.25:1}; Bc={.3:2,.35:3}
for f,g,b,cs in (("s5_2.75","s5_2.75n",2,A),("s5_4.5","s5_4.5n",2,A),("t19","t20",3,Bc)):
    Ns=[N for N in (6,8,10,12) if (g,N) in S and (f,b*N) in S]; print(f,"sizes",Ns); run(f,g,b,Ns,cs)
for N in (6,8,12):
    a,b=S.get(("u5_2.75n",N)),S.get(("u5_2.75",2*N))
    if a and b: print("U(1) 2.75 N=%d d ln u, c .3 P, C; .25 P, C:"%N," ".join("%+.4f(%.4f)"%(a[0][j]-b[0][j],math.hypot(a[1][j],b[1][j])) for j in (5,6,3,4)))
