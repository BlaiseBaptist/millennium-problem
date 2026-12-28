"""Track S3: size of the electric (spin-network) basis on an a x b slice of 3D SU(2), for the curve weights F_kappa. An ESTIMATE of cost, not a bound.
Sum over gauge invariant spin networks of prod_l x_n = integral over one class angle per site of prod_links sum_n x_n chi_n(t) chi_n(t').
Optimistic cut: electric weight w_n^2 (two time steps, no magnetic term), E_c = mean + 2.6 sd (0.5%). Realistic cut: E_c scaled from the published
certificate (2 x 2 slice, beta = 1.8, E <= 10, where the optimistic cut is 4): 2.5 times the optimistic one.
Number of states with E <= E_c by the saddle point min_q [log G(q) - E_c log q], a slight overcount (checked against exact 2 x 2 counts).
Usage: states.py <weights dir>"""
import sys,math,numpy as np
M=10; th=np.pi*np.arange(1,M+1)/(M+1); ms=2/(M+1)*np.sin(th)**2      # exact quadrature for chi up to n = M-1
chi=np.array([np.sin((n+1)*th)/np.sin(th) for n in range(M)])
def G(a,b,x):
    """log of the network sum on a periodic a x b slice; a <= 4 by transfer in b"""
    K=(chi.T*x)@chi; s=np.sqrt(ms); S=s[:,None]*K*s[None,:]
    if a==1: R=np.array([K[i,i] for i in range(M)])
    idx=np.indices((M,)*a).reshape(a,-1); d=np.ones(idx.shape[1])
    for i in range(a): d=d*K[idx[i],idx[(i+1)%a]]                       # ring links (a = 2: two links between neighbours)
    N=M**a
    if N<=3000:
        T=S
        for _ in range(a-1): T=np.kron(T,S)
        r=np.sqrt(np.abs(d)); sg=np.sign(d); A=T*d[None,:]; mx=np.abs(A).max()*N; A=A/mx; P=np.linalg.matrix_power(A,b); return b*math.log(mx)+math.log(abs(np.trace(P)))
    v=np.ones(N); lam=0
    for _ in range(60):                                                # top eigenvalue only (long strip)
        u=(v*d).reshape((M,)*a)
        for i in range(a): u=np.moveaxis(np.tensordot(S,u,(1,i)),0,i)
        u=u.ravel(); lam=np.linalg.norm(u); v=u/lam
    return b*math.log(lam)
def geo(q): return q**np.arange(M)
YS=np.linspace(.05,3.5,24); TAB={}
def nstates(key,f,E):
    if key not in TAB: TAB[key]=np.array([f(geo(math.exp(-y))) for y in YS])
    y=np.linspace(.05,3.5,2000); return float((np.interp(y,YS,TAB[key]+0*YS)+E*y).min())
def cut(f,w,t):
    n=np.arange(M); h=.02; g=[f(w**t*np.exp(s*h*n)) for s in (-1,0,1)]; m=(g[2]-g[0])/(2*h); v=(g[2]-2*g[1]+g[0])/h**2; return m+2.6*math.sqrt(max(v,0))
def weights(lf):
    N=len(lf); t=(np.arange(N)+.5)*np.pi/N; f=np.exp(lf); c=[(f*np.sin((j+1)*t)*np.sin(t)).sum()/(j+1) for j in range(M)]; return np.array(c)/c[0]
if __name__=="__main__":
    f22=lambda x:G(2,2,x)
    print("check 2x2: E<=4, 6, 10, 12: saddle %s, exact 35 147 2093 6663"%[round(math.exp(nstates('c',f22,E))) for E in (4,6,10,12)])
    t=(np.arange(4096)+.5)*np.pi/4096; W=weights(1.8*(np.cos(t)-1)); print("Wilson 1.8, 2x2: optimistic cut %.1f"%cut(f22,W,2))
    # per site free energy: 3 x 3, 3 x 6 exactly traced; larger slices from the 3-wide strip per site
    print("kappa | slice: log10 states optimistic / realistic")
    for k in ("1","1.4","1.8","2.2","2.6","3","3.5","4","5","6","8"):
        w=np.maximum(weights(np.loadtxt(f"{sys.argv[1]}/s{k}")),0); o=f"{k:4s}"
        for a,b in ((2,4),(3,3),(3,6),(4,8),(6,12),(8,16)):
            if a<=3: f=lambda x:G(a,b,x)
            else: f=lambda x:G(3,6,x)*a*b/18
            E=cut(f,w,2); o+=" | %dx%d %5.1f / %5.1f"%(a,b,nstates((a,b),f,E)/math.log(10),nstates((a,b),f,2.5*E)/math.log(10))
        print(o)
