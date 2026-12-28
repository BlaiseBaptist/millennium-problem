import numpy as np, itertools, math
def h(L):
    n=2*L; s1=np.sin(np.pi*np.arange(n)/n)**2
    s=(s1[:,None,None]+s1[None,:,None]+s1[None,None,:]).ravel(); s=s[1:]
    w=2*np.arcsinh(np.sqrt(s)); x=L*w/2
    return 9*math.log(2)+6*np.sum(np.log1p(2/(np.exp(2*x)-1)))
for L in [1,2,3,4,5,6,8,12,16,32]: print(L, h(L), h(2*L)-h(L), (h(2*L)-h(L))*L*L)
def logdetM(N):
    sites=list(itertools.product(*[range(k) for k in N]))
    def sh(x,m): y=list(x); y[m]=(y[m]+1)%N[m]; return tuple(y)
    free={}
    for x in sites:
        for m in range(4):
            tree=all(x[k]==0 for k in range(m)) and x[m]!=N[m]-1
            spec=x[m]==N[m]-1 and all(x[k]==0 for k in range(4) if k!=m)
            if not tree and not spec: free[(x,m)]=len(free)
    rows=[]
    for x in sites:
        for m in range(4):
            for n in range(m+1,4):
                r=np.zeros(len(free))
                for l,s in [((x,m),1),((sh(x,m),n),1),((sh(x,n),m),-1),((x,n),-1)]:
                    if l in free: r[free[l]]+=s
                rows.append(r)
    A=np.array(rows); V=len(sites); assert len(free)==3*V-3
    return np.linalg.slogdet(A.T@A)[1], V
def ldp(N):
    s=np.zeros(1)
    for k in N: s=(s[:,None]+4*np.sin(np.pi*np.arange(k)/k)[None,:]**2).ravel()
    return np.sum(np.log(s[1:]))
for N in [(1,1,1,2),(1,2,2,2),(2,2,2,2),(2,3,2,3),(2,4,4,4),(3,3,3,4)]:
    a,V=logdetM(N); print(N,a,2*ldp(N)-math.log(V))
