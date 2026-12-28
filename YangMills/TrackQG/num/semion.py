import numpy as np, itertools, sys
from scipy.sparse.linalg import eigsh, LinearOperator
def solve2(rows,rhs,n):            # rows: python ints as bit sets
    piv={}
    for r,b in zip(rows,rhs):
        v=r|(b<<n)
        for p,q in piv.items():
            if v>>p&1: v^=q
        low=v&((1<<n)-1)
        if low==0:
            if v: return None
            continue
        p=(low&-low).bit_length()-1
        for q in list(piv):
            if piv[q]>>p&1: piv[q]^=v
        piv[p]=v
    return [ (piv[p]>>n&1) if p in piv else 0 for p in range(n)]
E=[(1,0,0),(0,1,0),(0,0,1)]
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); neg=lambda a:tuple(-x for x in a)
def bd(i):                          # links (type, offset) of the plaquette with normal i
    j,k=(i+1)%3,(i+2)%3
    return [(j,(0,0,0)),(k,(0,0,0)),(j,E[k]),(k,E[j])]
L=2; idx=lambda t,o:3*((o[0]%L)+L*(o[1]%L)+L*L*(o[2]%L))+t
sites=list(itertools.product(range(L),repeat=3))
def mask(l):
    m=0
    for t,o in l: m^=1<<idx(t,o)
    return m
P=[(i,s) for s in sites for i in range(3)]
C=[mask([(t,add(o,s)) for t,o in bd(i)]) for i,s in P]
par=lambda a:bin(a).count("1")&1
star=[mask([(t,s) for t in range(3)]+[(t,add(s,neg(E[t]))) for t in range(3)]) for s in sites]
def findM():                        # unknown bits: M(p), and star coefficients for each relation
    rows=[];rhs=[];n=576;v=lambda a,l:1<<(24*a+l)
    for a in range(24):
        for b in range(a):
            r=0
            for l in range(24):
                if C[b]>>l&1: r^=v(a,l)
                if C[a]>>l&1: r^=v(b,l)
            rows.append(r);rhs.append(0)
    rel=[([P.index((i,tuple(c%L for c in q))) for i in range(3) for q in (s,add(s,E[i]))],0) for s in sites]
    rel+=[([a for a,(ii,s) in enumerate(P) if ii==i and s[i]==h],mask([(i,s) for s in sites if s[i]==h])) for i in range(3) for h in range(L)]
    for l_,z in rel:
        for l in range(24):
            r=0
            for a in l_: r^=v(a,l)
            for q in range(8):
                if star[q]>>l&1: r^=1<<(n+q)
            rows.append(r);rhs.append(z>>l&1)
        n+=8
    s=solve2(rows,rhs,n)
    return s and [sum(s[24*a+l]<<l for l in range(24)) for a in range(24)]
Mm=findM()
if not Mm: sys.exit("B1' FAIL")
assert all((par(C[a]&Mm[b])^par(C[b]&Mm[a]))==0 for a in range(24) for b in range(24))
# operator (ph,x,z): i^ph X^x Z^z
def mul(A,B): return ((A[0]+B[0]+2*par(A[2]&B[1]))%4,A[1]^B[1],A[2]^B[2])
W=[(par(C[a]&Mm[a]),C[a],Mm[a]) for a in range(24)]
def prod(l):
    r=(0,0,0)
    for a in l: r=mul(r,W[a])
    return r
plane=[mask([(i,s) for s in sites if s[i]==0]) for i in range(3)]
span={0}
for v in star: span|={a^v for a in span}
rows=[];rhs=[]
for s in sites:
    l=[P.index((i,tuple(c%L for c in q))) for i in range(3) for q in (s,add(s,E[i]))]
    ph,x,z=prod(l); assert x==0 and z in span and ph%2==0
    rows.append(sum(1<<a for a in l)); rhs.append(ph//2)
for i in range(3):
    for h in range(L):
        l=[a for a,(ii,s) in enumerate(P) if ii==i and s[i]==h]
        ph,x,z=prod(l); assert x==0 and (z^plane[i]) in span and ph%2==0
        rows.append(sum(1<<a for a in l)); rhs.append(ph//2)
sg=solve2(rows,rhs,24); assert sg is not None
W=[((w[0]+2*s)%4,w[1],w[2]) for w,s in zip(W,sg)]
print("B1' PASS: commuting, cube products 1, plane products (-1)^e on the torus 2^3")
loops=[mask([(i,tuple(h if t==i else 0 for t in range(3))) for h in range(L)]) for i in range(3)]
basis={0}
for c in C: basis|={b^c for b in basis}
basis=np.array(sorted(basis),dtype=np.int64)
pop=lambda a:np.array([bin(int(v)).count("1") for v in a])
def E0(e,m,K,b,n=1):
    sh=0
    for i in range(3):
        if e[i]: sh^=loops[i]
    st=np.sort(basis^sh); N=len(st); zz=24-2*pop(st)
    tw=[0]*24
    for a,(i,s) in enumerate(P):
        if m[i] and all(s[t]==0 for t in range(3) if t!=i): tw[a]=1
    acts=[]
    for a in range(24):
        ph,x,z=W[a]
        to=np.searchsorted(st,st^x); sign=1-2*(pop(st&z)&1)
        acts.append((to,(1j**ph)*sign*(1-2*tw[a])))
    def mv(v):
        v=v.ravel(); r=-K*zz*v+0j
        for to,c in acts: r[to]-=b*c*v
        return r
    w=eigsh(LinearOperator((N,N),matvec=mv,dtype=complex),k=n,which="SA",tol=1e-11,return_eigenvectors=False)
    return np.sort(w)
z3=(0,0,0); m=(0,0,1); bad=0
print("states per sector",len(basis))
for mm,es in ((m,(z3,(0,0,1),(1,0,0),(1,0,1))),(z3,(z3,(0,0,1)))):
    for K,b in ((1.,.5),(1.,.9)):
        for e in es:
            f=tuple((p+q)%2 for p,q in zip(e,mm))
            A=E0(e,mm,K,b)[0];B=E0(f,mm,b,K)[0]; bad=max(bad,abs(A-B))
            print("m",mm,"e",e,"K,b",K,b,"E0 %.8f   dual e"%A,f,"%.8f"%B)
print("B2 max error %.1e"%bad,"PASS" if bad<1e-8 else "FAIL")
ok=True
for b in (.25,.5,.8,.95,1.,1/.95,1/.8,2.,4.):
    d=E0(m,m,1.,b)[0]-E0(z3,m,1.,b)[0]
    ok&= abs(d)<1e-8 if b==1 else (d>0)==(b<1)
    print("b/K = %.3f  E0(e=m) - E0(e=0) = %+.8f"%(b,d))
print("B3","PASS" if ok else "FAIL")
