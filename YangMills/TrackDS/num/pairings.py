# Independent check of one negative weight of ds.rs, exact, with a different method.
# spin 1: chi_1 = chi_{1/2}^2 - 1. Then every strand has spin 1/2 and each link integral is a sum over noncrossing
# pairings, with epsilon = [[0,1],[-1,0]]: int U^{(x)2m} = sum_{p,q} (Gram^-1)_{pq} eps_p(rows) eps_q(columns).
import sys, itertools
from fractions import Fraction as Fr
def ncp(xs):
    if not xs: return [[]]
    out=[]
    for k in range(1,len(xs),2):
        for a in ncp(xs[1:k]):
            for b in ncp(xs[k+1:]): out.append([(xs[0],xs[k])]+a+b)
    return out
def pair_value(edges):
    # edges: (i,j,s): tensor s*eps_{ij} (eps) or ('d') delta_{ij}; every index occurs twice. Product over loops of a trace.
    adj={}
    for n,(i,j,t) in enumerate(edges): adj.setdefault(i,[]).append(n); adj.setdefault(j,[]).append(n)
    used=set(); val=1
    for n in range(len(edges)):
        if n in used: continue
        M=((1,0),(0,1)); i0=edges[n][0]; cur=i0; m=n
        while True:
            used.add(m); i,j,t=edges[m]
            if i==cur: T=((0,1),(-1,0)) if t=='e' else ((1,0),(0,1)); nxt=j
            else: T=((0,-1),(1,0)) if t=='e' else ((1,0),(0,1)); nxt=i
            M=tuple(tuple(sum(M[a][c]*T[c][b] for c in (0,1)) for b in (0,1)) for a in (0,1)); cur=nxt
            r=[k for k in adj[cur] if k not in used]
            if not r: break
            m=r[0]
        assert cur==i0; val*=M[0][0]+M[1][1]
    return val
def inv(G):
    n=len(G); A=[[Fr(x) for x in r]+[Fr(i==j) for j in range(n)] for i,r in enumerate(G)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]!=0); A[c],A[p]=A[p],A[c]; f=A[c][c]; A[c]=[x/f for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]!=0: f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    return [r[n:] for r in A]
cache={}
def gi(m):
    if m not in cache:
        P=ncp(list(range(m))); cache[m]=(P,inv([[pair_value([(i,j,'e') for i,j in p]+[(i,j,'e') for i,j in q]) if m else 1 for q in P] for p in P]))
    return cache[m]
def weight(faces):
    if not faces: return Fr(1)
    # faces: list of 4-cycles of sites. strands: for each face and each side.
    link={}; 
    for f,c in enumerate(faces):
        for k in range(4):
            a,b=c[k],c[(k+1)%4]; l=(min(a,b),max(a,b)); link.setdefault(l,[]).append((f,k,a<b))
    if any(len(s)%2 for s in link.values()): return Fr(0)
    # index names: (f,k,'a') at the first site of side k, (f,k,'b') at its second site. matrix element D(g)_{ab}
    # g=U: U_ab. g=U^-1: (U^-1)_{ab} = sum eps_{ai} U_{ji} eps_{bj}-type identity: U^-1 = eps^T U^T eps, checked below.
    sites={}
    for l,ss in link.items():
        for end in (0,1): sites.setdefault(l[end],[]).append((l,end))
    tens=[]
    for s,ls in sites.items():
        lab=[(l,e) for l,e in ls]; fixed=[]
        for f,c in enumerate(faces):
            for k in range(4):
                if c[(k+1)%4]==s: fixed.append(((f,k,'b'),(f,(k+1)%4,'a'),'d'))
        T={}
        for ch in itertools.product(*[range(len(gi(len(link[l]))[0])) for l,e in ls]):
            E=list(fixed)
            for (l,e),q in zip(ls,ch):
                P=gi(len(link[l]))[0][q]; nm=[]
                for n,(f,k,fw) in enumerate(link[l]):
                    # row index of U sits at the low site
                    phys=(f,k,'a') if (fw==(e==0)) else (f,k,'b')
                    if fw: nm.append(phys)
                    else:
                        aux=(f,k,'x',e); nm.append(aux)
                        # (U^-1)_{ab} = sum_{ij} eps_{ai} U_{ji}... : (U^-1)_{ab} = sum eps_{i a} eps_{j b} U_{j... } with U_{ji}: j at low site pairs with b
                        # exact identity: (U^-1)_{ab} = U'_{ba} where U' = eps U eps^-1 , so = sum eps_{b j} U_{j i} eps_{a i}
                        E.append((phys,aux,'e'))
                E+= [(nm[i],nm[j],'e') for i,j in P]
            v=pair_value(E)
            if v: T[ch]=Fr(v)
        tens.append((lab,T))
    # absorb Gram inverse in the end=1 index, then contract
    def contract(A,B):
        la,TA=A; lb,TB=B; com=[x for x in la if x in lb]; ia=[la.index(x) for x in com]; ib=[lb.index(x) for x in com]
        fa=[i for i in range(len(la)) if la[i] not in com]; fb=[i for i in range(len(lb)) if lb[i] not in com]; ix={}
        for k,v in TB.items(): ix.setdefault(tuple(k[i] for i in ib),[]).append((tuple(k[i] for i in fb),v))
        R={}
        for k,v in TA.items():
            for r,w in ix.get(tuple(k[i] for i in ia),()):
                t=tuple(k[i] for i in fa)+r; R[t]=R.get(t,0)+v*w
        return ([la[i] for i in fa]+[lb[i] for i in fb],{k:v for k,v in R.items() if v})
    new=[]
    for lab,T in tens:
        for l,e in list(lab):
            if e==1:
                G=gi(len(link[l]))[1]; M=([(l,1),(l,'j')],{(i,j):G[j][i] for i in range(len(G)) for j in range(len(G)) if G[j][i]}); lab,T=contract((lab,T),M)
        new.append(([l for l,e in lab],T))
    cur=new.pop(0)
    while new:
        i=max(range(len(new)),key=lambda i:3*sum(x in cur[0] for x in new[i][0])-len(new[i][0])); cur=contract(cur,new.pop(i))
    return cur[1].get((),Fr(0))
def face(tok,dims,per):
    n,ab=tok[:-2],tok[-2:]; x=[int(c) for c in n]; a,b=('xyzt'.index(c) for c in ab)
    def up(y,k): z=list(y); z[k]+=1; z[k]=z[k]%dims[k] if per else z[k]; return z
    return [tuple(v) for v in (x,up(x,a),up(up(x,a),b),up(x,b))]
def W(txt,dims=None,per=False):
    fs=[(face(t.split(':')[0],dims,per),int(t.split(':')[1])) for t in txt.split()]
    one=[f for f,n in fs if n==1]; two=[f for f,n in fs if n==2]; assert len(one)+len(two)==len(fs); tot=Fr(0)
    for ch in itertools.product((0,1),repeat=len(two)):
        tot+=(-1)**(len(two)-sum(ch))*weight(one+[f for f,c in zip(two,ch) if c for _ in (0,1)])
    return tot
cube='000xy:%d 001xy:%d 000xz:%d 010xz:%d 000yz:%d 100yz:%d'
print('cube 1/2',W(cube%((1,)*6)),'expected 1/16'); print('cube 1',W(cube%((2,)*6)),'expected 1/81')
for line in open(sys.argv[1]):
    if line.startswith('box [2, 2, 1, 1]'): st=1
    if line.startswith('  smallest F=24'): print('projective plane, 24 plaquettes:',W(line.split(': ',1)[1]))
    if line.startswith('  F=18 W=-1/1119744'): print('hypercube, 18 plaquettes:',W(line.split(': ',1)[1]),flush=True)
