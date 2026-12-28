"""Track CN. Do I3 and I4 (see orbit.py) survive the pointwise product of two weights? Random coefficient sequences; evidence only.
No criterion was written down before this run. The last block tests a summation-by-parts proof of I3 (it fails)."""
import random, math
from fractions import Fraction as F
rnd=random.Random(5)
def mult(c,d,M,L):
    e=[0]*(L+1)
    for l in range(1,L+1):
        s=0
        for m in range(1,M+1):
            if c[m]==0: continue
            for n in range(abs(m-l)+1,min(m+l-1,M)+1,2): s+=m*n*c[m]*d[n]
        e[l]=s/l
    return e
def rand(M,mode):
    r=1.0;c=[0,1.0];
    r=rnd.choice([1.0,rnd.random(),10**-rnd.uniform(0,3)])
    for n in range(2,M+1):
        if mode=='lc':
            if rnd.random()<.4: r*=rnd.choice([1,rnd.random(),0.0 if rnd.random()<.3 else 1])
            c.append(c[-1]*r)
    return c
w=9;bad=0
for t in range(20000):
    M=10;c=rand(M,'lc');d=rand(M,'lc') if t%2 else c
    e=mult(c,d,M,2*M-1)
    for l in range(2,2*M-1):
        if e[l]>1e-200:
            q=e[l-1]*e[l+1]/e[l]**2
            if q>1+1e-11: bad+=1; 
            w=min(w,1-q)
            if q>1+1e-11 and bad<4: print('I3 bad',l,q,[round(x,4) for x in c],[round(x,4) for x in d])
print('I3 random bad',bad,'min 1-q',w)
# log c convex in n^2: slopes (log c_{n+1}-log c_n)/(2n+1) nondecreasing
def rI4(M):
    c=[0.0];s=-10**rnd.uniform(-1.5,.7)
    for n in range(1,M):
        c.append(c[-1]+s*(2*n+1)); 
        if rnd.random()<.4: s*=rnd.choice([1,rnd.random()])
    return [0]+[math.exp(x) for x in c]
bad=0;w=9
for t in range(4000):
    M=40
    c=rI4(M);d=rI4(M) if t%2 else c
    if c[M]*M**4>1e-14 or d[M]*M**4>1e-14: continue
    e=mult(c,d,M,14)
    sl=[(math.log(e[n+1])-math.log(e[n]))/(2*n+1) for n in range(1,13) if e[n+1]>1e-9*e[1]]
    for a,b in zip(sl,sl[1:]):
        w=min(w,(b-a)/abs(a)); 
        if b-a<-1e-7*abs(a): bad+=1
print('I4 convex-in-n^2 bad',bad,'min',w)
# summation by parts test
def T(l,m,n): return F(m*n,l) if (l>=1 and m>=1 and n>=1 and abs(m-n)<l<m+n and (l+m+n)%2==1) else 0
neg=0;tot=0
for l in range(2,7):
  for S in range(2,16):
    for U in range(2,16):
      A={}
      for m in range(1,S):
        for n in range(1,U):
          q=T(l,m,n)*T(l,S-m,U-n)-T(l-1,m,n)*T(l+1,S-m,U-n)
          if q: 
            k=(abs(2*m-S),abs(2*n-U)); A[k]=A.get(k,0)+q
      for K in range(S%2,S,2):
        for J in range(U%2,U,2):
          b=sum(v for (k,j),v in A.items() if k<=K and j<=J); tot+=1
          if b<0:
            neg+=1
            if neg<12: print('neg partial',l,S,U,K,J,b)
print('partial sums negative',neg,'of',tot)
