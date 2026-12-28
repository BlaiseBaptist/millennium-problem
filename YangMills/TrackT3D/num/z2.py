# exact cost of the twist for Z2 on 2x2x2 by enumeration (24 links, 7 fixed by a gauge tree)
import math
from collections import Counter
idx=lambda c:c[0]%2+2*(c[1]%2)+4*(c[2]%2)
S=[tuple((x>>i)&1 for i in range(3)) for x in range(8)]
def up(c,m): d=list(c); d[m]+=1; return tuple(d)
seen={0}; tree=set(); ch=True
while ch:
    ch=False
    for x in range(8):
        for m in range(3):
            y=idx(up(S[x],m))
            if (x in seen)!=(y in seen): seen|={x,y}; tree.add(3*x+m); ch=True
free=[l for l in range(24) if l not in tree]; assert len(free)==17
pl=[]; stack=[]
for x in range(8):
    for m,n in ((0,1),(0,2),(1,2)):
        mask=0
        for l in (3*x+m,3*idx(up(S[x],m))+n,3*idx(up(S[x],n))+m,3*x+n):
            if l in free: mask^=1<<free.index(l)
        pl.append(mask); stack.append((m,n)==(0,1) and S[x][0]==0 and S[x][1]==0)
C=Counter()
for k in range(1<<17):
    t=s=0
    for mask,q in zip(pl,stack):
        p=1-2*((k&mask).bit_count()&1); t+=p
        if q: s+=p
    C[t,s]+=1
for b in (1,2,3,5,8,14):
    F=math.log(sum(c*math.exp(b*(t-24)) for (t,s),c in C.items())/sum(c*math.exp(b*(t-2*s-24)) for (t,s),c in C.items()))
    print("Z2 2x2x2 beta",b,"F %.4f"%F,"B %.4f"%(b*8*(1-math.cos(math.pi/4))))
