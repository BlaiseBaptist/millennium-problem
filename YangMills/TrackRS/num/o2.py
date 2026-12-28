# O(2): plain step by Y = log R(f,2N) - log R(f',N); repeat of the O(3)-schedule violation
from math import *
def rd(fn):
    t={}
    for l in open(fn):
        a,b=l.split("|"); a=a.split(); b=b.split(); t[a[0],a[2],a[3],int(a[4])]=(float(b[1]),float(b[2]))
    return t
for fn in ("rows_o2.txt","rows_o2b.txt"):
    t=rd(fn)
    for (r,k,c,N),(v,e) in t.items():
        if c=="p2" and (r,k,"base",2*N) in t:
            w,f=t[r,k,"base",2*N]; s=hypot(e/v,f/w); y=log(w/v); print(fn,"k",k,"N",N,"Y=%+.5f(%.5f) %+.1f sigma"%(y,s,y/s))
t=rd("rows_rep.txt")
for (r,k,c,L),(v,e) in t.items():
    if c=="t5": w,f=t[r,k,"base",2*L]; s=hypot(e,f); print("repeat M=5 k",k,"L",L,"X=%+.4f(%.4f) %+.1f sigma"%(w-v,s,(w-v)/s))
