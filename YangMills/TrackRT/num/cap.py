"""Track RT (evidence only). Pure Python.
1. h(L) = 2F(L,2L,2L,2L) - F(2L,2L,2L,2L), F = (3/2) log V - 3 log det' (fixed box, weak coupling): the step needs h(2L) < h(L).
2. The width below which the cap zeta <= 8 binds: output width of (f^8)^{*4} for f = exp(k (cos t - 1)) equals k."""
import math
def logdet(a,b):  # sum over p != 0 of log(sum 4 sin^2) on a x b^3; the last b-direction is summed exactly
    s=[[4*math.sin(math.pi*i/n)**2 for i in range(n)] for n in (a,b)]; from collections import Counter
    c2=Counter(); 
    for x in s[1]:
        for y in s[1]: c2[round(x+y,12)]+=1
    t=0.0
    for x in s[0]:
        for z,m in c2.items():
            q=x+z
            if q<1e-9: t+=m*2*math.log(b); continue      # prod_{k=1}^{b-1} 4 sin^2(pi k/b) = b^2
            u=math.acosh(1+q/2); t+=m*(b*u+2*math.log1p(-math.exp(-b*u)))
    return t
F=lambda a,b:1.5*math.log(a*b**3)-3*logdet(a,b)
h={L:2*F(L,2*L)-F(2*L,2*L) for L in (1,2,4,8,16,32,64)}
for L in (1,2,4,8,16,32): print("h(%d)-h(%d) = %+.4f   *L^2 = %+.2f"%(2*L,L,h[2*L]-h[L],(h[2*L]-h[L])*L*L))
N=2000; th=[(i+.5)*math.pi/N for i in range(N)]
def width(k,z=8.0):
    w=[math.exp(z*k*(math.cos(t)-1)) for t in th]; c=[]
    for j in range(1,40): c.append(sum(a*math.sin(j*t)*math.sin(t) for a,t in zip(w,th))/j)
    r=[(x/c[0])**4 for x in c]; a=sum(y*(j+1)**2*((j+1)**2-1)/3 for j,y in enumerate(r)); return a/sum(y*(j+1)**2 for j,y in enumerate(r))
lo,hi=0.05,1.0
for _ in range(40):
    m=(lo+hi)/2
    if width(m)<m: lo=m
    else: hi=m
print("cap binds below width %.4f"%lo)
for k in (0.3,0.1,0.03,0.01): print("k %.2f -> at most %.2e"%(k,width(k)))
