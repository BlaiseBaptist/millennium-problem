"""Track RT (evidence only). s = [ln g(tuned step, 8) - ln g(f, 16)] / (d ln g / d ln L): excess coarsening of one step in the
logarithm of the length. s > 0 is against the step inequality. Usage: crossover.py crossover.txt [scan files]
Second part: least M for which s <= 0, by interpolation of ln g(8) in kappa along the plain orbit (Track OS data), beta -> infinity."""
import re,math,collections,sys
D=collections.defaultdict(list); pat=r"c ([\d.]+) t2E \S+ gP ([\d.]+)\(([\d.]+)\) gC ([\d.]+)\(([\d.]+)\)"
for l in open(sys.argv[1]):
    h=l.split()
    if len(h)>8 and h[0]!="z":
        for c,*v in re.findall(pat,l): D[h[0],int(h[1]),int(h[2]),float(c)].append(tuple(map(float,v)))
for fn in sys.argv[2:]:
    for l in open(fn):
        m=re.match(r"gf d 4 beta 8 n (\d+) N (\d+):",l)
        if m:
            for c,*v in re.findall(pat,l): D["f",int(m[1]),int(m[2]),float(c)].append(tuple(map(float,v)))
def av(k,i):
    x=D[k]; w=[1/r[i+1]**2 for r in x]; return sum(a*r[i] for a,r in zip(w,x))/sum(w),1/math.sqrt(sum(w))
for c in (0.3,0.35,0.4):
    for i,nm in ((0,"plaq"),(2,"clov")):
        b,z=av(("f",22,16,c),i),av(("f",22,8,c),i); sl=math.log(b[0]/z[0])/math.log(2); o=[]
        for M in (0,1,2,3,5,10):
            if D.get(("g%d"%M,22,8,c)): a=av(("g%d"%M,22,8,c),i); o.append("M%d %+.3f(%.3f)"%(M,math.log(a[0]/b[0])/sl,math.hypot(a[1]/a[0],b[1]/b[0])/sl))
        print("c %.2f %s slope %.2f  "%(c,nm,sl)+"  ".join(o))
K={20:2.7686,21:2.5115,22:2.2543,23:1.9937}; c0=3*math.pi**2/11; P=51/121
pot=lambda k,M:c0*k-P*math.log(1+k)+M*(math.log(k/(1+k))-1/math.log(3+k))
def lag(x,xs,ys): return sum(y*math.prod((x-b)/(a-b) for b in xs if b!=a) for a,y in zip(xs,ys))
if len(sys.argv)>2:
    xs=[K[n] for n in (20,21,22,23)]
    for n in (20,21,22):
        o=[]
        for c in (0.3,0.35,0.4):
            for i in (0,2):
                ys=[math.log(av(("f",q,8,c),i)[0]) for q in (20,21,22,23)]; y=math.log(av(("f",n,16,c),i)[0]); lo,hi=xs[-1]-0.1,K[n]
                for _ in range(60):
                    m=(lo+hi)/2
                    if lag(m,xs,ys)>y: lo=m
                    else: hi=m
                f=lambda M:pot(K[n],M)-pot(lo,M)-math.log(2)
                M=-f(0)/(f(1)-f(0)); o.append("%.2f"%M)
        print("n %d kappa %.2f: least M (c .3 .35 .4, plaq clov): "%(n,K[n])+" ".join(o))
