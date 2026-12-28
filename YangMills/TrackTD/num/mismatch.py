"""Track TD: s = [ln g(tuned step, N) - ln g(f, 2N)] / (d ln g / d ln L). s < 0 is the sign the step inequality needs. Usage: mismatch.py gf.txt"""
import re,math,collections,sys
D=collections.defaultdict(list)
for l in open(sys.argv[1]):
    h=l.split()
    if len(h)<8: continue
    for c,*v in re.findall(r"c ([\d.]+) t2E \S+ gP ([\d.]+)\(([\d.]+)\) gC ([\d.]+)\(([\d.]+)\)",l):
        D[h[0],int(h[1]),int(h[2]),float(c)].append(tuple(map(float,v)))
def av(k,i):
    x=D[k]; w=[1/r[i+1]**2 for r in x]; return sum(a*r[i] for a,r in zip(w,x))/sum(w),1/math.sqrt(sum(w))
for n in (12,16,20):
  for N in (4,6):
    for c in (0.3,0.35,0.4):
      if not D[("f",n,2*N,c)]: continue
      o=[]
      for i in (0,2):
        b,z=av(("f",n,2*N,c),i),av(("f",n,N,c),i); sl=math.log(b[0]/z[0])/math.log(2)
        for M in (0,5,20):
          if not D[("g%d"%M,n,N,c)]: continue
          a=av(("g%d"%M,n,N,c),i); o.append("%+.3f(%.3f)"%(math.log(a[0]/b[0])/sl,math.hypot(a[1]/a[0],b[1]/b[0])/abs(sl)))
      print(n,N,c,"slope %.2f"%sl,"plaq M=0,5,20:"," ".join(o[:3])," clover:"," ".join(o[3:]))
