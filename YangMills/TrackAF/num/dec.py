import sys
for f in sys.argv[1:]:
    v=[]
    for l in open(f):
        a=l.split(',')
        if a[0]=='m': x=[float(z) for z in a[1:]]; v.append((x[7],x[8],(x[9]+x[10]+x[11]+x[18]+x[19]+x[20])/2))
    n=len(v)
    if n: 
        w=n//10; print(f[4:44],n,'|Q|/p0 by tenths',[round(sum((q[0]**2+q[1]**2)**.5/q[2] for q in v[i*w:(i+1)*w])/w,3) for i in range(10)])
