import sys,math,collections
g=collections.defaultdict(list)
for l in open(sys.argv[1]):
    f=l.strip().split(',')
    if f[0]!='resp':continue
    g[(float(f[1]),int(f[2]),int(f[3]),int(f[4]),f[6],f[7],f[8],f[9])].append((f[10],f[5],float(f[13]),float(f[20])))
def st(x):
    n=len(x);m=sum(x)/n
    return "%.3f(%.3f)"%(m,(sum((y-m)**2 for y in x)/max(n-1,1)/n)**.5)
for k in sorted(g):
    v=g[k];print(k,len(v),'all',st([x[2] for x in v]),'cold',st([x[2] for x in v if x[0]=='cold']),'hot',st([x[2] for x in v if x[0]=='hot'] or [0]),'order',st([x[3] for x in v]))
