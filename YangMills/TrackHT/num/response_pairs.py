import sys,collections
C=collections.defaultdict(dict)
for fn in sys.argv[1:]:
  for l in open(fn):
    f=l.strip().split(',')
    if f[0]=='resp':C[(float(f[1]),int(f[2]),int(f[3]),f[6],float(f[7]),f[8],f[9],f[11])][int(f[5])]=[float(x) for x in f[13:]]
P=collections.defaultdict(list)
for k,d in sorted(C.items()):
    if 1 in d and 3 in d:
        # max over axes of |change of P(axis)|, max change of mean colour share, max cell R1 without / with pin
        a,b=d[1],d[3]
        P[k[:-1]].append((max(abs(a[1+i]-b[1+i]) for i in range(3)),max(abs(a[4+i]-b[4+i]) for i in range(3)),a[9],max(a[13],b[13]),a[7]))
for k,v in P.items():print(k,'dP',['%.3f'%x[0] for x in v],'dshare',['%.3f'%x[1] for x in v],'maxR1 %.0f pinned %.0f ord %.2f'%tuple(sum(x[i] for x in v)/len(v) for i in(2,3,4)))
