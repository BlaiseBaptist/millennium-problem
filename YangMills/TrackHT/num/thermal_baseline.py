import collections
g=collections.defaultdict(dict)
for l in open('BC.csv'):
    f=l.strip().split(',')
    if f[0] not in('cells','resp'):g[(int(f[2]),float(f[1]),f[4],f[7])][f[0]]=[float(x) for x in f[8:]]
print('thermalface minus thermal, by distance; H; box ratio')
for d,b in sorted({k[:2] for k in g}):
  for j in (0,1,2):
    ks=[k for k in g if k[:3]==(d,b,'thermalface')];o=[]
    for i in ['f0','f1','f2','f3','f4','shell','box']:
      v=[g[k][i][j]-g[(d,b,'thermal',k[3])][i][j] for k in ks];m=sum(v)/len(v);o.append((m,(sum((x-m)**2 for x in v)/(len(v)-1)/len(v))**.5))
    print(d,b,'R%d'%(j+1),['%.3f(%.3f)'%x for x in o])
for k in sorted(g):
  if k[1]==20.26 and k[2] in('thermal','trivial'):print(k,{i:v[1] for i,v in g[k].items()})
