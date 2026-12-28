import collections,math
g=collections.defaultdict(dict);C=collections.defaultdict(list);cells=[]
for l in open('BC.csv'):
    f=l.strip().split(',')
    if f[0]=='cells':cells.append(l.strip())
    elif f[0]=='resp':
        C[(float(f[1]),int(f[2]),f[6],f[7],f[8],f[9])].append((f[11],int(f[5]),[float(x) for x in f[13:]]))
    else: g[(int(f[2]),float(f[1]),f[4],f[7])][f[0]]=[float(x) for x in f[8:]]
def st(x):
    n=len(x);m=sum(x)/n;return m,(sum((y-m)**2 for y in x)/max(n-1,1)/n)**.5
def F(t):return "%.3f(%.3f)"%t
print('\n'.join(cells))
print("C: |3r-1|/2 from mean r; I pairwise P(1|p1)-P(1|p3); order; rough h0 R1mean R1max R3mean R3max ; h1 R1max")
for k in sorted(C):
    v=C[k];r=st([x[2][0] for x in v])
    d={}
    for b,a,x in v:d.setdefault(b,{})[a]=x
    I=[x[1][1]-x[3][1] for x in d.values() if 1 in x and 3 in x]
    print(k,len(v),'r',F(r),'I',F(st(I)) if I else '-','ord',F(st([x[2][7] for x in v])),['%.0f'%st([x[2][8+i] for x in v])[0] for i in range(8)])
print("B")
keys=sorted({k[:3] for k in g})
for d,b,bc in keys:
    sds=[k[3] for k in g if k[:3]==(d,b,bc)]
    for j,R in enumerate(['R1','R2','R3']):
        G=[g[(d,b,bc,s)] for s in sds]
        T=[g[(d,b,'trivial',s)] for s in sds]
        if bc=='trivial':
            print(d,b,bc,R,'box',F(st([x['box'][j] for x in G])),'n',[F(st([x['n%d'%i][j] for x in G])) for i in range(3)]);continue
        H=st([x['shell'][j]-t['shell'][j] for x,t in zip(G,T)])
        rho=(float("nan"),0) if min(abs(x["shell"][j]-t["shell"][j]) for x,t in zip(G,T))<1e-9 else st([(x['box'][j]-t['box'][j])/(x['shell'][j]-t['shell'][j]) for x,t in zip(G,T)])
        pr=[F(st([x['%s%d'%('f' if bc in('face','thermalface') else 'n',i)][j]-t['%s%d'%('f' if bc in('face','thermalface') else 'n',i)][j] for x,t in zip(G,T)])) for i in range(5 if bc in('face','thermalface') else 3)]
        print(d,b,bc,R,'H',F(H),'rho',F(rho),pr)
