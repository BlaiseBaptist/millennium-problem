import sys,glob,math
# columns after tag(6)+m: Qre Qim then per copy: p1 p2 p3 s30 s31 g3 gd mx
def tau(x):
    n=len(x);m=sum(x)/n;c0=sum((a-m)**2 for a in x)/n
    if c0==0: return 0
    t=.5
    for k in range(1,n//2):
        t+=sum((x[i]-m)*(x[i+k]-m) for i in range(n-k))/(n-k)/c0
        if k>5*t: break
    return t
def jk(rows,f,nb=10):
    n=len(rows)//nb; bl=[[sum(r[c] for r in rows[b*n:(b+1)*n])/n for c in range(len(rows[0]))] for b in range(nb)]
    tot=[sum(b[c] for b in bl)/nb for c in range(len(rows[0]))]
    v=f(tot); js=[f([(tot[c]*nb-b[c])/(nb-1) for c in range(len(tot))]) for b in bl]; mj=sum(js)/nb
    return v,math.sqrt((nb-1)/nb*sum((j-mj)**2 for j in js))
D={};P={};SF={}
for f in sys.argv[1:]:
    for l in open(f):
        if l[:2] not in ('m,','p,','s,'): continue
        a=l.strip().split(',')
        k=tuple(float(x) for x in a[1:7])
        if a[0]=='m': D.setdefault((k,f),[]).append((lambda z: z if len(z)==20 else z[:10]+[0]+z[10:]+[0])([float(x) for x in a[8:]]))
        if a[0]=='p': P[(k,f)]=a[7:]
        if a[0]=='s': SF[(k,f)]=a[7:]
def xi(s0,s1,L): return math.sqrt(max(s0/s1-1,0))/(2*math.sin(math.pi/L))/L
print("th beta L phi dchi | xi/L(U) xi/L(V) | G3 Gd /p0 (avg) | q2 err | B | Smax | tauS3(U,V) tauQ (in meas) | p0 | pin")
for (k,f) in sorted(D):
    if (k,f) not in P: continue
    r=D[(k,f)];L=k[2]
    rows=[]
    for x in r:
        q=x[0]**2+x[1]**2; rows.append(x+[q,q*q])
    o=[]
    for c in (2,11): o.append(jk(rows,lambda t:xi(t[c+3],t[c+4],L)))
    p0=lambda t:(t[2]+t[3]+t[4]+t[11]+t[12]+t[13])/2
    g3=jk(rows,lambda t:(t[7]+t[16])/2/p0(t)); gd=jk(rows,lambda t:(t[8]+t[17])/2/p0(t)); q2=jk(rows,lambda t:t[20]/p0(t)**2)
    B=jk(rows,lambda t:t[21]/t[20]**2); s0=[jk(rows,lambda t:t[c+3]/p0(t)) for c in (2,11)]
    Y=[jk(rows,lambda t:t[c+8]/p0(t)**2) for c in (2,11)]
    e=lambda v,d=3:f"{v[0]:.{d}f}({v[1]:.{d}f})"
    print(*[f"{z:g}" for z in (k[0],k[1],k[2],k[4],k[5])],'|',e(o[0]),e(o[1]),'| S3',e(s0[0]),e(s0[1]),'|',e(g3,4),e(gd,4),'|',e(q2,5),'|',e(B,2),'| Y',e(Y[0],4),e(Y[1],4),'|',SF[(k,f)][1].split('=')[0],f"{float(SF[(k,f)][1].split('=')[1]):.4f}",'|',*[f"{tau([x[c] for x in rows]):.1f}" for c in (5,14,20)],'|',f"{p0(jk and [sum(z)/len(z) for z in zip(*rows)]):.3f}",'|',' '.join(P[(k,f)][i] for i in (1,2,7,8)) if k[4] else '')
