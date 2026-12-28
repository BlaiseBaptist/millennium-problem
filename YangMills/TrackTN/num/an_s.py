"""Track TN: s of one tuned step from the G rows of tn.rs, by the criterion in docs/tracks/TN.md. Usage: an_s.py <out.csv>
s = ln(L*/(2N)), u(f_n, L*) = u(f_(n+1), N), ln u(f_n, .) interpolated quadratically in ln L through sizes (6,8,12) or (8,12,16).
Errors: scatter of the independent replicas (8 per seed), autocorrelation included."""
import csv,sys,math,collections
c0=3*math.pi**2/11; P=51/121
psi=lambda k:c0*k-P*math.log(1+k)
pot=lambda k,M:psi(k)+M*(math.log(k/(1+k))-1/math.log(3+k))
def nxt(k,M):
    lo,hi=1e-6,k
    for _ in range(100):
        m=(lo+hi)/2
        if pot(m,M)>pot(k,M)-math.log(2): hi=m
        else: lo=m
    return lo
margin=lambda k,M:math.log(2)-psi(k)+psi(nxt(k,M))
def load(fn):
    D=collections.defaultdict(lambda: collections.defaultdict(list))
    for r in csv.reader(open(fn)):
        if r[0]=="G": D[r[1],int(r[2])][r[3],r[4]].append((float(r[5]),[float(x) for x in r[6:]]))
    S={}
    for k,ch in D.items():
        m=[]
        for v in ch.values():
            W=sum(w for w,_ in v); m.append((W,[sum(w*x[j] for w,x in v)/W for j in range(7)]))
        W=sum(w for w,_ in m); n=len(m); mu=[sum(w*x[j] for w,x in m)/W for j in range(7)]
        S[k]=(mu,[math.sqrt(sum((w*(x[j]-mu[j]))**2 for w,x in m)*n/(n-1))/W for j in range(7)],int(W*1))
    return S
def root(x,y,t):
    p=lambda z:sum(y[i]*math.prod((z-x[j])/(x[i]-x[j]) for j in range(3) if j!=i) for i in range(3))
    z=x[-1]
    for _ in range(80): z-=max(-.2,min(.2,(p(z)-t)/((p(z+1e-5)-p(z-1e-5))/2e-5)))
    return z
def sval(S,f,g,N,q):
    # q: list of columns averaged (plaquette, clover); returns s, error
    Ls=(6,8,12) if N==6 else (8,12,16); x=[math.log(L) for L in Ls]
    def one(j):
        y=[math.log(S[f,L][0][j]) for L in Ls]; t=math.log(S[g,N][0][j]); z=root(x,y,t)
        d=[root(x,[y[a]+(1e-4 if a==i else 0) for a in range(3)],t)-z for i in range(3)]; d=[v/1e-4*S[f,L][1][j]/S[f,L][0][j] for v,L in zip(d,Ls)]
        d.append((root(x,y,t+1e-4)-z)/1e-4*S[g,N][1][j]/S[g,N][0][j]); return z-math.log(2*N),d
    r=[one(j) for j in q]; n=len(r)
    # plaquette and clover on the same configurations: treated as fully correlated
    return sum(a[0] for a in r)/n, math.sqrt(sum((sum(abs(a[1][i]) for a in r)/n)**2 for i in range(4)))
if __name__=="__main__":
    S=load(sys.argv[1])
    if "-g" in sys.argv:
        for k in sorted(S): print(k[0],k[1],"cfg",S[k][2]," ".join("%.5f(%.5f)"%z for z in zip(S[k][0],S[k][1])))
    for M in (5,10):
        print(f"M = {M}: kappa margin | N=8 c.3 P, C | N=8 c.25 P, C | N=6 c.3 P, C | mean sigma sys 2sig+sys | verdict power")
        for k in ("8","6","4.5","3.5","2.75","2.25","1.75","1.35","1"):
            f,g="s5_"+k,f"s{M}_{k}n"
            try:
                v={(N,c,d):sval(S,f,g,N,[{.2:1,.25:3,.3:5}[c]+d]) for N in (6,8) for c in (.2,.25,.3) for d in (0,1)}
                m={(N,c):sval(S,f,g,N,[{.25:3,.3:5}[c],{.25:4,.3:6}[c]]) for N in (6,8) for c in (.25,.3)}
            except (KeyError,OverflowError,ZeroDivisionError,ValueError) as e: print(k,"incomplete",repr(e)); continue
            s,e=m[8,.3]; sy=max(abs(v[8,.3,0][0]-v[8,.3,1][0])/2,abs(s-m[6,.3][0]),abs(s-m[8,.25][0]))
            ref=all(v[8,c,d][0]>3*v[8,c,d][1] for c in (.25,.3) for d in (0,1)) and s-sy-2*e>0
            mg=margin(float(k),M); f2=lambda *a:" ".join("%+.3f(%.3f)"%v[a[0],a[1],d] for d in (0,1))
            print(f"{k:5s} {mg:.3f} | {f2(8,.3)} | {f2(8,.25)} | {f2(6,.3)} | {s:+.3f} {e:.3f} {sy:.3f} {2*e+sy:.3f} |","REFUTED" if ref else "supported" if s+sy+2*e<0 else "undecided","power" if 2*e+sy<mg else "no power")
    print("U(1), M = 5: kappa, tree ln(k/k'), then d ln u at N (P, C; c = .3 and .25)")
    for k in ("8","4.5","2.75","1.75"):
        for N in (6,8):
            f,g=("u5_"+k,2*N),("u5_"+k+"n",N)
            if f in S and g in S: print(k,N,"%.4f"%math.log(float(k)/nxt(float(k),5))," ".join("%+.4f(%.4f)"%(math.log(S[g][0][j]/S[f][0][j]),math.hypot(S[g][1][j]/S[g][0][j],S[f][1][j]/S[f][0][j])) for j in (5,6,3,4)))
