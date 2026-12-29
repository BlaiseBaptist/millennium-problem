"""Track GD: job list for production, and the predicted errors. sd1 = error x sqrt(sweeps) of dD/dk from the pilots, interpolated in log."""
import numpy as np
from kap import gl,name
from nodes import nodes,GR
PAN={2:([.4,.8,1.2,1.6,2,2.5455,3.5,4.5],[3]*7),4:([1.2,1.5,1.7,1.85,2,2.25,2.75,3.5,4.5],[3]*8),8:([1.8,1.95,2.1,2.25,2.75,3.5,4.5],[3,3,3,3,2,2]),16:([2.05,2.15,2.25,2.4,2.75,3.5,4.5],[2,2,3,3,2,2])}
SD={2:([.4,4.5],[60,15]),4:([1.2,1.5,1.7,1.8,1.9,2,2.25,2.75,4.5],[160,240,320,430,300,150,80,35,13]),8:([1.8,1.9,2,2.1,2.25,2.75,4.5],[1250,1350,810,560,284,126,39]),16:([2,2.25,2.75,4.5],[2250,870,420,200])}
if __name__=="__main__":
    out=[]; seed=1000; T=0
    def job(s,sec):
        global seed,T
        seed+=1; T+=sec; out.append(s+" seed=%d"%seed)
    # hours, measured sweeps per chain, blocks, thermalisation (th0, therm), ms per pair and sweep, pairs per job
    for L,hours,bl,sw,th,ms,mxr in ((2,.05,40,250,(100,300),.0025,256),(4,.2,40,500,(300,400),.036,128),(8,1.7,40,500,(300,600),.57,32),(16,8.1,50,300,(300,600),8.7,4)):
        P=gl(*PAN[L]); k=np.concatenate([p[0] for p in P]); w=np.concatenate([p[1] for p in P]); sd=np.exp(np.interp(k,SD[L][0],np.log(SD[L][1]))); pr=np.where((k>3.5)&(L==16),.6,1.)
        ch=bl*sw; full=ch+4*th[0]+2*th[1]; N=hours*3.6e6/ms/full; n=np.maximum(np.round(N*w*sd*pr/(w*sd*pr).sum()),4).astype(int)
        for e in ([2.25,2.75,3.5,4.5] if L>2 else [4.5]): print("L %d width %.2f predicted error of D %.3f"%(L,e,(((w*sd)**2/(n*ch))[k<e]).sum()**.5))
        print("   chains",dict(zip([round(float(x),3) for x in k],map(int,n))))
        c="blocks=%d sweeps=%d th0=%d therm=%d"%(bl,sw,*th)
        if L<16:
            for part in range(2):
                for i,x in enumerate(k):
                    r=int(n[i]//2 if part else n[i]-n[i]//2)
                    while r>0: q=min(r,mxr); job("tag=K%d grp=su2 L=%d k=%s reps=%d %s"%(L,L,name(x),q,c),q*full*ms/1e3); r-=q
        else:
            keep=(out,T); big=[]; left=n.astype(float).copy(); J=int(np.ceil(n.sum()/4)); frac=left/J
            assert frac.max()<=1; acc=np.zeros(len(k)); cnt=n.copy()
            for j in range(J): # each job takes the four widths that are most behind their share
                acc+=frac; o=[i for i in np.argsort(-acc) if cnt[i]>0][:4]
                for i in o: acc[i]-=1; cnt[i]-=1
                big.append("tag=K16 grp=su2 L=16 k=%s reps=1 %s"%(",".join(name(k[i]) for i in sorted(o)),c))
    std=nodes(*GR['fine'])[0]; hi=",".join("%.6g"%a for a in std if a>.05); lo=",".join("%.6g"%a for a in std if a<=.05)
    # controls: U(1), exact start at width 1 (path downwards), strong-coupling start at 0.35
    def gn(ed,n): return ",".join(name(x) for p in gl(ed,n) for x in p[0])
    for L,r,c,s in ((4,48,"blocks=40 sweeps=500 th0=300 therm=1000",140),(8,12,"blocks=40 sweeps=500 th0=300 therm=1000",700)):
        job("tag=UC grp=u1 L=%d k=%s reps=%d %s start=cold"%(L,gn([.7,.76,.85,1],[2,2,2]),r,c),s); job("tag=US grp=u1 L=%d k=%s reps=%d %s start=cold"%(L,gn([.35,.5,.611871],[2,3]),r,c),s)
    for r in range(4): job("tag=UC grp=u1 L=16 k=%s reps=1 blocks=50 sweeps=150 th0=250 therm=500 start=cold"%gn([.7,.76,.85,1],[2,2,2]),560)
    for g,k,t,x in (("u1","1","UA"," start=cold"),("su2","2.545525","SA",""),("su2","wil2.7","HA"," hop=0.68")):
        job("tag=%s grp=%s L=4 k=%s a=%s reps=24 blocks=40 sweeps=200 th0=300 therm=400%s"%(t,g,k,hi,x),200); job("tag=%s grp=%s L=4 k=%s a=%s reps=4 blocks=40 sweeps=100 th0=300 therm=300%s"%(t,g,k,lo,x),60)
    job("tag=HA grp=su2 L=8 k=wil2.7 hop=0.68 a=%s reps=4 blocks=40 sweeps=500 th0=300 therm=600"%hi,1500); job("tag=HA grp=su2 L=8 k=wil2.7 hop=0.68 a=%s reps=1 blocks=40 sweeps=50 th0=300 therm=300"%lo,60)
    for b in big: job(b,4*full*8.7/1e3)
    open("jobs.txt","w").write("\n".join(out)+"\n"); print(len(out),"jobs, estimated hours %.2f"%(T/3600))
