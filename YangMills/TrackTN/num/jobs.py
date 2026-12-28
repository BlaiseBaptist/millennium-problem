"""Track TN: job list for tn.rs. G weight N cfgs seed (8 replicas each); D wA wB s L meas seed."""
import math
def gl(n):
    o=[]
    for i in range(n):
        z=math.cos((i+.75)/(n+.5)*math.pi)
        for _ in range(60):
            p,q=1.,0.
            for j in range(n): p,q=((2*j+1)*z*p-j*q)/(j+1),p
            d=n*(z*p-q)/(z*z-1); z-=p/d
        o.append((round((z+1)/2,6),1/((1-z*z)*d*d)))
    return o
LO=[("p0.4","p0.7",3),("p0.7","s5_1",3),("s5_1","s5_1.35",3),("s5_1.35","s5_1.75",4),("s5_1.75","s5_2.25n",4),("s5_2.25n","s10_2.25n",1),("s5_2.25n","s5_2.75n",5),("s5_2.75n","s10_2.75n",1),("s5_2.75n","s5_3.5n",5),("s5_3.5n","s10_3.5n",1)]
HI=[("s5_1","s5_1.35",3),("s5_1.35","s5_1.75",4),("s5_1.75","s5_2.25",5),("s5_2.25","s5_2.75",5),("s5_2.75","s5_3.5",5)]
if __name__=="__main__":
    # order after the crash: repeat of the 16^4 row at 4.5; M = 5 at kappa 1.5 to 4; M = 10 there; control; box values; the rest. kappa = 4.5 was finished before.
    J=["G s5_4.5 16 170 22"]
    g=lambda w,N,c,ns:J.extend(f"G {w} {N} {c} {s}" for s in range(11,11+ns))
    n16={"3.5":(170,2),"2.75":(120,2),"2.25":(90,2),"1.75":(90,1),"1.35":(60,1),"1":(40,1),"6":(170,4),"8":(170,3)}
    def small(w,k): hi=float(k)>=3.5; g(w,8,750 if hi else 700,2 if hi else 1); g(w,6,1500 if hi else 800,1)
    def five(k): hi=float(k)>=3.5; g("s5_"+k,16,*n16[k]); g("s5_"+k,12,400 if hi else 200,2 if hi else 1); small("s5_"+k,k); small("s5_"+k+"n",k)
    A=("2.75","2.25","3.5","1.75")
    for k in A: five(k)
    for k in A: small("s10_"+k+"n",k)
    for k in ("4.5","2.75","1.75","8"):
        g("u5_"+k,12,30,1); g("u5_"+k+"n",6,200,1)
        if k in("4.5","2.75"): g("u5_"+k,16,24,1); g("u5_"+k+"n",8,100,1)
    for L,m,P in ((2,12800,LO),(4,6400,HI),(3,9600,LO),(6,3200,HI)):
        for a,b,n in P:
            if L==6 and a=="s5_1": continue
            for s,_ in gl(n): J.append(f"D {a} {b} {s} {L} {m} 11")
    for k in ("1.35","1","6","8"): five(k); small("s10_"+k+"n",k)
    print("\n".join(J))
