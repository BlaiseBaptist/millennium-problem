# One SU(2) link, V0 = beta(1-cos th), flow (1/2)Laplacian on unit S^3 (Ric=2).
# Hess V_t at the antipode = -(1/3)(<x^2>/t^2 - 3/t + 1), weight x sin x exp(-beta(1+cos x) - x^2/2t).
import math
def hess(beta,t):
    n=6000; R=max(12*math.sqrt(t),1e-9); R=min(max(R,3.0),60.0) if t>0.02 else max(8*math.sqrt(t/max(1e-9,1-min(.9,beta*t))),4.0)
    h=2*R/n; a=b=0.0
    f=lambda x: -beta*(1+math.cos(x))-x*x/(2*t)
    m=max(f(-R+i*h) for i in range(n+1))
    for i in range(n+1):
        x=-R+i*h; w=x*math.sin(x)*math.exp(f(x)-m); a+=w*x*x; b+=w
    return -(a/b/t**2-3/t+1)/3
def direct(beta,t):
    # check by finite differences of -log P_t e^{-V0} using N(phi)/sin(phi)
    def N(p):
        n=6000;R=12*math.sqrt(t)+1;h=2*R/n;s=0
        for i in range(n+1):
            x=-R+i*h; s+=math.exp(-x*x/(2*t)-beta*(1+math.cos(p+x)))*math.sin(p+x)
        return s
    e=0.02
    V=lambda p:-math.log(N(p)/math.sin(p))
    # even function of p: V(p)=V0+c p^2/2+d p^4
    v1,v2,v3=V(e),V(2*e),V(3*e)
    return 2*(v2-v1)/(3*e*e)
print("check", hess(3,0.5), direct(3,0.5), hess(0,0.7))
for beta in (5,10,20,40,80):
    # integral of min(0,Hess at antipode) dt, log grid
    ts=[1e-3/beta*(1.03**k) for k in range(0,2000) if 1e-3/beta*(1.03**k)<8]
    J=0
    for t0,t1 in zip(ts,ts[1:]):
        J+=min(0,hess(beta,(t0*t1)**.5))*(t1-t0)
    print(beta, "loss", J, "loss/beta", J/beta, "min Hess/beta^2", min(hess(beta,x/beta) for x in (1,1.2,1.5,2,3))/beta**2)
