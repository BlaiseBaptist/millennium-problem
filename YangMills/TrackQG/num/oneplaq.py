import numpy as np
from math import pi,sin,cos
def ops(k):
    n=k+1; x=pi/(k+2); d=2*cos(x)
    S=np.array([[np.sqrt(2/(k+2))*sin((a+1)*(b+1)*x) for b in range(n)] for a in range(n)])
    Wl=np.diag([2*cos((a+1)*x) for a in range(n)])
    Wp=np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)
    return S,Wl,Wp,d,x
def spec(k,K,b):
    S,Wl,Wp,d,x=ops(k); I=np.eye(k+1)
    return np.linalg.eigvalsh(K*(I-Wl/d)+b*(I-Wp/d))
for k in (1,2,3,4,7,20,101):
    S,Wl,Wp,d,x=ops(k)
    e1=abs(S@Wl@S-Wp).max(); e2=max(abs(spec(k,K,b)-spec(k,b,K)).max()/max(K,b) for K,b in((1,3),(.2,5),(7,.01)))
    print("A1/A2 k=%d  %.1e  %.1e"%(k,e1,e2), "PASS" if e1<1e-12 and e2<1e-10 else "FAIL")
print("A3 gap E1-E0 at fixed g^2; beta=4/g^2; self-dual beta=(k+2)/pi")
for g2 in (4.,1.,.25,.05):
    row=[]
    for k in (5,10,20,40,80,160,320,640):
        x=pi/(k+2); w=spec(k,g2/(4*x*x),4/g2); row.append(w[1]-w[0])
    n=700; j=np.arange(n)/2  # SU(2) itself
    H=np.diag(g2/2*j*(j+1)+4/g2)-(4/g2)/2*(np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1))
    w=np.linalg.eigvalsh(H)
    print("beta=%5.0f "%(4/g2)," ".join("%.4f"%r for r in row)," SU(2): %.4f"%(w[1]-w[0]))
