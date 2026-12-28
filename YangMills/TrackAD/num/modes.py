# zero-point energy of the charged modes on a slice L0 x L2 with flat angles t0, t2 of the two loops
from math import *
def E(L0,L2,t0,t2):
    s=0
    for a in range(L0):
        for b in range(L2):
            q=4*sin((2*pi*a+2*t0)/(2*L0))**2+4*sin((2*pi*b+2*t2)/(2*L2))**2
            s+=2*asinh(sqrt(q)/2)
    return s
N=200
for L0,L2 in [(2,2),(2,4),(2,8),(4,8)]:
    g=lambda t0:min(E(L0,L2,t0,pi*k/N) for k in range(N))
    print(L0,L2,'E(0,0)',round(E(L0,L2,0,0),4),'min over t2 at t0=pi/2',round(g(pi/2),4),'global min',round(min(g(pi*j/N) for j in range(N)),4))
