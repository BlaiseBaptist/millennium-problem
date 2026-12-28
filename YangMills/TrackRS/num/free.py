# free-field constants: D = (n-1)/2 * log(2 pi k)/... per component; check of weak coupling and of the O(2) Coulomb phase
from math import *
def logZ(a,b):  # a x b torus, one Gaussian component with stiffness 1, compact zero mode (volume 2 pi)
    s=0.
    for i in range(a):
        for j in range(b):
            if i or j: s+=log(4*sin(pi*i/a)**2+4*sin(pi*j/b)**2)
    return -.5*s+.5*log(a*b)      # times k^{+1/2} * const in the ratio
def h(L): return 2*logZ(L,2*L)-logZ(2*L,2*L)
def Dgauss(k,L): return h(L)+.5*log(2*pi*k)   # O(2) without windings: zero-mode integral 2pi, each mode sqrt(2pi/k)
def eta(t):
    q=exp(-2*pi*t); p=exp(-pi*t/12)
    for m in range(1,200): p*=1-q**m
    return p
def Zc(K,t):
    th=lambda x: sum(exp(-2*pi*pi*K*m*m*x) for m in range(-9,10))
    return sqrt(2*pi*K/t)/eta(t)**2*th(t)*th(1/t)
def Dc(K): return 2*log(Zc(K,2))-log(Zc(K,1))
for L in (2,4,8,16,32,64): print(L, "h=%.5f"%h(L), "h(2L)-h(L)=%.5f"%(h(2*L)-h(L)), "D(k=1,no windings)=%.5f"%Dgauss(1,L))
for K in (2/pi,.7,.75,.8,.9,1,1.25,1.5,2): print("K=%.4f"%K,"Dcont=%.5f"%Dc(K), "duality check %.5f"%(2*log(Zc(K,.5))-log(Zc(K,1))))
