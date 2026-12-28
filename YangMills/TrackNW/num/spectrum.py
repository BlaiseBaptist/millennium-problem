# Track NW. Model of the large-volume 4D SU(2) defect from its low spectrum, x = L sqrt(sigma), box L x (2L)^3:
# Z(T)/e^{-E0 T} = exp( glueball gas ) * (1 + flux states)^3 ; one winding string per direction, energy s*2L - pi/(3*2L),
# glueballs 0++ (3.78), 2++ (5.45, 5 states), 0-+ (6.1); masses in units of sqrt(sigma), rough literature values from memory.
# Model only, valid for x >= about 1. Tests d^2 log D / d(log x)^2 <= 0 and the doubling form.
from math import *
def boson(m,T,S):  # sum over momenta 2 pi n / S of exp(-E T), free relativistic, closed form for large S replaced by a sum
    N=int(6*S/(2*pi)*sqrt((m+12/T)*12/T)/3)+3; c={}
    for a in range(-N,N+1):
        for b in range(-N,N+1):
            for d in range(-N,N+1):
                k=a*a+b*b+d*d; c[k]=c.get(k,0)+1
    return sum(n*exp(-T*sqrt(m*m+(2*pi/S)**2*k)) for k,n in c.items())
def string(T,S):
    E=S-pi/(3*S); N=int(S*3/sqrt(T/E)/(2*pi))+3
    s=sum(exp(-T*sqrt(E*E+(2*pi*a/S)**2+(2*pi*b/S)**2)) for a in range(-N,N+1) for b in range(-N,N+1))
    return 3*s
G=[(3.78,1),(5.45,5),(6.1,1)]
def f(T,S,part): 
    g=sum(n*boson(m,T,S) for m,n in G) if part!=1 else 0
    w=string(T,S) if part!=0 else 0
    return g+w          # dilute gas: log Z = sum of one-particle weights
def D(x,part=2): return 2*f(x,2*x,part)-f(2*x,2*x,part)
print("x, D, D_glueball, D_flux, second derivative of log D in log x, doubling ratio D(x)D(4x)/D(2x)^2")
h=0.05
for i in range(0,15):
    x=1.0+0.15*i; s=(log(D(x*exp(h)))+log(D(x*exp(-h)))-2*log(D(x)))/h**2
    print(f"{x:.2f} {D(x):.4e} {D(x,0):.3e} {D(x,1):.3e} {s:+8.2f} {D(x)*D(4*x)/D(2*x)**2 if x<1.7 else float('nan'):.3e}")
