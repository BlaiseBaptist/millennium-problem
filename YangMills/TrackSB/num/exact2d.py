# exact <d log w/d beta> per plaquette on a 2D torus of area 16, from the character expansion (stdlib only)
from math import *
def Z(th,b,A=16,m=4000):
    if th=='z2': return A*log(cosh(b))+log(1+tanh(b)**A)
    if th=='hk': # c_n = exp(-(n^2-1)/(2b)) up to a factor; the simulated weight is w*n(b), log n(b) = -(1/(2b)+1.5 log b + const)
        return log(sum(exp(-A*(n*n-1)/(2*b)) for n in range(1,60)))-A*(0.5/b+1.5*log(b))
    c=[]
    for n in range(0,40):
        s=0
        for i in range(m):
            x=(i+.5)*pi/m; t=cos(x); w=exp(b*(((1+t)/2)**8 if th=='nl8' else t))/m
            s+= w*cos(n*x) if th=='u1' else 2*w*sin(x)*sin((n+1)*x)/(n+1)
        c.append(s)
    return A*log(c[0])+log(sum((x/c[0])**A*(2 if th=='u1' and n else 1) for n,x in enumerate(c)))
for th,bs in [('su2',(1.7,6)),('hk',(1.7,6)),('nl8',(1.7,6)),('u1',(1.7,6)),('z2',(.6,1.2))]:
    for b in bs:
        h=1e-4; print(f"{th} b={b} exact d={(Z(th,b+h)-Z(th,b-h))/(2*h)/16:.6f}")
