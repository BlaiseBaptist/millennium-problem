import math,itertools
def phi(r): return 2*math.log1p(r)-math.log1p(r*r)
def D(b,s):
    n=2*s; g=[1-math.cos((2*k+1)*math.pi/(2*n)) for k in range(n)]
    d=0;e=0
    for i in range(n):
        for j in range(i,n):
            for k in range(j,n):
                m=6 if i<j<k else (1 if i==j==k else 3)
                x,y,z=g[i],g[j],g[k];S1=x+y+z;S2=x*y+y*z+x*z
                A=(S1+b*S2)/(1+b*S1);E=math.acosh(1+A)
                if 2*s*E>45: continue
                d+=m*phi(math.exp(-2*s*E))
                dA=(S2-S1*S1)/(1+b*S1)**2; dE=dA/math.sinh(E)
                e+=m*2*s*(math.tanh(s*E)-math.tanh(2*s*E))*dE
    return d,e
for b in (0,1,5,50):
    print(b,[("%.5f %.2e"%D(b,s)) for s in (1,2,4,8,16,32)])
# brute check of the identity for the normalized model
def logZ(b,sides):
    gs=[[1-math.cos((2*k+1)*math.pi/(2*n)) for k in range(n)] for n in sides]; t=0
    for x in itertools.product(*gs):
        e1=sum(x);e2=(e1*e1-sum(v*v for v in x))/2;t+=math.log(2*(e1+b*e2)/(1+3*b))
    return t
f=lambda b,s:2*logZ(b,(s,2*s,2*s,2*s))-logZ(b,(2*s,)*4)
print("direct",f(1,2),(f(1+1e-5,2)-f(1-1e-5,2))/2e-5,D(1,2))
# U(1) flux sums, Coulomb phase, scale invariant
th=lambda a:sum(math.exp(-a*n*n) for n in range(-200,201))
def F(k):
    lz=lambda r:3*math.log(th(r/(2*k)))+3*math.log(th(2*math.pi**2*k*r))
    return 2*lz(.5)-lz(1)
for k in (.65,1,2,5,20): print("U1",k,F(k),k*(F(k*1.0001)-F(k*.9999))/(k*2e-4))
