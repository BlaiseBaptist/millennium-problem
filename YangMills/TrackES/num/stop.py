"""How many steps does the strong-coupling end save? Evidence only.
Tuned orbit of Track TD (k0 = 0) in the character basis; `stop` = first step with actual width <= 1/50.
Also: does the last asked step need delta > 0?  D ~ c L^3 u^(4L), so delta <= 0 needs about u^2 <= u'."""
import numpy as np
n=4000; th=(np.arange(n)+.5)*np.pi/n; J=60; s=np.sin(th)
chi=np.array([np.sin((j+1)*th)/s for j in range(J)]); w=2/n*s*s
c0=3*np.pi**2/11; l=np.log
Psi=lambda k:c0*k-51/121*l(1+k)
def Pot(M,b,k): return Psi(k)+M*(l(k/(1+k))-1/l(3+k)+l(1+k)/l(3+b)+k/(1+b))
def inv(M,b,y):
    a,c=1e-15,b
    for _ in range(200):
        m=(a*c)**.5
        if Pot(M,b,m)>y: c=m
        else: a=m
    return (a*c)**.5
def width(c):            # c_j = normalized coefficients u_j (f = 1 + sum (j+1) u_j chi_j)
    j=np.arange(J); f=((j+1)*c)@chi; e=(j+1)*c
    k=j+1.
    S=k[:,None]*np.cos(np.outer(k,th)); N=np.sin(np.outer(k,th)); ct=np.cos(th)/s
    d1=(S-N*ct)/s                       # chi'
    d2=-(k**2)[:,None]*chi+chi-2*ct*d1  # from chi''+2 cot chi' + (k^2-1) chi = 0
    f1=e@d1; f2=e@d2; g=-f2/f+(f1/f)**2
    return max(g.max(),(-(f1/f)*ct).max()),f
def step(lf,z):
    g=np.exp(z*(lf-lf.max())); c=(chi*g*w).sum(1)/np.arange(1,J+1); return (c/c[0])**4
end=0.0385/(np.pi**2*786433)
for M in (2,5,10):
  for b in (4.,4.05,4.1,4.15,4.2):
    lf=-b*(1-np.cos(th)); k=b; y=Pot(M,b,b); N=int(np.ceil((y-Pot(M,b,end))/l(2))); Nt=int(np.ceil((y-Pot(M,b,.02))/l(2)))
    st=None; prev=(b,None)
    for i in range(1,N+1):
        kt=inv(M,b,y-i*l(2)); lo,hi=0.,8.
        if width(step(lf,8.))[0]<=kt: z=8.
        else:
            for _ in range(40):
                z=(lo+hi)/2
                if width(step(lf,z))[0]<=kt: lo=z
                else: hi=z
            z=lo
        c=step(lf,z); k,f=width(c); lf=np.log(f)
        if k<=.02: st=i; break
        prev=(k,c[1])
    print(f"M={M} beta={b}: N(box 8)={N}, target<=1/50 at {Nt}, stop={st}; last source width {prev[0]:.4f} u={prev[1]:.4f}, next width {k:.1e} u'={c[1]:.1e}, u^2<=u': {prev[1]**2<=c[1]}")
