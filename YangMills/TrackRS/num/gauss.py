from math import *
def logZ(a,b): return -.5*sum(log(4*sin(pi*i/a)**2+4*sin(pi*j/b)**2) for i in range(a) for j in range(b) if i or j)+.5*log(a*b)
for k in (1.5,2.):
  for L in (4,8,16): print("D exact k",k,"L",L,round(2*logZ(L,2*L)-logZ(2*L,2*L)+.5*log(2*pi*k),4))
def R(k,N):
  c=[cos(2*pi*i/N) for i in range(N)]
  # C(0)-C(x)
  ph=[[0]*N for _ in range(N)]
  g=[[0 if i==j==0 else 1/(4-2*c[i]-2*c[j]) for j in range(N)] for i in range(N)]
  # row transform
  a=[[sum(g[i][j]*c[j*y%N] for j in range(N)) for y in range(N)] for i in range(N)]
  C=[[sum(a[i][y]*c[i*x%N] for i in range(N))/N**2 for y in range(N)] for x in range(N)]
  G=[[exp((C[x][y]-C[0][0])/k) for y in range(N)] for x in range(N)]
  chi=sum(map(sum,G)); F=sum(G[x][y]*c[x] for x in range(N) for y in range(N))
  return sqrt(chi/F-1)/2/sin(pi/N)/N
for k in (1.5,2.):
  for N in (16,32): print("R exact k",k,N,round(R(k,N),5))
