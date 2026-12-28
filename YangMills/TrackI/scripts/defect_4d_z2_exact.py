# Exact 4D Z2 on L x S x 1 x 1 boxes: Z = Z_gauge2D(area LS) * Z_Ising(L x S)^2 (unit-length axes decouple).
import numpy as np
def ising(b,L,S):   # sum over 2^S states transfer, bond weight exp(-2b[s!=s'])
    n=1<<S; pc=np.array([bin(i).count('1') for i in range(n)])
    row=np.array([pc[i^(((i<<1)|(i>>(S-1)))&(n-1))] for i in range(n)])
    x=np.arange(n); T=np.exp(-2*b*(pc[x[:,None]^x[None,:]]+0.5*(row[:,None]+row[None,:])))
    w=np.linalg.eigvalsh(T); return np.log(np.sum(w**L))-L*S*np.log(2)
g=lambda b,A: np.log1p(np.exp(A*np.log(np.tanh(b)))) + A*(np.log((1+np.exp(-2*b))/2))
Z=lambda b,L,S: g(b,L*S)+2*ising(b,L,S)
bs=np.linspace(0.05,3,1200)
for L,S in [(1,2),(2,2),(2,4),(3,6),(4,8)]:
    F=np.array([2*Z(b,L,S)-Z(b,2*L,S) for b in bs]); i=F.argmax()
    print(f"L={L} S={S} F(inf)=log8={np.log(8):.6f} max F-log8={F[i]-np.log(8):.3e} at beta={bs[i]:.3f}; F(3)-log8={F[-1]-np.log(8):.1e}; min dF/dbeta={np.diff(F).min()/(bs[1]-bs[0]):.3f} at {bs[np.diff(F).argmin()]:.3f}")
