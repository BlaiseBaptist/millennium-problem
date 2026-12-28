import numpy as np,sys
T,L=8,16
def run(L):
    tot=np.zeros(3)
    p=2*np.pi*np.arange(L)/L
    idx={}
    def I(x,k): # link index or None if fixed
        return 4*(x-1)+k if 1<=x<=T else None
    P=np.array([(a,b,c) for a in p for b in p for c in p]); n=len(P)
    M=np.zeros((n,4*T,4*T),complex)
    def addf(terms): # list of (index, coeff array)
        for i,c in terms:
            for j,d in terms:
                if i is not None and j is not None: M[:,i,j]+=np.conj(c)*d
    o=np.ones(n,complex); D=[None]+[np.exp(1j*P[:,k])-1 for k in range(3)]
    for x in range(0,T+1):
        for k in (1,2,3):
            # f_0k = A_k(x+1)-A_k(x)-(D_k A_0)(x)
            addf([(I(x+1,k),o),(I(x,k),-o),(I(x,0),-D[k])])
            for m in range(k+1,4):
                if x>0: addf([(I(x,m),D[k]),(I(x,k),-D[m])])
    # gauge term at sites 2..T
    for x in range(2,T+1):
        addf([(I(x,0),o),(I(x-1,0),-o)]+[(I(x,k),-np.conj(D[k])) for k in (1,2,3)])
    for x in range(1,T+1): M[:,I(x,0),I(x,0)]+=1e-7
    G=np.linalg.inv(M)
    return [2*np.mean(G[:,I(1,k),I(1,k)].real) for k in (1,2,3)]
print("free exact beta<w_k^2>",run(16),"beta*S per face site",1.5*(3*T+1))
