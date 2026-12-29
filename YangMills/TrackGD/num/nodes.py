"""Gauss-Legendre nodes in y = -ln a on panels; D = int_0^1 <I> da = int a <I> dy. Usage: nodes.py <panel edges> <nodes per panel>  -> comma list of a"""
import sys
import numpy as np
def nodes(ed,n):
    A=[];W=[]
    for i,(p,q) in enumerate(zip(ed[:-1],ed[1:])):
        x,w=np.polynomial.legendre.leggauss(n[i]); y=(q-p)/2*x+(p+q)/2; A+=list(np.exp(-y)); W+=list(w*(q-p)/2*np.exp(-y))
    return np.array(A),np.array(W)
GR={'std':((0,1.2,3,6,11.5),(5,5,5,5)),'fine':((0,.6,1.2,2,3,4.5,6,8.5,11.5),(5,)*8)}
if __name__=="__main__": print(",".join("%.6g"%a for a in nodes(*GR[sys.argv[1]])[0]))
