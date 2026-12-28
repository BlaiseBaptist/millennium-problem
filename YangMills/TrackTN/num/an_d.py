"""Track TN: box values from D rows of tn.rs. dD/ds = 2<H>_half - <H>_box with three control variates of mean zero (fitted by regression).
Usage: an_d.py <out.csv> [nodes]   prints each node; integrals over the path are done by box.py"""
import csv,sys,math,collections
def nodes(fn):
    D=collections.defaultdict(lambda: collections.defaultdict(list))
    for r in csv.reader(open(fn)):
        if r[0]=="D": D[r[1],r[2],float(r[3]),int(r[4])][r[5]].append([float(x) for x in r[9:]]+[float(r[8])])
    out={}
    for k,b in D.items():
        v=0;e=0;raw=0
        for nm,c in (("h",2),("b",-1)):
            m,s,s0=cv(b[nm]); v+=c*m; e+=(c*s)**2; raw+=(c*s0)**2
        out[k]=(v,math.sqrt(e),math.sqrt(raw))
    return out
def cv(x):
    n=len(x); mu=[sum(c)/n for c in zip(*x)]
    C=[[sum((r[i]-mu[i])*(r[j]-mu[j]) for r in x)/(n-1) for j in range(4)] for i in range(4)]
    A=[[C[i][j] for j in (1,2,3)]+[C[i][0]] for i in (1,2,3)]
    for i in range(3):
        A[i][i]*=1+1e-9
    for k in range(3):
        for i in range(3):
            if i!=k:
                q=A[i][k]/A[k][k]
                for l in range(k,4): A[i][l]-=q*A[k][l]
    a=[A[k][3]/A[k][k] for k in range(3)]
    y=[r[0]-sum(a[j]*r[j+1] for j in range(3)) for r in x]; m=sum(y)/n
    return m, math.sqrt(sum((t-m)**2 for t in y)/(n-4)/n), math.sqrt(C[0][0]/n)
if __name__=="__main__":
    for k,v in sorted(nodes(sys.argv[1]).items(),key=str): print(*k,"dD/ds %.3f +- %.3f (raw %.3f)"%v)
