"""Track S3, question 4: the finite list, with cost per item. Reads box_s*.txt (kappa_end) and states.txt. An estimate, not a bound."""
import os,math
H=os.path.dirname(os.path.abspath(__file__)); S={}
for l in open(H+"/states.txt"):
    p=l.split("|")
    if len(p)==7:
        for c in p[1:]: w=c.split(); S.setdefault(w[0],{})[float(p[0])]=(float(w[1]),float(w[3]))
def st(sl,k):
    t=S[sl]; ks=sorted(t); a=max(x for x in ks if x<=k); b=min(x for x in ks if x>=k); f=0 if a==b else (k-a)/(b-a); return [t[a][i]+f*(t[b][i]-t[a][i]) for i in (0,1)]
def D(L): return {float(w[3]):(float(w[4]),float(w[5])) for w in (l.split() for l in open(f"{H}/box_s{L}.txt"))}
def pre(k,M=1):
    y=math.log(k)+M*math.log(k/(1+k))+math.log(2); a,b=k,1e4
    for _ in range(200):
        x=(a+b)/2
        if math.log(x)+M*math.log(x/(1+x))>y: b=x
        else: a=x
    return a
print("A. direct list: D(kappa, L) <= 0.05 up to kappa_end; box (2L)^3")
print("L  kappa_end  Wilson beta ~ kappa+5/9 | real variables (gauge fixed) | upper bound: slice L x 2L, dims, log10 states opt / real | plaquettes | free energy per plaquette to")
for L in (2,3,4,6,8):
    t=D(L); ks=sorted(t); r=[(a,b) for a,b in zip(ks,ks[1:]) if t[a][0]<=.05<t[b][0]]; a,b=r[-1]; k=a+(b-a)*(.05-t[a][0])/(t[b][0]-t[a][0]); s=st(f"{L}x{2*L}",k)
    print(f"{L}  {k:.2f}  {k+5/9:.2f} | {48*L**3} | {L}x{2*L}, {6*L*L}, {s[0]:.0f} / {s[1]:.0f} | {24*L**3} | {0.02/(24*L**3):.0e}   slope dD/dkappa {(t[b][0]-t[a][0])/(b-a):.2f}")
print("B. step list, M = 1, last box L0 = 2: widths between successive preimages")
k=1.36; L=2
for j in range(5):
    k2=pre(k); L2=2*L; n=(2*L2)**3; sl=f"{L2}x{2*L2}"; q=st(sl,min(k2,8)) if sl in S else None
    print(f"step {j}: kappa in ({k:.2f}, {k2:.2f}], boxes {L} -> {L2}, largest torus {2*L2}^3, variables {6*n}, slice {sl} dims {6*L2*L2}, log10 states "+(f"{q[0]:.0f} / {q[1]:.0f}" if q else "not computed")); k=k2; L=L2
