"""Track NM, Test A. Usage: an_a.py <S rows>...   Fit D(speed) = D0 + b * (dissipated work): D0 free for each width, b common at side 8.
Side 4: one slow speed; bias and its uncertainty from the side-4 slope of the pilot, 0.052."""
import sys,csv,math
import numpy as np, an_swap
from an_swap import R,ana
B4=.052; res={k:ana(v) for k,v in R.items()}
ks=("2.25","2.75"); rows=[(i,*res["s5_"+k,4,8,M][0],res["s5_"+k,4,8,M][2][0]) for i,k in enumerate(ks) for M in (2000,8000,16000) if ("s5_"+k,4,8,M) in res]
A=np.array([[r[0]==0,r[0]==1,r[3]] for r in rows],float); y=np.array([r[1] for r in rows]); W=np.diag([r[2]**-2 for r in rows]); C=np.linalg.inv(A.T@W@A); p=C@A.T@W@y; e=np.sqrt(np.diag(C))
print("side 8, fit: b = %.3f +- %.3f, chi2 %.1f (%d dof)"%(p[2],e[2],((y-A@p)**2*np.diag(W)).sum(),len(y)-3))
four={}
for k in ("2.75n","2.25n","2n","1.75n"): (d,s),w=res["s5_"+k,4,4,3200][0],res["s5_"+k,4,4,3200][2][0]; four[k]=(d-B4*w,s,B4*w); print("D(s5_%s, 4) = %.2f +- %.2f, after removing bias %.2f"%(k,d-B4*w,s,B4*w))
for i,k in enumerate(ks):
    ms=max(M for w,d,L,M in res if w=="s5_"+k and L==8); ds=res["s5_"+k,4,8,ms][2][0]; sy8=max(abs(p[2]),B4)*ds; print("width %s: D(8) = %.2f +- %.2f (sys %.2f); without the fit, slowest runs only (M=%d) %.2f +- %.2f"%(k,p[i],e[i],sy8,ms,*res["s5_"+k,4,8,ms][0]))
    for g in four:
        if g=="2.75n" and k=="2.25": continue
        D=p[i]-four[g][0]; s=math.hypot(e[i],four[g][1]); sy=sy8+four[g][2]; own=g==k+"n"
        v="REFUTED" if D-3*s-sy>0 else "supported" if D+2*s+sy<0 else "undecided"
        print("   against s5_%s: Delta = %+.2f, sigma %.2f, sys %.2f: %s%s"%(g,D,s,sy,v if own else "control "+("fails as it must" if D-3*s-sy>0 else "(no clear sign)"),"; Delta + 3.275 = %+.2f %s"%(D+3.275,"passes only by lattice errors" if D+3.275-3*s-sy>0 else "not significant") if own else ""))
