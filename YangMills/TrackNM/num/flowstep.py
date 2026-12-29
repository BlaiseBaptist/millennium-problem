"""Track NM: effect of Track TN's flow step (0.06, 0.1, 0.2) on its values of s. Same configurations flowed with that step and with 0.35 times it.
Usage: flowstep.py <rows, step as TN> <rows, 0.35 times> [corr.csv]; verdicts by TN's own rule. Writes the correction factors for an_b.py."""
import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"../../TrackTN/num")); import an_s
S=an_s.load(an_s.__file__.replace("an_s.py","rows.csv")); a,b=an_s.load(sys.argv[1]),an_s.load(sys.argv[2])
C={k:([x*(b[k][0][j]/a[k][0][j]) if k in a else x for j,x in enumerate(v[0])],v[1],v[2]) for k,v in S.items()}
if len(sys.argv)>3: open(sys.argv[3],"w").write("".join("%s,%d,%s\n"%(*k,",".join("%.7f"%(b[k][0][j]/a[k][0][j]) for j in range(7))) for k in sorted(a)))
def all_(T,k,M):
    f,g="s5_"+k,f"s{M}_{k}n"; q={.25:(3,4),.3:(5,6)}; v={(N,c,d):an_s.sval(T,f,g,N,[q[c][d]]) for N in (6,8) for c in q for d in (0,1)}; m={(N,c):an_s.sval(T,f,g,N,list(q[c])) for N in (6,8) for c in q}
    s,e=m[8,.3]; sy=max(abs(v[8,.3,0][0]-v[8,.3,1][0])/2,abs(s-m[6,.3][0]),abs(s-m[8,.25][0])); x=lambda c:m[8,c][0]+(m[8,c][0]-m[6,c][0])*9/7
    return "s %+.3f error %.3f %s; two-size 1/N^2 limit c .3 %+.3f, c .25 %+.3f"%(s,2*e+sy,"supported" if s+sy+2*e<0 else "undecided",x(.3),x(.25))
for M in (5,10):
    for k in ("8","6","4.5","3.5","2.75","2.25"): print(f"M {M} width {k}\n   TN:        {all_(S,k,M)}\n   corrected: {all_(C,k,M)}")
