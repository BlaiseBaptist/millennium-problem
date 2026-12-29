# Track MS: twist cost at S=4,8,16; stacks and models with a plateau, from defects.csv. Same rule: m = min-cut test with end point 0.05.
import csv,math
v={}
for r in csv.DictReader(open('../../TrackSB/num/defects.csv')): v[r['theory'],r['quantity'],int(r['S']),float(r['beta'])]=(float(r['value']),math.hypot(float(r['stat_error']),float(r['grid_error'])))
def m(p):
    t=2*p[1][0]-p[0][0]
    return (t-p[2][0],math.sqrt(p[2][1]**2+4*p[1][1]**2+p[0][1]**2)) if t>.05 else (.05-p[2][0],p[2][1])
print("twist cost T, SU(2) Wilson, S=4,8,16; m>=0 is concave")
for b in (2.4,2.5,2.6,2.7,2.8,2.9,3.0):
    p=[v['su2','T',S,b] for S in (4,8,16)]; print(b,*["%.3f"%x[0] for x in p],"m %+.2f(%.2f)"%m(p))
# matched D sequence of SU(2) from ms.txt, first line, continued by the third line's end value
D=[8.80,7.80,3.00,0.04,0.0]
print("matched SU(2):",D)
for name,f in (("two vacua, D+log 2",lambda d:d+math.log(2)),("times W, D+0.166",lambda d:d+.166)):
    s=[f(d) for d in D]; print(name,["%.2f"%x for x in s],"plain m:",["%+.2f"%m([(x,.0) for x in s[i:i+3]])[0] for i in range(3)])
a={8:8.70,16:1.24,32:0.0}; b={8:11.03,16:8.80,32:7.80}; s=[(a[S]+b[S],0.33 if S==32 else .1) for S in (8,16,32)]
print("stack SU(2) beta 2.5 + 3.0, S=8,16,32:",["%.2f"%x[0] for x in s],"m %+.2f(%.2f)"%m(s))
