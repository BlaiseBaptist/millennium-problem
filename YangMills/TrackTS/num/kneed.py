#!/usr/bin/env python3
"""Track TS: the K that TwoSpacing would need on Track BD data (all boxes have L << xi, so this is only a scaling check).
Run from the project root."""
import subprocess,re,math
o=subprocess.run(["python3","YangMills/TrackBD/num/analyse.py","su2"],capture_output=True,text=True).stdout
C={}
L=None
for l in o.splitlines():
    m=re.match(r"su2 L=(\d+)",l)
    if m: L=int(m[1]);C[L]=[];continue
    if "pair" in l: L=None
    if L:
        f=l.split()
        try: C[L].append((float(f[0]),float(f[1]),float(f[2])))
        except: pass
k=6*math.pi**2/11
xi=lambda b:(k*b)**(-51/121)*math.exp(k*b/2)
def inv(c,D):
    for (a,x,_),(b,y,_) in zip(c,c[1:]):
        if x<=D<=y and y>x: return a+(b-a)*(D-x)/(y-x)
print("xi",{b:round(xi(b),1) for b in(1,1.5,2,2.2,2.4,2.6)})
for l,m in((2,3),(3,4),(2,4),(3,6),(4,6)):
    for b,D,e in C[l]:
        if D>0.8 and (b2:=inv(C[m],D)) and b2>=b:
            print(l,m,"br %.2f D %.2f+-%.2f  b' %.3f  K_needed %.2f"%(b,D,e,b2,m/l*xi(b)/xi(b2)))
