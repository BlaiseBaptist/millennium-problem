"""Track GD: merge the blocks of each chain into 10 bins (or argv[3]), same columns (n = sweeps in the bin). Usage: pack.py <in.csv> <out.csv.gz>"""
import csv,sys,gzip,collections
NB=int(sys.argv[3]) if len(sys.argv)>3 else 10
D=collections.OrderedDict()
for r in csv.reader(open(sys.argv[1])):
    if len(r)==25: D.setdefault(tuple(r[:9]),[]).append(r)
with gzip.open(sys.argv[2],"wt") as o:
    for k,v in D.items():
        v.sort(key=lambda r:int(r[9])); m=max(1,len(v)//NB)
        for b in range(len(v)//m):
            q=v[b*m:(b+1)*m]; o.write(",".join(k)+",%d,%d,"%(b,sum(int(r[10]) for r in q))+",".join("%.6g"%(sum(float(r[j]) for r in q)/m) for j in range(11,25))+"\n")
