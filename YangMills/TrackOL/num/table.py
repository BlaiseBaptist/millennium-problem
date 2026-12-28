import re,sys
runs=[];cur=None
for line in open(sys.argv[1]):
    if line.startswith('#'):
        t=line.split(); cur={'id':' '.join(t[1:5])}; runs.append(cur)
    else:
        m=re.match(r'(.{34}) +(-?[\d.]+) \(([\d.]+)\)',line)
        if m: cur[m[1].strip()]=(float(m[2]),float(m[3]))
        m=re.match(r'tau_int (.{14}) ([\d.]+)',line)
        if m: cur['tau '+m[1].strip()]=(float(m[2]),0)
keys=sys.argv[2].split('|')
print('run | '+' | '.join(keys))
for r in sorted(runs,key=lambda r:r['id'].split()[0]+r['id'].split()[2]):
    print(r['id'],'|',' | '.join('%.3f(%.3f)'%r[k] if k in r else '-' for k in keys))
