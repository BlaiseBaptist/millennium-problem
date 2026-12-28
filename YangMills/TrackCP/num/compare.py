"""Side by side: SU(2) at beta against U(1) at beta=2 on the same boxes. Decay of s2 and difference of the rates."""
import re
T={}; key=None
for l in open('tables.txt'):
    m=re.match(r'(\S+) beta=(\S+) D=(\d) n=(\d+) none',l)
    if l.strip() and not l.startswith(' '): key=m and (m[1],float(m[2]),int(m[3]),int(m[4])); continue
    if not key: continue
    m=re.match(r'  (below|above)',l)
    if m: k=m[1]; T[key,k]={'s':{int(q):(float(a),float(b)) for q,a,b in re.findall(r'q(\d+):(\S+?)\((\S+?)\)->',l)}}
    m=re.search(r'xi_a=(\S+) \(rate of s2 (\S+?)\+-(\S+?), chi2/dof (\S+?)/(\d+)\) chi_up=(\S+)\+tail (\S+) ',l)
    if m: T[key,k]['fit']=[float(x) for x in m.groups()]
def verdict(t):
    f=t.get('fit')
    if not f: return 'no fit'
    return ('1ok' if f[0]<1.5 else '1FAIL')+(' 2ok' if f[6]<(f[5]+f[6])/3 else ' 2FAIL')
for (key,k),t in sorted(T.items(), key=lambda z:(z[0][0][2:],z[0][1],z[0][0][:2])):
    u=T.get((('u1',2.0)+key[2:],k)); f=t.get('fit'); z=''
    if u and f and 'fit' in u and key[0]=='su2': g=u['fit']; z=f'rate(SU2)-rate(U1)={f[1]-g[1]:+.2f}, {(f[1]-g[1])/(f[2]**2+g[2]**2)**.5:+.1f} sigma'
    r=' '.join(f'{q}:{(t["s"][q][0]/t["s"][2][0]):.3f}({t["s"][q][1]/t["s"][2][0]:.3f})' for q in t['s'] if q>2)
    print(*key,k,'|',verdict(t),'|',f'xi={f[0]}, chi={f[5]}+{f[6]}' if f else '-','| s2/s2(2):',r,'|',z)
