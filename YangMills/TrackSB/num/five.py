# the rules without two flow couplings that pass A2, A3c, A4: margin (value - c)/error at the scan points where the next doubling does not descend, and at SU(2)
import csv,math
R=[dict(p,beta_err='0') for p in csv.DictReader(open('features.csv'))]
rules={'BLX':([('X',0,-1),('L',1,-2),('B',0,-2)],-1.159),'CXb':([('X',1,1),('C',0,-1),('beta',1,1)],-1.145),'CYb':([('Y',1,1),('C',0,-2),('beta',1,1)],-3.850),'CYu2':([('u2',1,-1),('Y',1,2),('C',1,-2)],-5.436),'u4/u3':([('u3',1,-1),('u4',1,1)],0.141)}
def val(p,r):
    m=e=0
    for f,l,a in r:
        x,s=float(p[f]),float(p[f+'_err']); m+=a*(math.log(x) if l else x); e+=(a*s/(x if l else 1))**2
    return m,math.sqrt(e)
for n,(r,c) in rules.items():
    print(n)
    for p in R:
        if (p['theory'],p['beta'],p['S']) and (p['theory'] in('hig0.68','hig0.7','hig0.75') or p['theory']=='su2w' or p['theory']=='su2' and float(p['beta'])>=2.8) and p['S'] in('8','16'):
            try: u,v=float(p['u3']),float(p['u3_2S'])
            except: continue
            fall = v<u
            if p['theory'].startswith('hig') and not fall: continue
            if p['theory'].startswith('hig') and v!=v: continue
            m,e=val(p,r); 
            if abs(m-c)<3*e or (m>c)==p['theory'].startswith('hig'): print('   ',p['theory'],float(p['beta']),p['S'],'value-c = %.3f +- %.3f'%(m-c,e),'ACCEPTS' if m>c else 'rejects')
print('with C replaced by its free value 3/4, points where the next doubling does not descend (S=16) or the last scale (S=32), hig0.68, hig0.7 at beta 2.7:')
for p in R:
    if p['theory'] in('hig0.68','hig0.7') and p['beta']=='2.7' and p['S'] in('16','32'):
        q=dict(p); q['C']='0.75'; q['C_err']='0'
        print('   ',p['theory'],p['S'],'measured C %.3f(%.3f)'%(float(p['C']),float(p['C_err'])),' '.join('%s %+.2f'%(n,val(q,rules[n][0])[0]-rules[n][1]) for n in('CXb','CYb','CYu2')))
