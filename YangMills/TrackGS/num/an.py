# Track GS: k_L from Q = Q*, then the least slack and the excess of the plain step, by the rules of CRITERIA.txt. Usage: python3 an.py rowsB.csv [rowsB4.csv ...]
import sys, math, collections
c0 = 3*math.pi**2/11; b = 51/121; l2 = math.log(2)
Psi = lambda k: c0*k-b*math.log(1+k)
Slk = lambda k: math.log(k/(1+k))-1/math.log(3+k)
plain = {} # plain step on the orbit, from fits*.txt: the same curve for all N to 1e-4
for f in ("fits.txt", "fits4.txt"):
    for l in open(f):
        w = l.split()
        if w and w[0] in ("SU(2)", "SU(3)"): plain[float(w[2])] = float(w[6])
ks = sorted(plain)
def step(k):
    i = min(max(1, next((j for j, x in enumerate(ks) if x >= k), len(ks)-1)), len(ks)-1); a, d = ks[i-1], ks[i]
    return plain[a]+(k-a)*(plain[d]-plain[a])/(d-a)
R = collections.defaultdict(list)
OLD = '-old' in sys.argv
for f in [x for x in sys.argv[1:] if x != '-old']:
    for l in open(f):
        w = l.strip().split(',')
        if w[0].startswith('w/') and (len(w[0].split('_')[0]) == 3 or w[1] == '4'): R[int(w[1]), int(w[2])].append((float(w[0].split('_')[1][:-4]), float(w[6]), max(float(w[7]), 1e-3), w[5]))
K = {}
import random
def iso(P):
    B = []
    for k, q, w in P:
        B.append([q, w, [k]])
        while len(B) > 1 and B[-2][0] >= B[-1][0]: b2 = B.pop(); a = B.pop(); B.append([(a[0]*a[1]+b2[0]*b2[1])/(a[1]+b2[1]), a[1]+b2[1], a[2]+b2[2]])
    return [(k, b[0]) for b in B for k in b[2]]
def cross(P, qs):
    I = iso(P)
    if I[0][1] >= qs or I[-1][1] < qs: return None
    for (k, q), (k2, q2) in zip(I, I[1:]):
        if q < qs <= q2: return k+(k2-k)*(qs-q)/(q2-q), k2-k
for (N, L), v in sorted(R.items()):
    if OLD: break
    D = {}
    for k, q, e, _ in v: D.setdefault(k, []).append((q, 4*e*e))
    P = [(k, sum(q/s for q, s in x)/sum(1/s for _, s in x), sum(1/s for _, s in x)) for k, x in sorted(D.items())]; r = []; rnd = random.Random(7)
    for qs in (0.75, 0.65, 0.85):
        c = cross(P, qs)
        if c is None: break
        z = [cross([(k, rnd.gauss(q, w**-0.5), w) for k, q, w in P], qs) for _ in range(500)]; z = [x[0] for x in z if x]; m = sum(z)/len(z); r.append((c[0], max(c[1]/4, math.sqrt(sum((x-m)**2 for x in z)/len(z)))))
    print(f"SU({N}) L {L}: " + (f"k_L = {r[0][0]:.4f}({r[0][1]:.4f})  at Q* 0.65 {r[1][0]:.4f}  0.85 {r[2][0]:.4f}" if len(r) == 3 else "no crossing for all three Q*"))
    print("    ", "  ".join(f"{k:g}:{q:.3f}({w**-0.5:.3f})" for k, q, w in P))
    if len(r) == 3: K[N, L] = r
for (N, L), v in sorted(R.items()):
    if not OLD: break
    q0 = 1/3 if N == 2 else 0.5; g = lambda q: math.log((q-q0)/(1-q)); P = [(k, g(q), e*(1/(q-q0)+1/(1-q))) for k, q, e, _ in v if q > q0+0.1 and q-q0 > 2*e and q < 0.93]
    if len(P) < 2: print(N, L, "too few points", sorted(v)); continue
    s = sum(1/e**2 for *_, e in P); mx = sum(k/e**2 for k, _, e in P)/s; my = sum(y/e**2 for _, y, e in P)/s; sx = sum((k-mx)**2/e**2 for k, _, e in P); m = sum((k-mx)*(y-my)/e**2 for k, y, e in P)/sx
    chi = sum(((y-my-m*(k-mx))/e)**2 for k, y, e in P)/max(1, len(P)-2); f = math.sqrt(max(1, chi)); r = []
    for q in (0.75, 0.65, 0.85): x = mx+(g(q)-my)/m; r.append((x, f/abs(m)*math.sqrt(1/s+(x-mx)**2/sx)))
    K[N, L] = r; print(f"SU({N}) L {L}: k_L = {r[0][0]:.4f}({r[0][1]:.4f})  at Q* 0.65 {r[1][0]:.4f}  0.85 {r[2][0]:.4f}  points {len(P)} chi2/dof {chi:.2f}  k range {P[0][0] if P else 0}..")
    print("    ", "  ".join(f"{k:g}:{q:.3f}({e:.3f})" for k, q, e, _ in sorted(v)))
for (N, L) in sorted(K):
    if (N, 2*L) not in K: continue
    def ex(i, d1=0, d2=0): a, d = K[N, L][i][0]+d1, K[N, 2*L][i][0]+d2; return (l2-Psi(d)+Psi(a))/(Slk(d)-Slk(a)), (a-step(d))*l2/(d-a), d-a
    e1, e2 = K[N, L][0][1], K[N, 2*L][0][1]; c = ex(0); st = [math.hypot(ex(0, e1)[j]-c[j], ex(0, 0, e2)[j]-c[j]) for j in range(3)]; o = [c, ex(1), ex(2)]; sy = [(max(x[j] for x in o)-min(x[j] for x in o))/2 for j in range(3)]; er = [2*st[j]+sy[j] for j in range(3)]
    v1 = "refuted" if c[1] > er[1] else "supported" if c[1] < -er[1] else "undecided"; t = lambda M: "supported" if c[0]+er[0] < M else "refuted" if c[0]-er[0] > M else "undecided"
    print(f"SU({N}) {L}->{2*L}: change of k {c[2]:.4f} +- {er[2]:.4f}; two loops {l2/(c0-b/(1+K[N,L][0][0]+c[2]/2)):.4f}; plain step excess {c[1]:+.3f} +- {er[1]:.3f} {v1}; least M {c[0]:+.2f} +- {er[0]:.2f} (sigma {st[0]:.2f}, sys {sy[0]:.2f}), M=5 {t(5)}, M=10 {t(10)}, power {'yes' if er[0] < 2.5 else 'NO'}")
