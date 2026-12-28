# Track MR: tables from the outputs. usage: python analyse.py <dir>   (needs numpy)
import sys, glob, os, numpy as np
D = sys.argv[1]
def rows(f, k): return [l.split() for l in open(f) if l.startswith(k+' ')]
def mcrg(f):
    # Swendsen's matrix, jackknife over bins
    R = rows(f, 'M'); nb = 1+max(int(r[1]) for r in R); lev = 1+max(int(r[2]) for r in R); no = 10
    names = ['P','R12','chair','bent','P2','P3','2x2','R12^2','1x3','L8xyzt']
    d = {(int(r[1]), int(r[2])): np.array(list(map(float, r[3:]))) for r in R}
    print(open(f).readline().strip()[:110])
    print('  plaquettes by level', ' '.join('%.5f' % np.mean([d[b,i][0] for b in range(nb)]) for i in range(lev)))
    for i in range(1, lev):
        for ops in ([0], [0,1], [0,4], [0,1,4], [0,1,3,4], [0,1,2,3,4], [0,1,2,3,4,5,6,7,8,9]):
            def ev(bs):
                A = np.mean([d[b,i][10:110].reshape(10,10) for b in bs], 0)[np.ix_(ops,ops)]
                B = np.mean([d[b,i][110:210].reshape(10,10) for b in bs], 0)[np.ix_(ops,ops)]
                A = (A+A.T)/2; w = np.linalg.eigvals(np.linalg.solve(A, B)); w = w[np.argsort(-abs(w))]; return np.append(abs(w), 0)[:3] if len(ops)>1 else np.array([abs(w[0]),0,0])
            c = ev(range(nb)); j = np.array([ev([b for b in range(nb) if b != x]) for x in range(nb)]); e = np.sqrt((nb-1)*j.var(0))
            print('  step %d, %2d operators: ' % (i, len(ops)), '  '.join('%.3f(%.3f)' % (a, b) for a, b in zip(c, e)), ' ', ','.join(names[o] for o in ops) if len(ops)<10 else 'all')
def hess(f, s2=None):
    print(open(f).readline().strip()[:120]); R = [list(map(float, r[1:])) for r in rows(f, 'H')]; tot = 0; T = {}
    for d, pa, n, h, no in R:
        T.setdefault(round(d), [0, 0]); T[round(d)][0] += n*h*abs(h); T[round(d)][1] += n*no**2
    for d, pa, n, h, no in R[:14]: print('   d=%.3f par=%d links=%5.1f rms=%.4f noise=%.4f' % (d, pa, n, h, no))
    print('   shells (rounded d): ' + '  '.join('%d: %.4f' % (k, np.sign(v[0])*abs(v[0])**.5) for k, v in sorted(T.items())), ' [root of the sum of squares]')
    b = [r for r in R if r[0] > 1.1]; print('   root of the sum of squares: d<=1: %.3f   d>1: %.3f' % (sum(r[2]*r[3]**2 for r in R if r[0] < 1.1)**.5, max(0, sum(r[2]*r[3]*abs(r[3]) for r in b))**.5))
def gain(f):
    # singular values of the linear map dS -> dS' in the rms-force norm: sqrt of eigenvalues of N^-1 N'
    print(open(f).readline().strip()[:110]); R = np.array([list(map(float, r[2:])) for r in rows(f, 'G')]); nv = len(R); names = ['P','R12','chair','bent','P2','P3','2x2','R6^2','1x3','L8xyzt']
    N = R[:,:100].reshape(-1,10,10); C = R[:,100:200].reshape(-1,10,10)
    print('  gain of single operators sqrt(C/N): ' + '  '.join('%s %.2f(%.2f)' % (names[i], np.sign(m)*abs(m)**.5, e/2/max(abs(m),1e-3)**.5) for i in range(10) for q in [C[:,i,i]/N[:,i,i]] for m, e in [(q.mean(), q.std(ddof=1)/nv**.5 if nv > 1 else 0)]))
    for ops in ([0,4], [0,1,4], [0,1,3,4], [0,1,2,3,4], list(range(10))):
        def sv(ix):
            n, c = N[ix].mean(0)[np.ix_(ops,ops)], C[ix].mean(0)[np.ix_(ops,ops)]; n = (n+n.T)/2; L = np.linalg.inv(np.linalg.cholesky(n)); w = np.linalg.eigvalsh(L@((c+c.T)/2)@L.T)[::-1]; return np.sign(w)*abs(w)**.5
        m = sv(list(range(nv))); j = np.array([sv([k for k in range(nv) if k != x]) for x in range(nv)]) if nv > 1 else np.array([m]); e = ((nv-1)*j.var(0))**.5
        print('  %2d operators: ' % len(ops) + '  '.join('%.3f(%.3f)' % (a, b) for a, b in zip(m[:4], e)))
def infl(f):
    h = open(f).readline().split(); box = int([x for x in h if x.startswith('box=')][0][4:]); ny = int([x for x in h if x.startswith('links=')][0][6:])
    I = np.array([list(map(float, r[1:])) for r in rows(f, 'I')]); V = [r for r in open(f) if r.startswith('V')]
    nv = int(I[:,0].max())+1; ds = sorted(set(I[:,1])); out = []; tot = np.zeros(nv); near = np.zeros(nv)
    mv = float([r for r in open(f) if r.startswith('V')][0].split('move=')[1].split()[0]); cap = min(1, 0.5/mv)  # a link cannot move further than the Haar spread 1/2 per direction
    for d in ds:
        s = I[I[:,1]==d]; a2 = s[:,3]; out.append((d, s[0,2], a2.mean(), a2.std(ddof=1)/nv**.5 if nv>1 else 0)); tot += s[0,2]*ny/box**4*np.sign(a2)*abs(a2)**.5*cap; near += s[0,2]*ny/box**4*np.sign(a2)*abs(a2)**.5*cap*(d <= 5)
    print(' '.join(h[2:11])); print('   ', V[0].strip()); print('   Q = sum over y and z of a / n^4 = %.2f +- %.2f;  only d^2 <= 5: %.2f +- %.2f' % (tot.mean(), tot.std(ddof=1)/nv**.5 if nv>1 else 0, near.mean(), near.std(ddof=1)/nv**.5 if nv>1 else 0))
    print('    d^2: a  ' + '  '.join('%d: %.4f(%.4f)' % (d, np.sign(a)*abs(a)**.5, e/(2*max(abs(a),1e-9)**.5)) for d, n, a, e in out[:16]))
def osc(f):
    print(open(f).readline().strip()[:200]); R = np.array([list(map(float, r[1:])) for r in rows(f, 'O')]); nl = int(R[:,0].max())+1; T = sorted(set(R[:,1])); X = R[:,2:].reshape(len(T), nl, -1); h = T[1]-T[0]
    A, B = X[:,:,0], X[:,:,1]
    def integ(F): return np.vstack([np.zeros(nl), np.cumsum((F[1:]+F[:-1])/2*h, 0)])
    def rms2(a, b): m = (a*b).mean(); return m, (a*b).std()/nl**.5
    print('    t      rms true force  | rms (log P - model) relative to t=0 for each model')
    g = [None]*(X.shape[2]-2)
    for k in range(X.shape[2]-2): g[k] = (integ(A-X[:,:,2+k]), integ(B-X[:,:,2+k]))
    t0 = (integ(A), integ(B)); s = lambda m: '%.3f(%.3f)' % (np.sign(m[0])*abs(m[0])**.5, m[1]/2/max(abs(m[0]),1e-4)**.5)
    for i, t in enumerate(T): print('    %.3f  %s  logP %s | ' % (t, s(rms2(A[i], B[i])), s(rms2(t0[0][i], t0[1][i]))), ' '.join(s(rms2(a[i], b[i])) for a, b in g))
    # largest rms difference between two points of the path
    for k, (a, b) in enumerate(g):
        best = max((rms2(a[i]-a[j], b[i]-b[j]) for i in range(len(T)) for j in range(i)), key=lambda m: m[0]); print('    model %d: largest rms change on the path' % k, s(best))
for f in sorted(glob.glob(D+'/*.txt')):
    b = os.path.basename(f)
    if len(sys.argv) > 2 and not b.startswith(sys.argv[2]) or not os.path.exists(f[:-4]+'.done'): continue
    print('\n==', b)
    if b[0] == 'A': print(''.join(l for l in open(f)))
    elif b[0] == 'M': mcrg(f)
    elif b[0] == 'G': gain(f)
    elif b[0] == 'H': hess(f)
    elif b[0] == 'I': infl(f)
    elif b[0] == 'O': osc(f)
