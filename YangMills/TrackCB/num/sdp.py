"""Track CB pilot: bracket for the mean plaquette by a semidefinite program (floating point, NOT certified).
usage: sdp.py data.txt beta [beta ...]     data.txt from loops.rs"""
import sys, time, numpy as np, scipy.sparse as sp, clarabel
def load(fn):
    L = open(fn).read().split("\n"); i = 0
    n = int(L[0].split()[1]); fam = [tuple(map(int, x.split())) for x in L[1:n+1]]; i = n + 1
    g = int(L[i].split()[1]); G = np.array([L[i+1+k].split() for k in range(g)], dtype=int); i += g + 1
    assert L[i] == "GRAM"; M = np.array([L[i+1+k].split() for k in range(n)], dtype=int); i += n + 1
    assert L[i] == "EQS"; i += 1; E = []
    while not L[i].startswith("VARS"):
        r = list(map(int, L[i].split())); E.append([(r[k], r[k+1]/2, r[k+2]/2) for k in range(0, len(r), 3)]); i += 1
    nv = int(L[i].split()[1]); V = [tuple(map(int, x.split())) for x in L[i+1:i+1+nv]]
    return fam, G, M, E, V
def irreps(G):
    """real irreps of the group acting by the permutations G (made faithful), as arrays D[h,i,j]"""
    key = {tuple(p): k for k, p in enumerate(G)}; m = len(G); assert len(key) == m
    mul = np.array([[key[tuple(G[a][G[b]])] for b in range(m)] for a in range(m)])  # (ab)(x)=a(b(x))
    e = key[tuple(range(G.shape[1]))]; inv = np.argmax(mul == e, axis=1)
    rng = np.random.default_rng(1); c = rng.normal(size=m); c = c + c[inv]
    R = np.zeros((m, m))
    for h in range(m): R[np.arange(m), mul[:, h]] += c[h]      # commutes with left translations
    w, U = np.linalg.eigh(R); out, chars = [], []; i = 0
    while i < m:
        j = i
        while j < m and w[j] - w[i] < 1e-8: j += 1
        V = U[:, i:j]; D = np.stack([V.T @ V[mul[inv[h]]] for h in range(m)])  # (L_h f)(x)=f(h^-1 x)
        ch = np.trace(D, axis1=1, axis2=2)
        if not any(np.allclose(ch, x) for x in chars): out.append(D); chars.append(ch)
        i = j
    assert sum(D.shape[1]**2 for D in out) == m, "group has non-real irreps"
    return out
def blocks(fam, G, M):
    n = len(fam); seen = np.zeros(n, bool); reps = []
    for i in range(n):
        if not seen[i]: reps.append(i); seen[G[:, i]] = True
    B = []
    for D in irreps(G):
        cols = []
        for o in reps:
            d = D.shape[1]; X = np.zeros((n, d))
            for k in range(d): np.add.at(X[:, k], G[:, o], D[:, 0, k])
            u, s, _ = np.linalg.svd(X, full_matrices=False); cols += [u[:, k] for k in range(d) if s[k] > 1e-9*len(G)]
        if cols: B.append(np.array(cols).T)
    return B, reps
def forms(B, M, nv):
    """sparse map loops -> svec(T^t M T)"""
    out = []
    for T in B:
        k = T.shape[1]; rows, cc, vv = [], [], []; r = 0
        sup = [np.nonzero(np.abs(T[:, a]) > 1e-12)[0] for a in range(k)]
        for b in range(k):
            for a in range(b + 1):
                ia, ib = sup[a], sup[b]; w = np.outer(T[ia, a], T[ib, b]).ravel()
                x = np.bincount(M[np.ix_(ia, ib)].ravel(), weights=w, minlength=0); z = np.nonzero(np.abs(x) > 1e-11)[0]
                rows += [r]*len(z); cc += list(z); vv += list(x[z]*(1 if a == b else 2**.5)); r += 1
        out.append((k, sp.csc_matrix((vv, (rows, cc)), shape=(r, nv))))
    return out
def solve(F, E, nv, beta, sign, verbose=False):
    rows, cc, vv = [], [], []; b = []
    for r, eq in enumerate(E):
        s = 0
        for i, a, c in eq:
            x = a + beta*c
            if i == 0: s = x
            elif x: rows.append(r); cc.append(i-1); vv.append(x)
        b.append(-s)
    A = [sp.csc_matrix((vv, (rows, cc)), shape=(len(E), nv-1))]; cones = [clarabel.ZeroConeT(len(E))]
    for k, S in F: A.append(-S[:, 1:]); b += list(S[:, 0].toarray().ravel()); cones.append(clarabel.PSDTriangleConeT(k))
    q = np.zeros(nv-1); q[0] = sign
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10; st.max_threads = 3
    s = clarabel.DefaultSolver(sp.csc_matrix((nv-1, nv-1)), q, sp.vstack(A).tocsc(), np.array(b), cones, st).solve()
    return s
if __name__ == "__main__":
    t = time.time(); fam, G, M, E, V = load(sys.argv[1]); B, reps = blocks(fam, G, M); F = forms(B, M, len(V))
    print(f"family {len(fam)} loops {len(V)} eqs {len(E)} blocks {[k for k,_ in F]} setup {time.time()-t:.1f}s", flush=True)
    for beta in map(float, sys.argv[2:]):
        t = time.time(); r = [solve(F, E, len(V), beta, s) for s in (1, -1)]
        lo, hi = r[0].obj_val, -r[1].obj_val
        print(f"beta {beta}: P in [{lo:.9f}, {hi:.9f}] width {hi-lo:.3e}  {r[0].status} {r[1].status} {time.time()-t:.1f}s", flush=True)
