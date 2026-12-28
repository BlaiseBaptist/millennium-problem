// Track OL numerics: cost of the best lift of a slow colour rotation. Lattice routines follow TrackRM/num/rm.rs.
// rustc -O -C target-cpu=native ol.rs ; ./ol su2|higgs|u1 N beta kappa nconf(per chain) ntherm seed lift(0|1) [sep]
// Action -beta sum 1/2 tr U_p - kappa sum phi_x.Ad(U)phi_y, |phi|=1. One chain per thread, NC chains.
use std::thread;
const D: usize = 4; const NC: usize = 6; const NW: usize = 24; const NK: usize = 5; const PI2: f64 = 6.283185307179586;
type Q = [f64; 4]; type V3 = [f64; 3]; type F = Vec<V3>; type LF = Vec<[V3; D]>; type Conf = Vec<[Q; D]>; type M3 = [[f64; 3]; 3]; type G = [[f64; 3]; NW];
fn mul(a: &Q, b: &Q) -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]] }
fn dag(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
fn norm(a: &mut Q) { let n = (a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]).sqrt(); for x in a.iter_mut() { *x /= n; } }
fn cross(a: &V3, b: &V3) -> V3 { [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]] }
fn dot(a: &V3, b: &V3) -> f64 { a[0]*b[0]+a[1]*b[1]+a[2]*b[2] }
fn ad(u: &Q, v: &V3) -> V3 { let w = [u[1], u[2], u[3]]; let t = cross(&w, v); let s = cross(&w, &t); [v[0]+2.0*(u[0]*t[0]+s[0]), v[1]+2.0*(u[0]*t[1]+s[1]), v[2]+2.0*(u[0]*t[2]+s[2])] }
fn qexp(v: &V3) -> Q { let t = dot(v, v).sqrt(); let s = if t < 1e-12 { 1.0 } else { t.sin()/t }; [t.cos(), s*v[0], s*v[1], s*v[2]] }
struct Rng(u64);
impl Rng { fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn u(&mut self) -> f64 { ((self.n() >> 11) as f64 + 0.5)/9007199254740992.0 }
    fn g(&mut self) -> f64 { (-2.0*self.u().ln()).sqrt()*(PI2*self.u()).cos() }
    fn s(&mut self) -> f64 { if self.n() >> 63 == 0 { 1.0 } else { -1.0 } } }
struct Lat { n: usize, v: usize, up: Vec<[u32; D]>, dn: Vec<[u32; D]>, x: Vec<[u16; D]> }
fn lat(n: usize) -> Lat { let v = n.pow(D as u32); let mut up = vec![[0; D]; v]; let mut dn = vec![[0; D]; v]; let mut xs = vec![[0u16; D]; v];
    for s in 0..v { let mut t = s; for m in 0..D { xs[s][m] = (t % n) as u16; t /= n; } let mut st = 1; for m in 0..D { let c = xs[s][m] as usize; up[s][m] = (s-c*st+((c+1)%n)*st) as u32; dn[s][m] = (s-c*st+((c+n-1)%n)*st) as u32; st *= n; } }
    Lat { n, v, up, dn, x: xs } }
fn staple(l: &Lat, u: &Conf, s: usize, m: usize) -> Q { let mut a = [0.0; 4];
    for k in 0..D { if k == m { continue; } let sm = l.up[s][m] as usize; let sk = l.up[s][k] as usize; let dk = l.dn[s][k] as usize; let dkm = l.up[dk][m] as usize;
        let p = mul(&mul(&u[sm][k], &dag(&u[sk][m])), &dag(&u[s][k])); let q = mul(&mul(&dag(&u[dkm][k]), &dag(&u[dk][m])), &u[dk][k]); for i in 0..4 { a[i] += p[i]+q[i]; } } a }
#[derive(Clone, Copy, PartialEq)] enum Th { Su2, Higgs, U1 }
fn sweep(l: &Lat, u: &mut Conf, ph: &mut F, th: Th, beta: f64, kap: f64, rg: &mut Rng, over: bool, acc: &mut (f64, f64)) {
    for m in 0..D { for s in 0..l.v { let a = staple(l, u, s, m);
        if th == Th::U1 { let old = u[s][m]; let mut t = old[3].atan2(old[0]); let e = |t: f64| beta*(t.cos()*a[0]-t.sin()*a[3]);
            if over { t = 2.0*(-a[3]).atan2(a[0])-t; } else { for _ in 0..4 { let c = t+1.4*(2.0*rg.u()-1.0); if rg.u().ln() < e(c)-e(t) { t = c; } } } u[s][m] = [t.cos(), 0.0, 0.0, t.sin()]; continue; }
        let k = (a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]).sqrt(); if k < 1e-12 { continue; } let w = [a[0]/k, a[1]/k, a[2]/k, a[3]/k];
        let mut g = if over { mul(&mul(&dag(&w), &dag(&u[s][m])), &dag(&w)) } else { let bk = beta*k; let mut x0;
            loop { let (r1, r2, r3) = (rg.u(), rg.u(), rg.u()); let c = (PI2*r2).cos(); let lam = -(r1.ln()+c*c*r3.ln())/(2.0*bk); let r4 = rg.u(); x0 = 1.0-2.0*lam; if r4*r4 <= 1.0-lam { break; } }
            let z = 2.0*rg.u()-1.0; let p = PI2*rg.u(); let rr = (1.0-x0*x0).max(0.0).sqrt(); let st = (1.0-z*z).sqrt(); mul(&[x0, rr*st*p.cos(), rr*st*p.sin(), rr*z], &dag(&w)) };
        norm(&mut g);
        if th == Th::Higgs { let y = l.up[s][m] as usize; let d = kap*(dot(&ph[s], &ad(&g, &ph[y]))-dot(&ph[s], &ad(&u[s][m], &ph[y]))); acc.1 += 1.0; if rg.u().ln() >= d { continue; } acc.0 += 1.0; }
        u[s][m] = g; } }
    if th == Th::Higgs { for s in 0..l.v { let mut h = [0.0; 3]; for m in 0..D { let y = l.up[s][m] as usize; let z = l.dn[s][m] as usize; let a = ad(&u[s][m], &ph[y]); let b = ad(&dag(&u[z][m]), &ph[z]); for i in 0..3 { h[i] += kap*(a[i]+b[i]); } }
        let k = dot(&h, &h).sqrt(); if k < 1e-12 { continue; } let e = [h[0]/k, h[1]/k, h[2]/k];
        if over { let c = 2.0*dot(&e, &ph[s]); for i in 0..3 { ph[s][i] = c*e[i]-ph[s][i]; } }
        else { let r = rg.u(); let c = (1.0+(r+(1.0-r)*(-2.0*k).exp()).ln()/k).max(-1.0).min(1.0); let sn = (1.0-c*c).sqrt(); let mut t = [rg.g(), rg.g(), rg.g()]; let q = dot(&t, &e); for i in 0..3 { t[i] -= q*e[i]; } let q = dot(&t, &t).sqrt(); for i in 0..3 { ph[s][i] = c*e[i]+sn*t[i]/q; } } }
        for s in 0..l.v { let q = dot(&ph[s], &ph[s]).sqrt(); for i in 0..3 { ph[s][i] /= q; } } }
}
fn force(l: &Lat, u: &Conf) -> LF { (0..l.v).map(|s| { let mut o = [[0.0; 3]; D]; for m in 0..D { let w = mul(&u[s][m], &staple(l, u, s, m)); o[m] = [w[1], w[2], w[3]]; } o }).collect() }
fn flow(l: &Lat, u: &mut Conf, t: f64) { let ns = (t/0.05).ceil().max(1.0) as usize; let e = t/ns as f64; let mut z = vec![[[0.0f64; 3]; D]; l.v];
    for _ in 0..ns { for (cz, cf) in [(0.0, 0.25), (-17.0/9.0, 8.0/9.0), (-1.0, 0.75)] { let f = force(l, u);
        for s in 0..l.v { for m in 0..D { for i in 0..3 { z[s][m][i] = -cf*f[s][m][i]*e+cz*z[s][m][i]; } } }
        for s in 0..l.v { for m in 0..D { let mut g = mul(&qexp(&z[s][m]), &u[s][m]); norm(&mut g); u[s][m] = g; } } } } }
fn plaq(l: &Lat, u: &Conf) -> f64 { let mut t = 0.0; for s in 0..l.v { for m in 0..D { t += mul(&u[s][m], &staple(l, u, s, m))[0]; } } t/(l.v*24) as f64 }
fn lap(l: &Lat, u: &Conf, f: &F, o: &mut F) { for s in 0..l.v { let mut r = [8.0*f[s][0], 8.0*f[s][1], 8.0*f[s][2]]; for m in 0..D { let y = l.up[s][m] as usize; let z = l.dn[s][m] as usize; let a = ad(&u[s][m], &f[y]); let b = ad(&dag(&u[z][m]), &f[z]); for i in 0..3 { r[i] -= a[i]+b[i]; } } o[s] = r; } }
fn ip(a: &F, b: &F) -> f64 { a.iter().zip(b).map(|(x, y)| dot(x, y)).sum() }
fn jac(a: &mut Vec<Vec<f64>>) -> (Vec<f64>, Vec<Vec<f64>>) { let n = a.len(); let mut v = vec![vec![0.0; n]; n]; for i in 0..n { v[i][i] = 1.0; }
    for _ in 0..40 { for p in 0..n { for q in p+1..n { if a[p][q].abs() < 1e-300 { continue; } let th = (a[q][q]-a[p][p])/(2.0*a[p][q]); let t = if th == 0.0 { 1.0 } else { th.signum()/(th.abs()+(th*th+1.0).sqrt()) }; let c = 1.0/(t*t+1.0).sqrt(); let s = t*c;
        for k in 0..n { let (x, y) = (a[k][p], a[k][q]); a[k][p] = c*x-s*y; a[k][q] = s*x+c*y; } for k in 0..n { let (x, y) = (a[p][k], a[q][k]); a[p][k] = c*x-s*y; a[q][k] = s*x+c*y; }
        for k in 0..n { let (x, y) = (v[k][p], v[k][q]); v[k][p] = c*x-s*y; v[k][q] = s*x+c*y; } } } } ((0..n).map(|i| a[i][i]).collect(), v) }
fn eig3(a: &M3) -> (V3, M3) { let mut b: Vec<Vec<f64>> = a.iter().map(|r| r.to_vec()).collect(); let (e, v) = jac(&mut b); let mut o = [0, 1, 2]; o.sort_by(|&x, &y| e[y].partial_cmp(&e[x]).unwrap()); let mut ev = [0.0; 3]; let mut w = [[0.0; 3]; 3]; for k in 0..3 { ev[k] = e[o[k]]; for i in 0..3 { w[k][i] = v[i][o[k]]; } } (ev, w) } // rows = eigenvectors, descending
// three lowest modes of the adjoint Laplacian of the flowed links w; x is the working block (warm start)
fn sub(l: &Lat, w: &Conf, x: &mut Vec<F>) -> (f64, f64) { let nb = x.len(); let top = 16.0; let mut cut = 1.0; let mut out = (0.0, 0.0);
    for it in 0..200 { let deg = 40; let (c, h) = ((top+cut)/2.0, (top-cut)/2.0);
        for f in x.iter_mut() { let mut p0 = f.clone(); let mut p1 = vec![[0.0; 3]; l.v]; lap(l, w, &p0, &mut p1); for s in 0..l.v { for i in 0..3 { p1[s][i] = (p1[s][i]-c*p0[s][i])/h; } } let mut t = p1.clone();
            for _ in 1..deg { lap(l, w, &p1, &mut t); for s in 0..l.v { for i in 0..3 { let y = 2.0*(t[s][i]-c*p1[s][i])/h-p0[s][i]; p0[s][i] = p1[s][i]; p1[s][i] = y; } } } *f = p1; }
        for i in 0..nb { for _ in 0..2 { for j in 0..i { let (a, b) = x.split_at_mut(i); let c = ip(&a[j], &b[0]); for s in 0..l.v { for k in 0..3 { b[0][s][k] -= c*a[j][s][k]; } } } let n = ip(&x[i], &x[i]).sqrt(); for s in 0..l.v { for k in 0..3 { x[i][s][k] /= n; } } } }
        let ax: Vec<F> = x.iter().map(|f| { let mut o = vec![[0.0; 3]; l.v]; lap(l, w, f, &mut o); o }).collect(); let mut h: Vec<Vec<f64>> = (0..nb).map(|i| (0..nb).map(|j| ip(&x[i], &ax[j])).collect()).collect(); let (e, v) = jac(&mut h); let mut o: Vec<usize> = (0..nb).collect(); o.sort_by(|&a, &b| e[a].partial_cmp(&e[b]).unwrap());
        let rot = |z: &Vec<F>| -> Vec<F> { o.iter().map(|&c| { let mut f = vec![[0.0; 3]; l.v]; for j in 0..nb { for s in 0..l.v { for k in 0..3 { f[s][k] += v[j][c]*z[j][s][k]; } } } f }).collect() };
        let nx = rot(x); let na = rot(&ax); *x = nx; let mut res = 0.0f64; for i in 0..3 { let m = e[o[i]]; res = res.max((0..l.v).map(|s| (0..3).map(|k| (na[i][s][k]-m*x[i][s][k]).powi(2)).sum::<f64>()).sum::<f64>().sqrt()); }
        cut = (e[o[nb-1]]*1.05+1e-3).min(3.0); out = ((e[o[0]]+e[o[1]]+e[o[2]])/3.0, e[o[3]]); if res < 1e-9 { break; } } out }
type Fr = Vec<M3>; // [site][mode][colour], mean square of each mode 1
fn frame(l: &Lat, x: &Vec<F>, refr: Option<&Fr>) -> Fr { let q = (l.v as f64).sqrt(); let mut m: Fr = (0..l.v).map(|s| { let mut o = [[0.0; 3]; 3]; for i in 0..3 { for k in 0..3 { o[i][k] = q*x[i][s][k]; } } o }).collect();
    if let Some(r) = refr { let mut a = [[0.0; 3]; 3]; for s in 0..l.v { for i in 0..3 { for j in 0..3 { a[i][j] += dot(&r[s][i], &m[s][j])/l.v as f64; } } } // O = (A A^T)^{-1/2} A
        let mut b = [[0.0; 3]; 3]; for i in 0..3 { for j in 0..3 { b[i][j] = dot(&a[i], &a[j]); } } let (e, w) = eig3(&b); let mut h = [[0.0; 3]; 3]; for i in 0..3 { for j in 0..3 { for k in 0..3 { h[i][j] += w[k][i]*w[k][j]/e[k].sqrt(); } } }
        let mut o = [[0.0; 3]; 3]; for i in 0..3 { for j in 0..3 { for k in 0..3 { o[i][j] += h[i][k]*a[k][j]; } } }
        for s in 0..l.v { let t = m[s]; for i in 0..3 { for c in 0..3 { m[s][i][c] = (0..3).map(|j| o[i][j]*t[j][c]).sum(); } } } } m }
fn wv(w: usize) -> (usize, usize, usize) { let d = w/6; let r = w%6; let m = (d+1+r/2)%D; (d, m, r%2) } // momentum direction, link direction, cos/sin
fn wave(l: &Lat, s: usize, d: usize, c: usize, shift: f64) -> f64 { let t = PI2*(l.x[s][d] as f64+shift)/l.n as f64; if c == 0 { t.cos() } else { t.sin() } }
// sum_x f_w(x) M_x e_i . Y[x][m_w]
fn proj(l: &Lat, m: &Fr, y: &LF) -> G { let mut o = [[0.0; 3]; NW]; for s in 0..l.v { let mut t = [[0.0; 3]; D]; for n in 0..D { for i in 0..3 { t[n][i] = dot(&m[s][i], &y[s][n]); } } for w in 0..NW { let (d, n, c) = wv(w); let f = wave(l, s, d, c, 0.0); for i in 0..3 { o[w][i] += f*t[n][i]; } } } o }
fn cg(l: &Lat, u: &Conf, b: &F, m2: f64) -> F { let mut x = vec![[0.0; 3]; l.v]; let mut r = b.clone(); let mut p = r.clone(); let mut q = r.clone(); let mut rr = ip(&r, &r); let r0 = rr;
    for _ in 0..2000 { if rr <= 1e-20*r0 { break; } lap(l, u, &p, &mut q); for s in 0..l.v { for i in 0..3 { q[s][i] += m2*p[s][i]; } } let al = rr/ip(&p, &q); for s in 0..l.v { for i in 0..3 { x[s][i] += al*p[s][i]; r[s][i] -= al*q[s][i]; } } let n = ip(&r, &r); let be = n/rr; rr = n; for s in 0..l.v { for i in 0..3 { p[s][i] = r[s][i]+be*p[s][i]; } } } x }
fn gfield(l: &Lat, u: &Conf, m2: f64) -> LF { let fo = force(l, u); let mut o = vec![[[0.0; 3]; D]; l.v]; for m in 0..D { let b: F = fo.iter().map(|x| x[m]).collect(); let y = cg(l, u, &cg(l, u, &b, m2), m2); for s in 0..l.v { o[s][m] = y[s]; } } o }
fn der(l: &Lat, u: &Conf, g: &LF, s: usize, n: usize, m: usize) -> V3 { let y = l.up[s][n] as usize; let z = l.dn[s][n] as usize; let p = ad(&u[s][n], &g[y][m]); let q = ad(&dag(&u[z][n]), &g[z][m]); [0.5*(p[0]-q[0]), 0.5*(p[1]-q[1]), 0.5*(p[2]-q[2])] }
struct Lift { g0: LF, g1: LF }
// inner products <V^{k,i}_w, X> for the five trial types: 0 plain, 1 f a x D_n G_m, 2 same with mass 1, 3 f a x D_m G_n, 4 curl(f) a x G
fn pair(l: &Lat, u: &Conf, m: &Fr, lf: &Lift, x: &LF) -> [G; NK] { let mut y = vec![vec![[[0.0; 3]; D]; l.v]; 3];
    for s in 0..l.v { for n in 0..D { for k in 0..D { let c = cross(&der(l, u, &lf.g0, s, n, k), &x[s][k]); let e = cross(&der(l, u, &lf.g1, s, n, k), &x[s][k]); let h = cross(&der(l, u, &lf.g0, s, k, n), &x[s][k]); for i in 0..3 { y[0][s][n][i] += c[i]; y[1][s][n][i] += e[i]; y[2][s][n][i] += h[i]; } } } }
    let mut sp = [[0.0; 3]; NW]; for s in 0..l.v { for w in 0..NW { let (d, n, c) = wv(w); let f = 0.5*(wave(l, s, d, c, 1.0)-wave(l, s, d, c, -1.0)); let a = cross(&lf.g0[s][n], &x[s][d]); let b = cross(&lf.g0[s][d], &x[s][n]); let t = [f*(a[0]-b[0]), f*(a[1]-b[1]), f*(a[2]-b[2])]; for i in 0..3 { sp[w][i] += dot(&m[s][i], &t); } } }
    [proj(l, m, x), proj(l, m, &y[0]), proj(l, m, &y[1]), proj(l, m, &y[2]), sp] }
// link field sum_{w,i} z_{wi} V^{k,i}_w
fn field(l: &Lat, u: &Conf, m: &Fr, lf: Option<&Lift>, k: usize, z: &G) -> LF { let mut o = vec![[[0.0; 3]; D]; l.v];
    for s in 0..l.v { let mut a = [[0.0; 3]; D]; for w in 0..NW { let (d, n, c) = wv(w); let mut t = [0.0; 3]; for i in 0..3 { for j in 0..3 { t[j] += z[w][i]*m[s][i][j]; } }
            if k < 4 { let f = wave(l, s, d, c, 0.0); for j in 0..3 { a[n][j] += f*t[j]; } } else { let g = &lf.unwrap().g0; let f = 0.5*(wave(l, s, d, c, 1.0)-wave(l, s, d, c, -1.0)); let p = cross(&t, &g[s][n]); let q = cross(&t, &g[s][d]); for j in 0..3 { o[s][d][j] += f*p[j]; o[s][n][j] -= f*q[j]; } } }
        if k == 0 { o[s] = a; } else if k < 4 { let q = lf.unwrap(); for n in 0..D { for r in 0..D { let e = match k { 1 => der(l, u, &q.g0, s, n, r), 2 => der(l, u, &q.g1, s, n, r), _ => der(l, u, &q.g0, s, r, n) }; let c = cross(&a[n], &e); for j in 0..3 { o[s][r][j] += c[j]; } } } } } o }
fn shift(l: &Lat, u: &Conf, v: &LF, e: f64) -> Conf { (0..l.v).map(|s| { let mut o = u[s]; for m in 0..D { let y = v[s][m]; let mut g = mul(&qexp(&[e*y[0], e*y[1], e*y[2]]), &u[s][m]); norm(&mut g); o[m] = g; } o }).collect() }
struct Obs { m: Fr, g: [G; 2], x: Vec<F>, e: f64, mu: (f64, f64) }
fn obs(l: &Lat, u: &Conf, th: Th, x0: &Vec<F>, refr: Option<&Fr>) -> Obs { let t0 = (l.n as f64/4.0).powi(2)/8.0; let mut w = u.clone(); flow(l, &mut w, t0); let mut x = x0.clone(); let mut mu = (0.0, 0.0);
    let m = if th == Th::U1 { vec![[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]; l.v] } else { mu = sub(l, &w, &mut x); frame(l, &x, refr) };
    let g0 = proj(l, &m, &force(l, &w)); let e = t0*t0*24.0*(1.0-plaq(l, &w)); flow(l, &mut w, 1.25*t0); let g1 = proj(l, &m, &force(l, &w)); Obs { m, g: [g0, g1], x, e, mu } }
fn basis(g: &G, h: usize) -> M3 { let mut a = [[0.0; 3]; 3]; for w in 0..NW { if (w/12) == h { for i in 0..3 { for j in 0..3 { a[i][j] += g[w][i]*g[w][j]; } } } } eig3(&a).1 }
fn higgsdir(l: &Lat, m: &Fr, ph: &F) -> (V3, f64) { let mut n = [0.0; 3]; for s in 0..l.v { for i in 0..3 { n[i] += dot(&m[s][i], &ph[s])/l.v as f64; } } let q = dot(&n, &n).sqrt(); ([n[0]/q, n[1]/q, n[2]/q], q) }
fn main() { let a: Vec<String> = std::env::args().collect(); let th = match a[1].as_str() { "su2" => Th::Su2, "higgs" => Th::Higgs, _ => Th::U1 }; let n: usize = a[2].parse().unwrap(); let beta: f64 = a[3].parse().unwrap(); let kap: f64 = a[4].parse().unwrap(); let nc: usize = a[5].parse().unwrap(); let nt: usize = a[6].parse().unwrap(); let seed: u64 = a[7].parse().unwrap(); let lift = a[8] == "1"; let sep: usize = a.get(9).map(|x| x.parse().unwrap()).unwrap_or(5); let eps: f64 = a.get(10).map(|x| x.parse().unwrap()).unwrap_or(1e-3);
    let l = lat(n); let p2 = 4.0*(PI2/2.0/n as f64).sin().powi(2); let flat = p2*l.v as f64/2.0; let nz = NW as f64;
    let cols: Vec<usize> = if th == Th::U1 { vec![2] } else { vec![0, 1, 2] }; let ncol = cols.len() as f64;
    // tree level response on the trivial configuration, frame fixed
    let tree: [f64; 2] = { let u: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let id: Fr = vec![[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]; l.v]; let mut z = [[0.0; 3]; NW]; z[0][2] = 1.0; let v = field(&l, &u, &id, None, 0, &z); let o = obs(&l, &shift(&l, &u, &v, 1e-4), Th::U1, &vec![], None); [o.g[0][0][2]/1e-4, o.g[1][0][2]/1e-4] };
    if a[8] == "5" { five(&l, th, beta, kap, nc, nt, seed, sep); return; } if a[8] == "4" { four(&l, th, beta, kap, nc, nt, seed, sep); return; }
    // record: see names below
    let chains: Vec<(Vec<Vec<f64>>, f64)> = thread::scope(|sc| { let hs: Vec<_> = (0..NC).map(|c| { let (l, cols, tree) = (&l, &cols, &tree); sc.spawn(move || { let mut rg = Rng(seed*1000003+c as u64*777767777+17); let mut u: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let mut ph: F = vec![[0.0, 0.0, 1.0]; l.v]; let mut ac = (0.0, 0.0); let mut out = vec![];
        let mut upd = |u: &mut Conf, ph: &mut F, rg: &mut Rng, k: usize| for _ in 0..k { sweep(l, u, ph, th, beta, kap, rg, false, &mut ac); for _ in 0..3 { sweep(l, u, ph, th, beta, kap, rg, true, &mut ac); } };
        upd(&mut u, &mut ph, &mut rg, nt); let mut x: Vec<F> = (0..6).map(|_| (0..l.v).map(|_| [rg.g(), rg.g(), rg.g()]).collect()).collect();
        for _ in 0..nc { upd(&mut u, &mut ph, &mut rg, sep); let o = obs(l, &u, th, &x, None); x = o.x.clone(); let mut z = [[0.0; 3]; NW]; for w in 0..NW { for &i in cols { z[w][i] = rg.s(); } }
            let v = field(l, &u, &o.m, None, 0, &z); let op = obs(l, &shift(l, &u, &v, eps), th, &o.x, Some(&o.m)); let om = obs(l, &shift(l, &u, &v, -eps), th, &o.x, Some(&o.m)); let dg = |t: usize, w: usize, i: usize| (op.g[t][w][i]-om.g[t][w][i])/(2.0*eps);
            let mut r = vec![0.0; 40]; let cw = 1.0/(nz*cols.len() as f64); // g in units of tree response, so v = Var*beta*flat/tree^2, r = response/tree
            let nv = |t1: usize, t2: usize| beta*flat/(tree[t1]*tree[t2]);
            r[0] = plaq(l, &u); r[1] = o.e; r[2] = o.mu.0*(l.n*l.n) as f64; r[3] = o.mu.1*(l.n*l.n) as f64;
            for w in 0..NW { let mut q = 0.0; for &i in cols { r[4] += cw*o.g[0][w][i].powi(2)*nv(0, 0); r[5] += cw*o.g[0][w][i]*o.g[1][w][i]*nv(0, 1); r[6] += cw*o.g[1][w][i].powi(2)*nv(1, 1); r[7] += cw*z[w][i]*dg(0, w, i)/tree[0]; r[8] += cw*z[w][i]*dg(1, w, i)/tree[1]; q += o.g[0][w][i].powi(2)*nv(0, 0); } r[9] += q*q/nz; r[10] += q*q*q/nz; }
            if th != Th::U1 { for h in 0..2 { let (e, ep, em) = (basis(&o.g[0], h), basis(&op.g[0], h), basis(&om.g[0], h)); for w in 0..NW { if w/12 == h { continue; } for k in 0..3 { let gg = dot(&e[k], &o.g[0][w]); let zz = dot(&e[k], &z[w]); let d: V3 = [dg(0, w, 0), dg(0, w, 1), dg(0, w, 2)]; let s = |b: &M3| if dot(&b[k], &e[k]) > 0.0 { 1.0 } else { -1.0 };
                r[11+k] += gg*gg*nv(0, 0)/nz; r[14+k] += zz*dot(&e[k], &d)/tree[0]/nz; r[17+k] += zz*(s(&ep)*dot(&ep[k], &op.g[0][w])-s(&em)*dot(&em[k], &om.g[0][w]))/(2.0*eps)/tree[0]/nz; } } } }
            if th == Th::Higgs { let (n0, q) = higgsdir(l, &o.m, &ph); r[20] = q; for w in 0..NW { let gg = dot(&n0, &o.g[0][w]); let zz = dot(&n0, &z[w]); let d: V3 = [dg(0, w, 0), dg(0, w, 1), dg(0, w, 2)]; let g2 = dot(&o.g[0][w], &o.g[0][w]); r[21] += gg*gg*nv(0, 0)/nz; r[22] += 0.5*(g2-gg*gg)*nv(0, 0)/nz; let t = zz*dot(&n0, &d)/tree[0]; r[23] += t/nz; r[24] += 0.5*(dot(&z[w], &d)/tree[0]-t)/nz; }
                r[25] = (0..l.v).map(|s| (0..D).map(|m| dot(&ph[s], &ad(&u[s][m], &ph[l.up[s][m] as usize]))).sum::<f64>()).sum::<f64>()/(4*l.v) as f64; }
            if lift { let mk = |u: &Conf| Lift { g0: gfield(l, u, 0.0), g1: gfield(l, u, 1.0) }; let lf = mk(&u); let fo = force(l, &u); let vs = pair(l, &u, &o.m, &lf, &fo); let mut sc = vec![vs; 2];
                for t in 0..2 { let xi: LF = (0..l.v).map(|_| { let mut q = [[0.0; 3]; D]; for m in 0..D { for k in 0..3 { q[m][k] = rg.s(); } } q }).collect(); let e = 3e-3; let mut f = |sg: f64| { let up = shift(l, &u, &xi, sg*e); let t0 = (l.n as f64/4.0).powi(2)/8.0; let mut w = up.clone(); flow(l, &mut w, t0); let mut y = o.x.clone(); sub(l, &w, &mut y); let m = frame(l, &y, Some(&o.m)); pair(l, &up, &m, &mk(&up), &xi) }; let (p, q) = (f(1.0), f(-1.0)); for k in 0..NK { for w in 0..NW { for i in 0..3 { sc[t][k][w][i] = beta*vs[k][w][i]-(p[k][w][i]-q[k][w][i])/(2.0*e); } } } }
                for k in 0..NK { for j in 0..NK { let mut t = 0.0; for w in 0..NW { for i in 0..3 { t += 0.5*(sc[0][k][w][i]*sc[1][j][w][i]+sc[1][k][w][i]*sc[0][j][w][i]); } } r.push(t*cw/(beta*flat)); } }
                for k in 0..NK { if k == 0 { let t = r[7]; r.push(t); continue; } let mut vv = field(l, &u, &o.m, Some(&lf), k, &z); let nn = vv.iter().map(|x| x.iter().map(|y| dot(y, y)).sum::<f64>()).sum::<f64>()/(l.v as f64); let e = 1e-2/nn.sqrt().max(1e-6); for x in vv.iter_mut() { for y in x.iter_mut() { for c in y.iter_mut() { *c *= 1.0; } } }
                    let p = obs(l, &shift(l, &u, &vv, e), th, &o.x, Some(&o.m)); let q = obs(l, &shift(l, &u, &vv, -e), th, &o.x, Some(&o.m)); let mut t = 0.0; for w in 0..NW { for i in 0..3 { t += cw*z[w][i]*(p.g[0][w][i]-q.g[0][w][i])/(2.0*e)/tree[0]; } } r.push(t); } }
            out.push(r); } (out, ac.0/ac.1.max(1.0)) }) }).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
    println!("# {} N={} beta={} kappa={} chains={} conf/chain={} therm={} sep={} seed={} acc={:.2} tree resp/flat={:.4},{:.4}", a[1], n, beta, kap, NC, nc, nt, sep, seed, chains.iter().map(|c| c.1).sum::<f64>()/NC as f64, tree[0]/flat, tree[1]/flat);
    // blocks: each chain cut in 4
    let nb = NC*4; let nr = chains[0].0[0].len(); let mut bl = vec![vec![0.0; nr]; nb]; for c in 0..NC { for (i, r) in chains[c].0.iter().enumerate() { let b = c*4+i*4/nc; for k in 0..nr { bl[b][k] += r[k]; } } } let cnt: Vec<f64> = (0..nb).map(|b| (0..nc).filter(|i| i*4/nc == b%4).count() as f64).collect();
    let mean = |skip: &dyn Fn(usize) -> bool| -> Vec<f64> { let mut m = vec![0.0; nr]; let mut t = 0.0; for b in 0..nb { if skip(b) { continue; } t += cnt[b]; for k in 0..nr { m[k] += bl[b][k]; } } m.iter().map(|x| x/t).collect() };
    let two = |m: &Vec<f64>, r: [f64; 2]| { let d = m[4]*m[6]-m[5]*m[5]; (r[0]*r[0]*m[6]-2.0*r[0]*r[1]*m[5]+r[1]*r[1]*m[4])/d };
    let out = |nm: &str, f: &dyn Fn(&Vec<f64>) -> f64| { let m = f(&mean(&|_| false)); let e = ((0..nb).map(|b| (f(&mean(&|x| x == b))-m).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64).sqrt(); println!("{:<34} {:>9.4} ({:.4})", nm, m, e); };
    out("plaquette", &|m| m[0]); out("t2E at t0", &|m| m[1]); if th != Th::U1 { out("mu(1-3) N^2", &|m| m[2]); out("mu4 N^2", &|m| m[3]); }
    out("response/tree, t0", &|m| m[7]); out("K1  best lift, tree response", &|m| 1.0/m[4]); out("Kp  best lift, plain response", &|m| m[7]*m[7]/m[4]); out("K1  two flow times", &|m| two(m, [1.0, 1.0])); out("Kp  two flow times", &|m| two(m, [m[7], m[8]]));
    out("non-Gaussian factor (cubic test)", &|m| { let (c, m2) = (ncol, ncol*m[4]); let r2 = (c+2.0)/c*m2; let (a, b, d) = (m2/c, m[9]/c, m[10]/c); (d-2.0*r2*b+r2*r2*a)/(a*d-b*b)*a });
    if th != Th::U1 { for k in 0..3 { out(&format!("K1 colour direction {}", k+1), &|m| 1.0/m[11+k]); } for k in 0..3 { out(&format!("Kp colour direction {}", k+1), &|m| m[14+k].powi(2)/m[11+k]); } for k in 0..3 { out(&format!("Kp dir {} moving basis", k+1), &|m| m[17+k].powi(2)/m[11+k]); } }
    if th == Th::Higgs { out("|mean phi in frame|", &|m| m[20]); out("link phi.Ad(U)phi", &|m| m[25]); out("K1 along phi", &|m| 1.0/m[21]); out("K1 across phi", &|m| 1.0/m[22]); out("Kp along phi", &|m| m[23]*m[23]/m[21]); out("Kp across phi", &|m| m[24]*m[24]/m[22]); out("response across/tree", &|m| m[24]); }
    if lift { let b0 = 40; for k in 0..NK { out(&format!("resp type {}", k), &|m| m[b0+25+k]); } out("K1 plain", &|m| m[b0]/m[7].powi(2)); out("K1 plain + type 1 (in sample)", &|m| best(m, b0, &[0, 1]).0); out("K1 all five (in sample)", &|m| best(m, b0, &[0, 1, 2, 3, 4]).0);
        for (nm, set) in [("K1 +1 fitted, other half", vec![0, 1]), ("K1 +1,2 fitted, other half", vec![0, 1, 2]), ("K1 all five, other half", vec![0, 1, 2, 3, 4])] { // fit on chains of one parity, evaluate on the other
            let ev = |jk: usize| -> f64 { (0..2).map(|h| { let fit = mean(&|b| b == jk || (b/4)%2 == h); let tst = mean(&|b| b == jk || (b/4)%2 != h); let c = best(&fit, b0, &set).1; cost(&tst, b0, &set, &c) }).sum::<f64>()/2.0 };
            let m = ev(nb+1); let e = ((0..nb).map(|b| (ev(b)-m).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64).sqrt(); println!("{:<34} {:>9.4} ({:.4})", nm, m, e); }
        println!("coefficients (all data, plain = 1): {:?}", { let c = best(&mean(&|_| false), b0, &[0, 1, 2, 3, 4]).1; c.iter().map(|x| (x/c[0]*1000.0).round()/1000.0).collect::<Vec<_>>() }); }
    for (nm, k) in [("plaquette", 0), ("t2E", 1), ("slow variance", 4), ("variance dir 3", 13)] { if k == 13 && th == Th::U1 { continue; } let m = chains.iter().map(|c| c.0.iter().map(|r| r[k]).sum::<f64>()).sum::<f64>()/(NC*nc) as f64; let cr = |t: usize| chains.iter().map(|c| (0..nc-t).map(|i| (c.0[i][k]-m)*(c.0[i+t][k]-m)).sum::<f64>()/(nc-t) as f64).sum::<f64>()/NC as f64; let c0 = cr(0); let mut tau = 0.5; for t in 1..nc/2 { let c = cr(t)/c0; tau += c; if t as f64 >= 5.0*tau { break; } } println!("tau_int {:<14} {:.2} measurements (independent = 0.5)", nm, tau); }
}
// Part (iii), dual bound for second-order operators: Q^c = sum_{r<=R} w_r (g_mu,cos x g_nu,sin - g_mu,sin x g_nu,cos)^c, momentum r along an axis d not in the plane (mu,nu), w_r = r^(-1/2).
// R4 = (sum of the variances each term would have with independent Gaussian waves) / Var Q. Excess cost is forced only if R4 > 1.
fn slow(l: &Lat, u: &Conf, m: &Fr, rmax: usize) -> Vec<[[[V3; 2]; D]; D]> { let mut out = vec![[[[[0.0; 3]; 2]; D]; D]; rmax+1]; let mut w = u.clone(); let mut t = 0.0;
    for r in (1..=rmax).rev() { let tr = (l.n as f64/(4*r) as f64).powi(2)/8.0; flow(l, &mut w, tr-t); t = tr; let f = force(l, &w); for s in 0..l.v { for n in 0..D { let g = [dot(&m[s][0], &f[s][n]), dot(&m[s][1], &f[s][n]), dot(&m[s][2], &f[s][n])]; for d in 0..D { if d == n { continue; } let th = PI2*(r as f64)*l.x[s][d] as f64/l.n as f64; for i in 0..3 { out[r][d][n][0][i] += th.cos()*g[i]; out[r][d][n][1][i] += th.sin()*g[i]; } } } } } out }
fn four(l: &Lat, th: Th, beta: f64, kap: f64, nc: usize, nt: usize, seed: u64, sep: usize) { let rmax = l.n/4; 
    let rec: Vec<Vec<Vec<f64>>> = thread::scope(|sc| { let hs: Vec<_> = (0..NC).map(|c| sc.spawn(move || { let mut rg = Rng(seed*1000003+c as u64*777767777+17); let mut u: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let mut ph: F = vec![[0.0, 0.0, 1.0]; l.v]; let mut ac = (0.0, 0.0); let mut out = vec![];
        let mut upd = |u: &mut Conf, ph: &mut F, rg: &mut Rng, k: usize| for _ in 0..k { sweep(l, u, ph, th, beta, kap, rg, false, &mut ac); for _ in 0..3 { sweep(l, u, ph, th, beta, kap, rg, true, &mut ac); } };
        upd(&mut u, &mut ph, &mut rg, nt); let mut x: Vec<F> = (0..6).map(|_| (0..l.v).map(|_| [rg.g(), rg.g(), rg.g()]).collect()).collect();
        for _ in 0..nc { upd(&mut u, &mut ph, &mut rg, sep); let mut w = u.clone(); flow(l, &mut w, (l.n as f64/4.0).powi(2)/8.0); sub(l, &w, &mut x); let m = frame(l, &x, None); let g = slow(l, &u, &m, rmax);
            let mut r = vec![0.0; rmax+1+rmax*rmax]; for k in 1..=rmax { for d in 0..D { for n in 0..D { for c in 0..2 { r[k] += dot(&g[k][d][n][c], &g[k][d][n][c])/72.0; } } } }
            for mu in 0..D { for nu in mu+1..D { let mut q = vec![[0.0; 3]; rmax+1]; for k in 1..=rmax { for d in 0..D { if d == mu || d == nu { continue; } let p = cross(&g[k][d][mu][0], &g[k][d][nu][1]); let s = cross(&g[k][d][mu][1], &g[k][d][nu][0]); for i in 0..3 { q[k][i] += p[i]-s[i]; } } } for k in 1..=rmax { for j in 1..=rmax { r[rmax+1+(k-1)*rmax+j-1] += dot(&q[k], &q[j])/18.0; } } } } out.push(r); } out })).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
    let nb = NC*4; let nr = rec[0][0].len(); let f = |skip: usize| -> Vec<f64> { let mut m = vec![0.0; nr]; let mut t = 0.0; for c in 0..NC { for (i, r) in rec[c].iter().enumerate() { if c*4+i*4/nc == skip { continue; } t += 1.0; for k in 0..nr { m[k] += r[k]; } } } for x in m.iter_mut() { *x /= t; }
        (1..=rmax).map(|b| { let (mut di, mut va) = (0.0, 0.0); for k in 1..=b { di += 8.0/k as f64; for j in 1..=b { va += m[rmax+1+(k-1)*rmax+j-1]/(m[k]*m[j])/((k*j) as f64).sqrt(); } } di/va }).collect() }; // free: Var q_k = 2 dirs * 2 terms * 2 colour orders * v^2
    let m = f(nb+1); println!("# four N={} beta={} kappa={} {} conf={}", l.n, beta, kap, if th == Th::Higgs { "higgs" } else { "su2" }, NC*nc); for b in 0..rmax { let e = ((0..nb).map(|s| (f(s)[b]-m[b]).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64).sqrt(); println!("R4 shells 1..{}  {:.4} ({:.4})", b+1, m[b], e); } }
// K1 only (variances, no responses): Laplacian frames at flow times 0, t0/4, t0 (all colours; along and across phi), and the unflowed operator with local frames a = vec U_01, b = vec U_23, a x b.
fn five(l: &Lat, th: Th, beta: f64, kap: f64, nc: usize, nt: usize, seed: u64, sep: usize) { let p2 = 4.0*(PI2/2.0/l.n as f64).sin().powi(2); let flat = p2*l.v as f64/2.0; let t0 = (l.n as f64/4.0).powi(2)/8.0; let ts = [0.0, t0/4.0, t0];
    let id: Fr = vec![[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]; l.v]; let u1: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let mut z = [[0.0; 3]; NW]; z[0][2] = 1.0; let us = shift(l, &u1, &field(l, &u1, &id, None, 0, &z), 1e-4); let tree: Vec<f64> = ts.iter().map(|&t| { let mut w = us.clone(); if t > 0.0 { flow(l, &mut w, t); } proj(l, &id, &force(l, &w))[0][2]/1e-4 }).collect(); let tree = &tree;
    let rec: Vec<Vec<Vec<f64>>> = thread::scope(|sc| { let hs: Vec<_> = (0..NC).map(|c| sc.spawn(move || { let mut rg = Rng(seed*1000003+c as u64*777767777+17); let mut u: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let mut ph: F = vec![[0.0, 0.0, 1.0]; l.v]; let mut ac = (0.0, 0.0); let mut out = vec![];
        let mut upd = |u: &mut Conf, ph: &mut F, rg: &mut Rng, k: usize| for _ in 0..k { sweep(l, u, ph, th, beta, kap, rg, false, &mut ac); for _ in 0..3 { sweep(l, u, ph, th, beta, kap, rg, true, &mut ac); } };
        upd(&mut u, &mut ph, &mut rg, nt); let mut x: Vec<F> = (0..6).map(|_| (0..l.v).map(|_| [rg.g(), rg.g(), rg.g()]).collect()).collect();
        for _ in 0..nc { upd(&mut u, &mut ph, &mut rg, sep); let mut w = u.clone(); let mut fs = vec![force(l, &u)]; for k in 1..3 { flow(l, &mut w, ts[k]-ts[k-1]); fs.push(force(l, &w)); } sub(l, &w, &mut x); let m = frame(l, &x, None); let n0 = higgsdir(l, &m, &ph).0;
            let mut r = vec![0.0; 15]; for k in 0..3 { let g = proj(l, &m, &fs[k]); let nv = beta*flat/(tree[k]*tree[k])/NW as f64; for w in 0..NW { let q = dot(&g[w], &g[w]); let a = dot(&g[w], &n0).powi(2); r[k] += nv*q/3.0; r[3+k] += nv*a; r[6+k] += nv*(q-a)/2.0; } }
            let lf: Fr = (0..l.v).map(|s| { let h = |m: usize, k: usize| { let p = mul(&mul(&u[s][m], &u[l.up[s][m] as usize][k]), &dag(&mul(&u[s][k], &u[l.up[s][k] as usize][m]))); [p[1], p[2], p[3]] }; let (a, b) = (h(0, 1), h(2, 3)); [a, b, cross(&a, &b)] }).collect();
            let g = proj(l, &lf, &fs[0]); for i in 0..3 { r[12+i] = lf.iter().map(|v| dot(&v[i], &v[i])).sum::<f64>()/l.v as f64; for w in 0..NW { r[9+i] += g[w][i]*g[w][i]*beta/flat/NW as f64; } } out.push(r); } out })).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
    let nb = NC*4; let nr = 15; let f = |skip: usize| -> Vec<f64> { let mut m = vec![0.0; nr]; let mut t = 0.0; for c in 0..NC { for (i, r) in rec[c].iter().enumerate() { if c*4+i*4/nc == skip { continue; } t += 1.0; for k in 0..nr { m[k] += r[k]; } } } for x in m.iter_mut() { *x /= t; } (0..12).map(|k| if k < 9 { 1.0/m[k] } else { m[k+3]*m[k+3]/m[k] }).collect() }; // local frames: response flat * <|a|^2>, divided by <|a|^2> flat cost: K1 = <|a|^2>^2/(Var) , flat cost with |a|^2 below
    let m = f(nb+1); println!("# five N={} beta={} kappa={} {} conf={}", l.n, beta, kap, if th == Th::Higgs { "higgs" } else { "su2" }, NC*nc); let e: Vec<f64> = (0..12).map(|k| ((0..nb).map(|s| (f(s)[k]-m[k]).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64).sqrt()).collect();
    let ms: Vec<f64> = (0..3).map(|i| rec.iter().map(|c| c.iter().map(|r| r[12+i]).sum::<f64>()).sum::<f64>()/(NC*nc) as f64).collect();
    for (k, nm) in ["all colours, t=0", "all colours, t0/4", "all colours, t0", "along phi, t=0", "along phi, t0/4", "along phi, t0", "across phi, t=0", "across phi, t0/4", "across phi, t0", "local frame a", "local frame b", "local frame a x b"].iter().enumerate() { if th != Th::Higgs && (3..9).contains(&k) { continue; } let q = if k > 8 { 1.0/ms[k-9] } else { 1.0 }; println!("K1 {:<20} {:.4} ({:.4})", nm, m[k]*q, e[k]*q); } }
fn cost(m: &Vec<f64>, b0: usize, set: &[usize], c: &Vec<f64>) -> f64 { let mut q = 0.0; let mut r = 0.0; for (i, &a) in set.iter().enumerate() { r += c[i]*m[b0+25+a]; for (j, &b) in set.iter().enumerate() { q += c[i]*c[j]*m[b0+5*a+b]; } } q/(r*r) }
fn best(m: &Vec<f64>, b0: usize, set: &[usize]) -> (f64, Vec<f64>) { let n = set.len(); let mut a: Vec<Vec<f64>> = (0..n).map(|i| { let mut r: Vec<f64> = (0..n).map(|j| m[b0+5*set[i]+set[j]]).collect(); r.push(m[b0+25+set[i]]); r }).collect();
    for p in 0..n { let q = (p..n).max_by(|&x, &y| a[x][p].abs().partial_cmp(&a[y][p].abs()).unwrap()).unwrap(); a.swap(p, q); for i in 0..n { if i != p { let f = a[i][p]/a[p][p]; for j in p..=n { let t = a[p][j]; a[i][j] -= f*t; } } } }
    let c: Vec<f64> = (0..n).map(|i| a[i][n]/a[i][i]).collect(); (cost(m, b0, set, &c), c) }
