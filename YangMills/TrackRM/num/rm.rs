// Track RM numerics. rustc -O -C target-cpu=native rm.rs ; ./rm su2|u1|ident N beta nconf ntherm seed
// Quaternion links, any dimension D (const). At most 4 threads.
use std::thread;
const D: usize = 4;
const TH: usize = 4;
type Q = [f64; 4];
type V3 = [f64; 3];
fn mul(a: &Q, b: &Q) -> Q {
    [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
     a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
     a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
     a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]]
}
fn dag(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
fn norm(a: &mut Q) { let n = (a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]).sqrt(); for x in a.iter_mut() { *x /= n; } }
fn cross(a: &V3, b: &V3) -> V3 { [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]] }
fn dot(a: &V3, b: &V3) -> f64 { a[0]*b[0]+a[1]*b[1]+a[2]*b[2] }
fn ad(u: &Q, v: &V3) -> V3 { // u v u^dag
    let w = [u[1], u[2], u[3]]; let t = cross(&w, v); let s = cross(&w, &t);
    [v[0]+2.0*(u[0]*t[0]+s[0]), v[1]+2.0*(u[0]*t[1]+s[1]), v[2]+2.0*(u[0]*t[2]+s[2])]
}
fn qexp(v: &V3) -> Q { let t = dot(v, v).sqrt(); let s = if t < 1e-12 { 1.0 } else { t.sin()/t }; [t.cos(), s*v[0], s*v[1], s*v[2]] }
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn u(&mut self) -> f64 { ((self.n() >> 11) as f64 + 0.5) / 9007199254740992.0 }
    fn g(&mut self) -> f64 { (-2.0*self.u().ln()).sqrt()*(6.283185307179586*self.u()).cos() }
}
struct Lat { n: usize, v: usize, up: Vec<[u32; D]>, dn: Vec<[u32; D]>, x: Vec<[u16; D]> }
fn lat(n: usize) -> Lat {
    let v = n.pow(D as u32); let mut up = vec![[0; D]; v]; let mut dn = vec![[0; D]; v]; let mut xs = vec![[0u16; D]; v];
    for s in 0..v { let mut t = s; for m in 0..D { xs[s][m] = (t % n) as u16; t /= n; }
        let mut st = 1; for m in 0..D { let c = xs[s][m] as usize;
            up[s][m] = (s - c*st + ((c+1)%n)*st) as u32; dn[s][m] = (s - c*st + ((c+n-1)%n)*st) as u32; st *= n; } }
    Lat { n, v, up, dn, x: xs }
}
#[derive(Clone, Copy)] struct P<T>(*mut T);
unsafe impl<T> Send for P<T> {} unsafe impl<T> Sync for P<T> {}
impl<T> P<T> { fn get(&self) -> *mut T { self.0 } }
fn par<F: Fn(usize, usize, usize) + Sync>(v: usize, f: F) { // f(thread, lo, hi)
    thread::scope(|s| { for t in 0..TH { let f = &f; s.spawn(move || f(t, v*t/TH, v*(t+1)/TH)); } });
}
type Conf = Vec<[Q; D]>;
fn staple(l: &Lat, u: *const [Q; D], s: usize, m: usize) -> Q { // sum of staples A with action -(beta/2) tr(U A)
    let mut a = [0.0; 4];
    unsafe { for k in 0..D { if k == m { continue; }
        let sm = l.up[s][m] as usize; let sk = l.up[s][k] as usize; let dk = l.dn[s][k] as usize; let dkm = l.up[dk][m] as usize;
        let p = mul(&mul(&(*u.add(sm))[k], &dag(&(*u.add(sk))[m])), &dag(&(*u.add(s))[k]));
        let q = mul(&mul(&dag(&(*u.add(dkm))[k]), &dag(&(*u.add(dk))[m])), &(*u.add(dk))[k]);
        for i in 0..4 { a[i] += p[i] + q[i]; } } }
    a
}
fn sweep(l: &Lat, u: &mut Conf, beta: f64, rng: &mut Vec<Rng>, over: bool, u1: bool) {
    let p = P(u.as_mut_ptr()); let r = P(rng.as_mut_ptr());
    for m in 0..D { for par_ in 0..2usize { par(l.v, |t, lo, hi| unsafe {
        let rg = &mut *r.get().add(t); let up = p.get();
        for s in lo..hi { if l.x[s].iter().map(|&c| c as usize).sum::<usize>() % 2 != par_ { continue; }
            let a = staple(l, up, s, m);
            if u1 { // links cos + k sin; metropolis on angle, 4 hits
                let old = (*up.add(s))[m]; let mut th = old[3].atan2(old[0]);
                let e = |t: f64| beta*(t.cos()*a[0] - t.sin()*a[3]);
                if over { let ph = (-a[3]).atan2(a[0]); th = 2.0*ph - th; }
                else { for _ in 0..4 { let c = th + 1.4*(2.0*rg.u()-1.0); if rg.u().ln() < e(c)-e(th) { th = c; } } }
                (*up.add(s))[m] = [th.cos(), 0.0, 0.0, th.sin()]; continue; }
            let k = (a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]).sqrt(); if k < 1e-12 { continue; }
            let w = [a[0]/k, a[1]/k, a[2]/k, a[3]/k];
            if over { let old = (*up.add(s))[m]; let mut g = mul(&mul(&dag(&w), &dag(&old)), &dag(&w)); norm(&mut g); (*up.add(s))[m] = g; continue; }
            let bk = beta*k; let mut x0; // Kennedy-Pendleton
            loop { let (r1, r2, r3) = (rg.u(), rg.u(), rg.u()); let c = (6.283185307179586*r2).cos();
                let lam = -(r1.ln() + c*c*r3.ln())/(2.0*bk); let r4 = rg.u(); x0 = 1.0 - 2.0*lam; if r4*r4 <= 1.0 - lam { break; } }
            let z = 2.0*rg.u()-1.0; let ph = 6.283185307179586*rg.u(); let rr = (1.0-x0*x0).max(0.0).sqrt(); let st = (1.0-z*z).sqrt();
            let mut g = mul(&[x0, rr*st*ph.cos(), rr*st*ph.sin(), rr*z], &dag(&w)); norm(&mut g); (*up.add(s))[m] = g; } }); } }
}
fn plaq(l: &Lat, u: &Conf) -> f64 { let mut t = 0.0; for s in 0..l.v { for m in 0..D { for k in m+1..D { t += hol(l, u, s, m, k)[0]; } } } t/(l.v*D*(D-1)/2) as f64 }
fn hol(l: &Lat, u: &Conf, s: usize, m: usize, k: usize) -> Q {
    mul(&mul(&u[s][m], &u[l.up[s][m] as usize][k]), &dag(&mul(&u[s][k], &u[l.up[s][k] as usize][m]))) }
fn flow(l: &Lat, u: &mut Conf, t: f64) { // Luescher RK3, action sum (1 - 1/2 tr): dV/dt = -(grad S) V, normal. so that free modes decay exp(-p^2 t)
    let ns = (t/0.05).ceil().max(1.0) as usize; let e = t/ns as f64;
    let mut z = vec![[[0.0f64; 3]; D]; l.v];
    for _ in 0..ns { for (cz, cf) in [(0.0, 0.25), (-17.0/9.0, 8.0/9.0), (-1.0, 0.75)] {
        // z <- cf*Z(u) + cz*z in Luescher's scheme: X0=1/4 Z0; X1=8/9 Z1-17/36 Z0; X2=3/4 Z2 - X1
        let pz = P(z.as_mut_ptr()); let pu = P(u.as_mut_ptr());
        par(l.v, |_, lo, hi| unsafe { for s in lo..hi { for m in 0..D { let a = staple(l, pu.get(), s, m); let w = mul(&(*pu.get().add(s))[m], &a);
            let zz = &mut (*pz.get().add(s))[m]; for i in 0..3 { zz[i] = -cf*w[i+1]*e + cz*zz[i]; } } } });
        par(l.v, |_, lo, hi| unsafe { for s in lo..hi { for m in 0..D { let x = (*pz.get().add(s))[m]; let mut g = mul(&qexp(&x), &(*pu.get().add(s))[m]); norm(&mut g); (*pu.get().add(s))[m] = g; } } });
    } }
}
type F = Vec<V3>;
fn lap(l: &Lat, u: &Conf, f: &F, o: &mut F) { let p = P(o.as_mut_ptr());
    par(l.v, |_, lo, hi| unsafe { for s in lo..hi { let mut r = [2.0*D as f64*f[s][0], 2.0*D as f64*f[s][1], 2.0*D as f64*f[s][2]];
        for m in 0..D { let y = l.up[s][m] as usize; let z = l.dn[s][m] as usize; let a = ad(&u[s][m], &f[y]); let b = ad(&dag(&u[z][m]), &f[z]);
            for i in 0..3 { r[i] -= a[i] + b[i]; } } *p.get().add(s) = r; } }) }
fn ip(a: &F, b: &F) -> f64 { a.iter().zip(b).map(|(x, y)| dot(x, y)).sum() }
fn jac(a: &mut Vec<Vec<f64>>) -> (Vec<f64>, Vec<Vec<f64>>) { let n = a.len(); let mut v = vec![vec![0.0; n]; n]; for i in 0..n { v[i][i] = 1.0; }
    for _ in 0..60 { for p in 0..n { for q in p+1..n { if a[p][q].abs() < 1e-300 { continue; } let th = (a[q][q]-a[p][p])/(2.0*a[p][q]); let t = th.signum()/(th.abs()+(th*th+1.0).sqrt()); let c = 1.0/(t*t+1.0).sqrt(); let s = t*c;
        for k in 0..n { let (x, y) = (a[k][p], a[k][q]); a[k][p] = c*x-s*y; a[k][q] = s*x+c*y; } for k in 0..n { let (x, y) = (a[p][k], a[q][k]); a[p][k] = c*x-s*y; a[q][k] = s*x+c*y; }
        for k in 0..n { let (x, y) = (v[k][p], v[k][q]); v[k][p] = c*x-s*y; v[k][q] = s*x+c*y; } } } } ((0..n).map(|i| a[i][i]).collect(), v) }
fn low(l: &Lat, u: &Conf, rg: &mut Rng) -> (Vec<f64>, Vec<F>) { // Chebyshev-filtered subspace, block 8, returns 3 lowest
    let nb = 8; let top = 4.0*D as f64; let mut x: Vec<F> = (0..nb).map(|_| (0..l.v).map(|_| [rg.g(), rg.g(), rg.g()]).collect()).collect(); let mut cut = 1.5; let mut last = 1e9; let mut ev = vec![];
    for it in 0..40 { let deg = 30; let (c, h) = ((top+cut)/2.0, (top-cut)/2.0);
        for f in x.iter_mut() { let mut p0 = f.clone(); let mut p1 = vec![[0.0; 3]; l.v]; lap(l, u, &p0, &mut p1); for s in 0..l.v { for i in 0..3 { p1[s][i] = (p1[s][i]-c*p0[s][i])/h; } } let mut t = vec![[0.0; 3]; l.v];
            for _ in 1..deg { lap(l, u, &p1, &mut t); for s in 0..l.v { for i in 0..3 { let y = 2.0*(t[s][i]-c*p1[s][i])/h - p0[s][i]; p0[s][i] = p1[s][i]; p1[s][i] = y; } } let n = ip(&p1, &p1).sqrt(); if n > 1e100 { for s in 0..l.v { for i in 0..3 { p1[s][i] /= n; p0[s][i] /= n; } } } } *f = p1; }
        for i in 0..nb { for _ in 0..2 { for j in 0..i { let (a, b) = x.split_at_mut(i); let c = ip(&a[j], &b[0]); for s in 0..l.v { for k in 0..3 { b[0][s][k] -= c*a[j][s][k]; } } } } let n = ip(&x[i], &x[i]).sqrt(); for s in 0..l.v { for k in 0..3 { x[i][s][k] /= n; } } }
        let mut ax: Vec<F> = vec![]; for i in 0..nb { let mut o = vec![[0.0; 3]; l.v]; lap(l, u, &x[i], &mut o); ax.push(o); }
        let mut h: Vec<Vec<f64>> = (0..nb).map(|i| (0..nb).map(|j| ip(&x[i], &ax[j])).collect()).collect(); let (e, w) = jac(&mut h); let mut o: Vec<usize> = (0..nb).collect(); o.sort_by(|&a, &b| e[a].partial_cmp(&e[b]).unwrap());
        x = o.iter().map(|&c| { let mut f = vec![[0.0; 3]; l.v]; for j in 0..nb { for s in 0..l.v { for k in 0..3 { f[s][k] += w[j][c]*x[j][s][k]; } } } f }).collect(); ev = o.iter().map(|&c| e[c]).collect::<Vec<_>>();
        cut = (ev[nb-1]*1.1+1e-3).min(3.0); let s3 = ev[0]+ev[1]+ev[2]; if it > 2 && (s3-last).abs() < 1e-3*s3.abs()+1e-9 { break; } last = s3; }
    ev.truncate(3); x.truncate(3); let q = (l.v as f64).sqrt(); for f in x.iter_mut() { for s in 0..l.v { for k in 0..3 { f[s][k] *= q; } } } (ev, x)
}
fn ray(l: &Lat, u: &Conf, f: &F) -> f64 { let mut o = vec![[0.0; 3]; l.v]; lap(l, u, f, &mut o); ip(f, &o)/ip(f, f) }
type C3 = [V3; 2]; // real, imaginary
// link field value of wave e^{ipx} eps_mu a on the four links of plaquette (s,m,k), transported to s, with sign
fn four(l: &Lat, u: &Conf, a: &F, p: &[i32; D], s: usize, m: usize, k: usize) -> [C3; 4] {
    let sm = l.up[s][m] as usize; let sk = l.up[s][k] as usize; let w = 6.283185307179586/l.n as f64; let h = 0.5f64.sqrt();
    let ph = |x: usize, mu: usize| -> (f64, f64) { if mu > 1 { return (0.0, 0.0); } let mut t = 0.0; for i in 0..D { t += p[i] as f64*l.x[x][i] as f64; } let t = t*w; if mu == 0 { (h*t.cos(), h*t.sin()) } else { (-h*t.sin(), h*t.cos()) } };
    let u12 = mul(&u[s][m], &u[sm][k]); let u123 = mul(&u12, &dag(&u[sk][m])); let u1234 = mul(&u123, &dag(&u[s][k]));
    let g = |(c, d): (f64, f64), v: V3, sg: f64| -> C3 { [[sg*c*v[0], sg*c*v[1], sg*c*v[2]], [sg*d*v[0], sg*d*v[1], sg*d*v[2]]] };
    [g(ph(s, m), a[s], 1.0), g(ph(sm, k), ad(&u[s][m], &a[sm]), 1.0), g(ph(sk, m), ad(&u123, &a[sk]), -1.0), g(ph(s, k), ad(&u1234, &a[s]), -1.0)]
}
fn curl(l: &Lat, u: &Conf, a: &F, p: &[i32; D]) -> (f64, f64) { // (|curl|^2, exact second variation of sum(1-1/2 tr U_p))
    let mut out = vec![(0.0, 0.0); TH]; let o = P(out.as_mut_ptr());
    par(l.v, |t, lo, hi| unsafe { let (mut e, mut h) = (0.0, 0.0); for s in lo..hi { for m in 0..D { for k in m+1..D { let f = four(l, u, a, p, s, m, k); let w = hol(l, u, s, m, k); let uv = [w[1], w[2], w[3]];
        for c in 0..2 { let mut t = [0.0; 3]; let mut x = 0.0; for i in 0..4 { for j in i+1..4 { x += dot(&cross(&f[i][c], &f[j][c]), &uv); } for z in 0..3 { t[z] += f[i][c][z]; } } let n = dot(&t, &t); e += n; h += n*w[0] + 2.0*x; } } } } *o.get().add(t) = (e, h); });
    out.iter().fold((0.0, 0.0), |a, b| (a.0+b.0, a.1+b.1))
}
fn sform(l: &Lat, u: &Conf, a: &F, b: &F, p: &[i32; D], q: &[i32; D], conj: bool) -> (f64, f64) { // sum |S(e^{ipx} eps a, e^{iqx} eps b)|^2 and |projection of S on c=[a,b] in plane 01, imaginary part|
    let mut out = vec![(0.0, 0.0); TH]; let o = P(out.as_mut_ptr());
    par(l.v, |t, lo, hi| unsafe { let (mut e, mut g) = (0.0, 0.0); for s in lo..hi { for m in 0..D { for k in m+1..D { let x = four(l, u, a, p, s, m, k); let mut y = four(l, u, b, q, s, m, k); if conj { for i in 0..4 { for z in 0..3 { y[i][1][z] = -y[i][1][z]; } } }
        let (mut re, mut im) = ([0.0; 3], [0.0; 3]); for i in 0..4 { for j in i+1..4 { for (c, d, sg, r) in [(0, 0, 1.0, true), (1, 1, -1.0, true), (0, 1, 1.0, false), (1, 0, 1.0, false)] { let v = cross(&x[i][c], &y[j][d]); let w = cross(&y[i][d], &x[j][c]); let tg = if r { &mut re } else { &mut im }; for z in 0..3 { tg[z] += 0.5*sg*(v[z]+w[z]); } } } }
        e += dot(&re, &re)+dot(&im, &im); if m == 0 && k == 1 { g += dot(&im, &cross(&a[s], &b[s])); } } } } *o.get().add(t) = (e, g); });
    out.iter().fold((0.0, 0.0), |a, b| (a.0+b.0, a.1+b.1))
}
fn shell(r: i32, rg: &mut Rng) -> [i32; D] { loop { let mut p = [0; D]; for i in 0..D { p[i] = (rg.u()*(2*r+1) as f64) as i32 - r; } if p.iter().map(|x| x.abs()).max().unwrap() == r { return p; } } }
fn mean(v: &[f64]) -> (f64, f64) { let n = v.len() as f64; let m = v.iter().sum::<f64>()/n; let s = v.iter().map(|x| (x-m)*(x-m)).sum::<f64>()/(n*(n-1.0).max(1.0)); (m, s.sqrt()) }
// ---- full score of a covariant shift, with Jacobian ----
fn cg(l: &Lat, u: &Conf, b: &F) -> F { let mut x = vec![[0.0; 3]; l.v]; let mut r = b.clone(); let mut p = r.clone(); let mut q = r.clone(); let mut rr = ip(&r, &r); let r0 = rr;
    for _ in 0..2000 { if rr <= 1e-22*r0 { break; } lap(l, u, &p, &mut q); let al = rr/ip(&p, &q); for s in 0..l.v { for i in 0..3 { x[s][i] += al*p[s][i]; r[s][i] -= al*q[s][i]; } } let n = ip(&r, &r); let be = n/rr; rr = n; for s in 0..l.v { for i in 0..3 { p[s][i] = r[s][i]+be*p[s][i]; } } } x }
fn frame(l: &Lat, u: &Conf, ell: f64, x: &mut Vec<F>, first: bool) -> F { // tightly converged lowest mode of flowed links, sign fixed by the old x[0]
    let mut w = u.clone(); if ell > 0.0 { flow(l, &mut w, ell*ell/8.0); } let old = x[0].clone(); let nb = x.len(); let top = 4.0*D as f64; let mut cut = 1.0;
    for it in 0..200 { let deg = 30; let (c, h) = ((top+cut)/2.0, (top-cut)/2.0);
        for f in x.iter_mut() { let mut p0 = f.clone(); let mut p1 = vec![[0.0; 3]; l.v]; lap(l, &w, &p0, &mut p1); for s in 0..l.v { for i in 0..3 { p1[s][i] = (p1[s][i]-c*p0[s][i])/h; } } let mut t = p1.clone();
            for _ in 1..deg { lap(l, &w, &p1, &mut t); for s in 0..l.v { for i in 0..3 { let y = 2.0*(t[s][i]-c*p1[s][i])/h-p0[s][i]; p0[s][i] = p1[s][i]; p1[s][i] = y; } } } *f = p1; }
        for i in 0..nb { for _ in 0..2 { for j in 0..i { let (a, b) = x.split_at_mut(i); let c = ip(&a[j], &b[0]); for s in 0..l.v { for k in 0..3 { b[0][s][k] -= c*a[j][s][k]; } } } } let n = ip(&x[i], &x[i]).sqrt(); for s in 0..l.v { for k in 0..3 { x[i][s][k] /= n; } } }
        let mut ax: Vec<F> = vec![]; for i in 0..nb { let mut o = vec![[0.0; 3]; l.v]; lap(l, &w, &x[i], &mut o); ax.push(o); }
        let mut h: Vec<Vec<f64>> = (0..nb).map(|i| (0..nb).map(|j| ip(&x[i], &ax[j])).collect()).collect(); let (e, v) = jac(&mut h); let mut o: Vec<usize> = (0..nb).collect(); o.sort_by(|&a, &b| e[a].partial_cmp(&e[b]).unwrap());
        let rot = |z: &Vec<F>| -> Vec<F> { o.iter().map(|&c| { let mut f = vec![[0.0; 3]; l.v]; for j in 0..nb { for s in 0..l.v { for k in 0..3 { f[s][k] += v[j][c]*z[j][s][k]; } } } f }).collect() };
        let nx = rot(x); let na = rot(&ax); *x = nx; let m = e[o[0]]; let res = (0..l.v).map(|s| (0..3).map(|k| (na[0][s][k]-m*x[0][s][k]).powi(2)).sum::<f64>()).sum::<f64>().sqrt(); cut = (e[o[nb-1]]*1.05+1e-3).min(3.0); if res < 1e-9 && it > 1 { break; } }
    let sg = if first || ip(&old, &x[0]) > 0.0 { 1.0 } else { -1.0 }; let q = sg*(l.v as f64).sqrt(); x[0].iter().map(|v| [q*v[0], q*v[1], q*v[2]]).collect()
}
fn force(l: &Lat, u: &Conf) -> Vec<[V3; D]> { (0..l.v).map(|s| { let mut o = [[0.0; 3]; D]; for m in 0..D { let w = mul(&u[s][m], &staple(l, u.as_ptr(), s, m)); o[m] = [w[1], w[2], w[3]]; } o }).collect() }
type LF = Vec<[V3; D]>;
fn build(l: &Lat, u: &Conf, a: &F, waves: &Vec<Vec<[f64; D]>>, lift: bool) -> Vec<LF> { // plain fields, then lifted additions
    let mut out: Vec<LF> = waves.iter().map(|f| (0..l.v).map(|s| { let mut o = [[0.0; 3]; D]; for m in 0..D { for k in 0..3 { o[m][k] = f[s][m]*a[s][k]; } } o }).collect()).collect();
    if lift { let fo = force(l, u); let g: Vec<F> = (0..D).map(|m| { let b: F = (0..l.v).map(|s| fo[s][m]).collect(); let y = cg(l, u, &b); cg(l, u, &y) }).collect();
        for i in 0..waves.len() { let v = &out[i]; let mut o: LF = vec![[[0.0; 3]; D]; l.v]; for s in 0..l.v { for m in 0..D { for n in 0..D { if waves[i][s][n] == 0.0 { continue; } let y = l.up[s][n] as usize; let z = l.dn[s][n] as usize; let p = ad(&u[s][n], &g[m][y]); let q = ad(&dag(&u[z][n]), &g[m][z]); let d = [0.5*(p[0]-q[0]), 0.5*(p[1]-q[1]), 0.5*(p[2]-q[2])]; let c = cross(&v[s][n], &d); for k in 0..3 { o[s][m][k] += c[k]; } } } } out.push(o); } }
    out }
fn lip(a: &LF, b: &LF) -> f64 { let mut t = 0.0; for s in 0..a.len() { for m in 0..D { t += dot(&a[s][m], &b[s][m]); } } t }
fn score(l: &Lat, u0: &mut Conf, rng: &mut Vec<Rng>, rg: &mut Rng, beta: f64, nc: usize, r: i32, ell: f64, upd: &dyn Fn(&mut Conf, &mut Vec<Rng>, usize)) {
    let w = 6.283185307179586/l.n as f64; let h = 0.5f64.sqrt(); let mut waves = vec![]; // p along direction 2 or 3, real and imaginary part
    for dir in 2..4 { for im in 0..2 { waves.push((0..l.v).map(|s| { let t = w*r as f64*l.x[s][dir] as f64; let mut o = [0.0; D]; if im == 0 { o[0] = h*t.cos(); o[1] = -h*t.sin(); } else { o[0] = h*t.sin(); o[1] = h*t.cos(); } o }).collect::<Vec<[f64; D]>>()); } }
    let nw = waves.len(); let triv: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let ez: F = vec![[0.0, 0.0, 1.0]; l.v]; let mut p = [0; D]; p[2] = r; let flat = curl(l, &triv, &ez, &p).0*2.0; // both directions, re+im
    let mut acc: Vec<[f64; 8]> = vec![]; // per conf: s0s0, s0s1, s1s1, s0g, s1g, gg, h2, single-noise s0^2
    for _ in 0..nc { upd(u0, rng, 5); let mut x: Vec<F> = (0..8).map(|_| (0..l.v).map(|_| [rg.g(), rg.g(), rg.g()]).collect()).collect(); let a = frame(l, u0, ell, &mut x, true);
        let v = build(l, u0, &a, &waves, true); let fo = force(l, u0); let mut us = u0.clone(); flow(l, &mut us, (l.n as f64/4.0).powi(2)/8.0); let fs = force(l, &us);
        let vs: Vec<f64> = v.iter().map(|y| beta*lip(y, &fo)).collect(); let gs: Vec<f64> = (0..nw).map(|i| beta*lip(&v[i], &fs)).collect();
        let mut dv = vec![vec![0.0; 2*nw]; 2]; let eps = 3e-3; for t in 0..2 { let xi: LF = (0..l.v).map(|_| { let mut o = [[0.0; 3]; D]; for m in 0..D { for k in 0..3 { o[m][k] = if rg.u() < 0.5 { 1.0 } else { -1.0 }; } } o }).collect();
            for sg in [1.0, -1.0] { let up: Conf = (0..l.v).map(|s| { let mut o = u0[s]; for m in 0..D { let y = xi[s][m]; o[m] = mul(&qexp(&[sg*eps*y[0], sg*eps*y[1], sg*eps*y[2]]), &u0[s][m]); } o }).collect(); let mut x2 = x.clone(); let q = (l.v as f64).sqrt(); x2[0] = a.iter().map(|z| [z[0]/q, z[1]/q, z[2]/q]).collect(); let a2 = frame(l, &up, ell, &mut x2, false); let v2 = build(l, &up, &a2, &waves, true); for i in 0..2*nw { dv[t][i] += sg*lip(&xi, &v2[i])/(2.0*eps); } } }
        let mut o = [0.0; 8]; for i in 0..nw { let (a0, a1, b0, b1) = (vs[i]-dv[0][i], vs[i]-dv[1][i], vs[i+nw]-dv[0][i+nw], vs[i+nw]-dv[1][i+nw]); o[0] += a0*a1; o[1] += 0.5*(a0*b1+a1*b0); o[2] += b0*b1; o[3] += 0.5*(a0+a1)*gs[i]; o[4] += 0.5*(b0+b1)*gs[i]; o[5] += gs[i]*gs[i]; o[7] += vs[i]*vs[i]; }
        for dd in 2..4 { let mut p = [0; D]; p[dd] = r; o[6] += beta*curl(l, u0, &a, &p).1; } for z in o.iter_mut() { *z /= beta*flat; } acc.push(o); }
    let f = |ix: &Vec<usize>| -> Vec<f64> { let mut m = [0.0; 8]; for &i in ix { for k in 0..8 { m[k] += acc[i][k]/ix.len() as f64; } } let rc = m[4]/m[3]; // minimise (m0+2c m1+c^2 m2)/(1+c rc)^2
        let c = (m[0]*rc-m[1])/(m[2]-m[1]*rc); vec![m[0], m[6], m[7], m[3]*m[3]/m[5], m[3], c, (m[0]+2.0*c*m[1]+c*c*m[2])/(1.0+c*rc).powi(2), rc*c, m[1], m[2]] };
    let all: Vec<usize> = (0..nc).collect(); let m = f(&all); let nb = 20; let js: Vec<Vec<f64>> = (0..nb).map(|b| f(&all.iter().cloned().filter(|i| i%nb != b).collect())).collect();
    println!("# score N={} beta={} r={} frame l={} conf={}", l.n, beta, r, ell, nc); for (k, nm) in ["K plain", "H2/flat", "VS^2 only, no Jacobian", "K lower bound C9", "response <sg>", "c", "K lifted", "response change", "s0s1", "s1s1"].iter().enumerate() { let e = (js.iter().map(|j| (j[k]-m[k]).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64).sqrt(); println!("{:<24} {:>11.4} ({:.4})", nm, m[k], e); }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let mode = a[1].as_str(); let n: usize = a[2].parse().unwrap(); let beta: f64 = a[3].parse().unwrap(); let nc: usize = a[4].parse().unwrap(); let nt: usize = a[5].parse().unwrap(); let seed: u64 = a[6].parse().unwrap();
    let u1 = mode == "u1"; let l = lat(n); let mut u: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let mut rng: Vec<Rng> = (0..TH as u64).map(|t| Rng(seed*1000003+t*777767777)).collect(); let mut rg = Rng(seed+99);
    let upd = |u: &mut Conf, rng: &mut Vec<Rng>, k: usize| for _ in 0..k { sweep(&l, u, beta, rng, false, u1); for _ in 0..3 { sweep(&l, u, beta, rng, true, u1); } };
    upd(&mut u, &mut rng, nt);
    if mode == "score" { let r: i32 = a[7].parse().unwrap(); let ell: f64 = a[8].parse().unwrap(); score(&l, &mut u, &mut rng, &mut rg, beta, nc, r, ell, &upd); return; }
    if mode == "ident" { // C6: <X(F)^2> against beta <1/2 tr U_p> sum_p(|F1-F4|^2+|F2|^2+|F3|^2), F = cos(px) on links of direction 0 and 1, colour k
        let mut fl = vec![[0.0f64; D]; l.v]; for s in 0..l.v { for m in 0..2 { fl[s][m] = (6.283185307179586*(l.x[s][2] as f64+0.5*m as f64)/n as f64).cos(); } }
        let (mut q, mut dq) = (0.0, 0.0); for s in 0..l.v { for m in 0..D { for k in m+1..D { let (f1, f2, f3, f4) = (fl[s][m], fl[l.up[s][m] as usize][k], fl[l.up[s][k] as usize][m], fl[s][k]); q += (f1-f4)*(f1-f4)+f2*f2+f3*f3; dq += (f1+f2-f3-f4)*(f1+f2-f3-f4); } } }
        let (mut xs, mut ps) = (vec![], vec![]); for _ in 0..nc { upd(&mut u, &mut rng, 2); let mut x = 0.0; for s in 0..l.v { for m in 0..2 { let w = mul(&u[s][m], &staple(&l, u.as_ptr(), s, m)); x += -beta*fl[s][m]*w[3]; } } xs.push(x*x); ps.push(plaq(&l, &u)); }
        let (m, e) = mean(&xs); let (p, _) = mean(&ps); println!("ident N={} b={} <X^2>={:.2}({:.2}) formula={:.2} curl-only={:.2} dev={:.2} sigma", n, beta, m, e, beta*p*q, beta*p*dq, (m-beta*p*q)/e); return; }
    let lv: Vec<f64> = [0.0, 1.0, 2.0, 4.0].iter().cloned().filter(|&x| x <= n as f64/4.0+1e-9).collect(); let nl = lv.len(); let rmax = (n/4) as i32;
    let mut rec: std::collections::BTreeMap<String, Vec<f64>> = Default::default(); let mut put = |k: String, v: f64| rec.entry(k).or_default().push(v);
    for _ in 0..nc { upd(&mut u, &mut rng, 15); put("00 plaq".into(), plaq(&l, &u));
        let mut us = vec![u.clone()]; let mut t0 = 0.0; for &r in &lv[1..] { let mut w = us.last().unwrap().clone(); flow(&l, &mut w, r*r/8.0-t0); t0 = r*r/8.0; put(format!("01 t2E l={}", r), t0*t0*2.0*(D*(D-1)/2) as f64*2.0*(1.0-plaq(&l, &w))); us.push(w); }
        let (e0, f0) = low(&l, &u, &mut rg); put("02 mu_bare".into(), e0[0]); put("02 mu_bare N2".into(), e0[0]*(n*n) as f64); let _ = f0;
        let (e, f) = low(&l, &us[nl-1], &mut rg); for i in 0..3 { put(format!("03 mu{}_smeared N2", i+1), e[i]*(n*n) as f64); }
        for j in 0..nl { put(format!("04 frame grad2 on l={}", lv[j]), ray(&l, &us[j], &f[0])); if j > 0 { put(format!("05 l2*frame grad2 l={}", lv[j]), lv[j]*lv[j]*ray(&l, &us[j], &f[0])); } }
        let (fa, fb) = (&f[0], &f[1]); let g2 = (0..l.v).map(|s| { let c = cross(&fa[s], &fb[s]); dot(&c, &c) }).sum::<f64>()/l.v as f64; put("06 mean |[a,b]|^2".into(), g2);
        let triv: Conf = vec![[[1.0, 0.0, 0.0, 0.0]; D]; l.v]; let ez: F = vec![[0.0, 0.0, 1.0]; l.v]; let cnt = |r: i32| ((2*r+1) as f64).powi(D as i32)-((2*r-1) as f64).powi(D as i32);
        let nn = (n*n) as f64; let own = |r: i32| -> usize { let t = n as f64/(4.0*r as f64); let mut b = 0; for j in 0..nl { if lv[j] <= t+1e-9 { b = j; } } b };
        // family: w_r = r^-4 / N^2 per mode
        let (mut lam, mut t2, mut lamb, mut t2b, mut crs, mut crb) = (0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
        for r in 1..=rmax { let w = (r as f64).powi(-4)/nn; let ns = 6; let mut sf = 0.0; let mut sc = vec![(0.0, 0.0); nl]; for _ in 0..ns { let p = shell(r, &mut rg); sf += curl(&l, &triv, &ez, &p).0; for j in 0..nl { let (c, h) = curl(&l, &us[j], fa, &p); sc[j].0 += c; sc[j].1 += h; if j == own(r) { t2 += cnt(r)/ns as f64*(w*c).powi(2); } if j == 0 { t2b += cnt(r)/ns as f64*(w*c).powi(2); } }
                let (_, g) = sform(&l, &us[own(r)], fa, fb, &p, &p, true); lam += cnt(r)*w*g.abs()/ns as f64; let (_, g) = sform(&l, &us[0], fa, fb, &p, &p, true); lamb += cnt(r)*w*g.abs()/ns as f64; }
            for j in 0..nl { put(format!("07 kappa r={} l={}", r, lv[j]), sc[j].0/sf); put(format!("08 kappa(H2) r={} l={}", r, lv[j]), sc[j].1/sf); if j == own(r) { put(format!("09 kappa own r={}", r), sc[j].0/sf); } } }
        for r in 1..=rmax { for s in 1..=rmax { let ns = 2; let (w, x) = ((r as f64).powi(-4)/nn, (s as f64).powi(-4)/nn); for _ in 0..ns { let (p, q) = (shell(r, &mut rg), shell(s, &mut rg)); let k = own(r.max(s)); crs += cnt(r)*cnt(s)*w*x*sform(&l, &us[k], fa, fb, &p, &q, false).0/ns as f64; crb += cnt(r)*cnt(s)*w*x*sform(&l, &us[0], fa, fb, &p, &q, false).0/ns as f64; } } }
        // lambda h with h_p = 1/N^2 in plane 01: ||h||^2 = 1, gain^2 = (sum Q.h)^2
        let (gs, gb) = (lam/nn, lamb/nn); put("10 lambda own".into(), gs); put("11 cross own".into(), crs); put("11 T2 own".into(), t2); put("12 P own".into(), (crs+t2)/(gs*gs)); put("13 lambda bare".into(), gb); put("14 cross bare".into(), crb); put("14 T2 bare".into(), t2b); put("15 P bare".into(), (crb+t2b)/(gb*gb));
        if u1 { let z = (0..l.v).map(|s| { let c = cross(&[0.0, 0.0, fa[s][2]], &[0.0, 0.0, fb[s][2]]); dot(&c, &c) }).sum::<f64>(); put("16 gain in allowed directions".into(), z); }
    }
    println!("# {} D={} N={} beta={} conf={} seed={}", mode, D, n, beta, nc, seed); for (k, v) in &rec { let (m, e) = mean(v); println!("{:<28} {:>12.5} ({:.5})", k, m, e); }
}
