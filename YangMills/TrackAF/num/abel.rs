// Track AF. SU(2) lattice gauge theory in a slab x0 = 1..T behind a fixed face with a constant abelian field.
// Weight exp(beta * sum_p (1/2) Re tr U_p). Quaternion conventions, a0 sampler and generator from TrackHT/num/heal.rs.
// Eight sites per vector: x3 = lane * L/8 + i. L/8 is even or the lanes are never neighbours, so a vector is updated at once.
// Build: rustc --edition 2021 -C opt-level=3 -C target-cpu=native -o /tmp/ym-abel/abel abel.rs
use std::collections::HashMap;
const N: usize = 8;
#[derive(Clone, Copy)] #[repr(align(32))] struct V([f32; N]);
type Q = [V; 4];
type S = [f32; 4];
macro_rules! op { ($t:ident, $f:ident, $o:tt) => { impl std::ops::$t for V { type Output = V; #[inline(always)] fn $f(self, b: V) -> V { let mut r = self; for i in 0..N { r.0[i] = r.0[i] $o b.0[i] } r } } } }
op!(Add, add, +); op!(Sub, sub, -); op!(Mul, mul, *);
impl std::ops::Neg for V { type Output = V; #[inline(always)] fn neg(self) -> V { let mut r = self; for i in 0..N { r.0[i] = -r.0[i] } r } }
#[inline(always)] fn v(x: f32) -> V { V([x; N]) }
#[inline(always)] fn mul(a: &Q, b: &Q) -> Q {
    [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]-(a[2]*b[3]-a[3]*b[2]),
     a[0]*b[2]+a[2]*b[0]-(a[3]*b[1]-a[1]*b[3]), a[0]*b[3]+a[3]*b[0]-(a[1]*b[2]-a[2]*b[1])]
}
#[inline(always)] fn dag(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
#[inline(always)] fn plus(a: &Q, b: &Q) -> Q { [a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3]] }
#[inline(always)] fn scale(a: &Q, s: V) -> Q { [a[0]*s, a[1]*s, a[2]*s, a[3]*s] }
#[inline(always)] fn norm(a: &Q) -> V { let n = a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]; let mut r = n; for i in 0..N { r.0[i] = n.0[i].sqrt() } r }
#[inline(always)] fn inv(a: V) -> V { let mut r = a; for i in 0..N { r.0[i] = 1./a.0[i].max(1e-20) } r }
fn splat(a: S) -> Q { [v(a[0]), v(a[1]), v(a[2]), v(a[3])] }
fn smul(a: S, b: S) -> S { let q = mul(&splat(a), &splat(b)); [q[0].0[0], q[1].0[0], q[2].0[0], q[3].0[0]] }

struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64) -> Rng { let mut z = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x1234567; let mut s = [0; 4];
        for x in s.iter_mut() { z = z.wrapping_add(0x9E3779B97F4A7C15); let mut y = z;
            y = (y ^ (y>>30)).wrapping_mul(0xBF58476D1CE4E5B9); y = (y ^ (y>>27)).wrapping_mul(0x94D049BB133111EB); *x = y ^ (y>>31); } Rng(s) }
    #[inline(always)] fn next(&mut self) -> u64 { let s = &mut self.0;
        let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]); let t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = s[3].rotate_left(45); r }
    #[inline(always)] fn u2(&mut self) -> (f32, f32) { let r = self.next(); (((r >> 41) as f32 + 0.5)/8388608., (((r & 0xffffffff) >> 9) as f32 + 0.5)/8388608.) }
    fn haar(&mut self) -> S { loop { let (a, b) = self.u2(); let (c, d) = self.u2(); let q = [2.*a-1., 2.*b-1., 2.*c-1., 2.*d-1.]; let n: f32 = q.iter().map(|x| x*x).sum::<f32>().sqrt(); if n < 1. && n > 0.01 { return q.map(|x| x/n) } } }
    /// (a0, sqrt(1-a0^2)), density sqrt(1-a0^2) exp(x a0)
    #[inline(always)] fn a0(&mut self, x: f32) -> (f32, f32) {
        if x < 2. { let lo = (-2.*x).exp(); loop { let (p, q) = self.u2(); let a = if x < 1e-6 { 2.*p-1. } else { 1. + (lo + p*(1.-lo)).ln()/x }; if q*q <= 1.-a*a { return (a, (1.-a*a).max(0.).sqrt()) } } }
        loop { let c = loop { let (p, q) = self.u2(); let (p, q) = (2.*p-1., 2.*q-1.); let n = p*p+q*q; if n < 1. && n > 1e-6 { break p*p/n } };
            let (p, q) = self.u2(); let (r, _) = self.u2(); let d = -(p.ln() + c*q.ln())/x; if r*r <= 1.-0.5*d { return (1.-d, (d*(2.-d)).max(0.).sqrt()) } } }
    #[inline(always)] fn sphere(&mut self) -> [f32; 3] { loop { let (p, q) = self.u2(); let (p, q) = (2.*p-1., 2.*q-1.); let n = p*p+q*q; if n < 1. { let r = 2.*(1.-n).sqrt(); return [p*r, q*r, 1.-2.*n] } } }
}

struct Lat { t: usize, l: usize, l3: usize, per: bool, u: Vec<Q>, up: Vec<[(u32, i8); 4]>, dn: Vec<[(u32, i8); 4]>, n3: usize, clean: Vec<Q> }
#[inline(always)] fn rot(q: &Q, r: i8) -> Q { if r == 0 { return *q } let mut o = *q; for c in 0..4 { for j in 0..N { o[c].0[j] = q[c].0[(j as i32 + r as i32 + N as i32) as usize % N] } } o }
impl Lat {
    fn new(t: usize, l: usize, per: bool) -> Lat {
        assert!(l%16 == 0); let l3 = l/N; let n3 = l*l*l3; let nv = (t+2)*n3; let (mut up, mut dn) = (vec![[(0, 0); 4]; nv], vec![[(0, 0); 4]; nv]);
        for s in 0..nv { let (x0, x1, x2, i) = (s/n3, s/(l*l3)%l, s/l3%l, s%l3); let id = |a: usize, b: usize, c: usize, d: usize| (((a*l+b)*l+c)*l3+d) as u32;
            let u0 = if per && x0 == t { 1 } else { (x0+1).min(t+1) }; let d0 = if per && x0 == 1 { t } else { x0.max(1)-1 };
            up[s] = [(id(u0, x1, x2, i), 0), (id(x0, (x1+1)%l, x2, i), 0), (id(x0, x1, (x2+1)%l, i), 0), (id(x0, x1, x2, (i+1)%l3), (i+1 == l3) as i8)];
            dn[s] = [(id(d0, x1, x2, i), 0), (id(x0, (x1+l-1)%l, x2, i), 0), (id(x0, x1, (x2+l-1)%l, i), 0), (id(x0, x1, x2, (i+l3-1)%l3), -((i == 0) as i8))]; }
        Lat { t, l, l3, per, u: vec![splat([1., 0., 0., 0.]); 4*nv], up, dn, n3, clean: vec![] }
    }
    fn at(&self, x: [usize; 4]) -> (usize, usize) { ((((x[0]*self.l+x[1])*self.l+x[2])*self.l3+x[3]%self.l3), x[3]/self.l3) }
    fn get(&self, x: [usize; 4], k: usize) -> S { let (s, j) = self.at(x); let q = &self.u[4*s+k]; [q[0].0[j], q[1].0[j], q[2].0[j], q[3].0[j]] }
    fn set(&mut self, x: [usize; 4], k: usize, a: S) { let (s, j) = self.at(x); for c in 0..4 { self.u[4*s+k][c].0[j] = a[c] } }
    #[inline(always)] fn lk(&self, s: u32, k: usize, r: i8) -> Q { rot(unsafe { self.u.get_unchecked(4*s as usize+k) }, r) }
    #[inline(always)] fn staple(&self, s: usize, k: usize) -> Q {
        let mut r = [v(0.); 4]; let (sk, rk) = self.up[s][k];
        for n in 0..4 { if n != k {
            let (sn, rn) = self.up[s][n]; let a = self.lk(sk, n, rk); let b = self.lk(sn, k, rn); let c = self.lk(s as u32, n, 0);
            r = plus(&r, &mul(&a, &dag(&mul(&c, &b))));
            let (d, rd) = self.dn[s][n]; let (e, _) = self.dn[sk as usize][n]; let a = self.lk(e, n, rk+rd); let b = self.lk(d, k, rd); let c = self.lk(d, n, rd);
            r = plus(&r, &mul(&dag(&mul(&b, &a)), &c));
        } } r
    }
    fn heat(&mut self, beta: f32, r: &mut Rng) { for s in self.n3..self.n3*(self.t+1) { for k in 0..4 {
        let st = self.staple(s, k); let n = norm(&st); let mut g = [v(0.); 4];
        for j in 0..N { let (a, t) = r.a0(beta*n.0[j]); let p = r.sphere(); g[0].0[j] = a; for c in 0..3 { g[c+1].0[j] = t*p[c] } }
        let q = mul(&g, &scale(&dag(&st), inv(n))); self.u[4*s+k] = scale(&q, inv(norm(&q))); } } }
    fn over(&mut self) { for s in self.n3..self.n3*(self.t+1) { for k in 0..4 {
        let st = self.staple(s, k); let w = scale(&dag(&st), inv(norm(&st))); let q = mul(&mul(&w, &dag(&self.u[4*s+k])), &w); self.u[4*s+k] = scale(&q, inv(norm(&q))); } } }
    fn unit(&mut self, beta: f64, nor: usize, r: &mut Rng) { self.heat(beta as f32, r); for _ in 0..nor { self.over() } }
    fn metro(&mut self, beta: f32, w: f32, r: &mut Rng) { for s in self.n3..self.n3*(self.t+1) { for k in 0..4 { let st = self.staple(s, k); let old = self.u[4*s+k]; let mut g = [v(0.); 4];
        for j in 0..N { let p = r.sphere(); let a = w*r.u2().0; g[0].0[j] = a.cos(); for c in 0..3 { g[c+1].0[j] = a.sin()*p[c] } }
        let new = mul(&g, &old); let (e, f) = (mul(&new, &st)[0], mul(&old, &st)[0]); for j in 0..N { if r.u2().0.ln() < beta*(e.0[j]-f.0[j]) { for c in 0..4 { self.u[4*s+k][c].0[j] = new[c].0[j] } } } } } }
    /// sum of 1 - tr/2 over plaquettes based at layer x0, [electric, magnetic]
    fn act(&self, x0: usize) -> [f64; 2] { let mut o = [0.; 2]; for s in x0*self.n3..(x0+1)*self.n3 { for k in 0..4 { for n in k+1..4 {
        let ((a, ra), (b, rb)) = (self.up[s][k], self.up[s][n]);
        let p = mul(&mul(&self.u[4*s+k], &self.lk(a, n, ra)), &dag(&mul(&self.u[4*s+n], &self.lk(b, k, rb))))[0]; for j in 0..N { o[(k > 0) as usize] += 1.-p.0[j] as f64 } } } } o }
    fn face(&mut self, th: f64) { let l = self.l; for i in 0..l*l*l { let x = [0, i/(l*l), i/l%l, i%l]; let a = th*x[1] as f64; self.set(x, 2, [a.cos() as f32, 0., 0., a.sin() as f32]); } }
    fn pin(&mut self, phi: f64, chi: f64) { for i in 0..64 { let x = [0, i/16, i/4%4, i%4]; let g = [phi.cos() as f32, (phi.sin()*chi.cos()) as f32, (phi.sin()*chi.sin()) as f32, 0.];
        for k in 1..4 { let u = self.get(x, k); self.set(x, k, smul(g, u)) } } }
    fn start(&mut self, hot: bool, r: &mut Rng) { let l = self.l; for x0 in 1..=self.t { for i in 0..l*l*l { let x = [x0, i/(l*l), i/l%l, i%l]; for k in 0..4 {
        let q = if hot { r.haar() } else { let f = if k == 0 || self.per { [1., 0., 0., 0.] } else { self.get([0, x[1], x[2], x[3]], k) }; let p = r.sphere(); let e = 0.1f32; smul([e.cos(), e.sin()*p[0], e.sin()*p[1], e.sin()*p[2]], f) }; self.set(x, k, q) } } }
        if !hot && !self.per { for b in [20., 40., 80., 160.] { for _ in 0..40 { self.unit(b, 4, r) } } } }
    /// ordered start: the annealed L = 16 configuration, repeated
    fn tile(&mut self, f: &str) { let mut o = Lat::new(8, 16, false); let d = std::fs::read(f).unwrap(); for (i, x) in d.chunks(4).enumerate() { o.u[i/32][i/8%4].0[i%8] = f32::from_le_bytes(x.try_into().unwrap()) }
        let l = self.l; for x0 in 1..=self.t.min(8) { for i in 0..l*l*l { let x = [x0, i/(l*l), i/l%l, i%l]; for k in 0..4 { self.set(x, k, o.get([x0, x[1]%16, x[2]%16, x[3]%16], k)) } } } }
    /// Thermal noise on the face: a slice of a periodic configuration in Coulomb gauge multiplies the face. proj: remove, in blocks of side 8,
    /// the charged part at the momenta (+-pi/2, +-pi/2, 0) of the crystal at th = pi/2.
    fn noise(&mut self, beta: f64, proj: bool, r: &mut Rng) { let l = self.l; let n = l*l*l; self.clean = self.u[..4*self.n3].to_vec(); let mut p = Lat::new(8, l, true); p.start(false, r); for _ in 0..80 { p.unit(beta, 4, r) }
        let xs = |i: usize| [1, i/(l*l), i/l%l, i%l]; let mut g: Vec<S> = (0..3*n).map(|j| p.get(xs(j%n), j/n+1)).collect(); let st = [l*l, l, 1]; let up = |i: usize, k: usize| { let c = i/st[k]%l; i-c*st[k]+(c+1)%l*st[k] }; let dn = |i: usize, k: usize| { let c = i/st[k]%l; i-c*st[k]+(c+l-1)%l*st[k] };
        let dg = |a: S| [a[0], -a[1], -a[2], -a[3]]; let tr = |g: &Vec<S>| g.iter().map(|x| x[0] as f64).sum::<f64>()/(3*n) as f64; let t0 = tr(&g);
        for _ in 0..400 { for i in 0..n { let mut a = [0f32; 4]; for k in 0..3 { let (x, y) = (g[k*n+i], dg(g[k*n+dn(i, k)])); for c in 0..4 { a[c] += x[c]+y[c] } } // h maximises tr(h a)
            let h = dg(a); let m = (h.iter().map(|x| x*x).sum::<f32>()).sqrt(); let mut h = h.map(|x| x/m); let om = 1.7f32; let t = h[0].clamp(-1., 1.).acos(); let f = if t > 1e-6 { (om*t).sin()/t.sin() } else { om }; h = [(om*t).cos(), h[1]*f, h[2]*f, h[3]*f];
            for k in 0..3 { g[k*n+i] = smul(h, g[k*n+i]); let d = dn(i, k); g[k*n+d] = smul(g[k*n+d], dg(h)); } } } let _ = up;
        for x in g.iter_mut() { let m = x.iter().map(|y| y*y).sum::<f32>().sqrt(); *x = x.map(|y| y/m) }
        let ch = |g: &Vec<S>| g.iter().map(|x| (x[1]*x[1]+x[2]*x[2]) as f64).sum::<f64>()/n as f64; let c0 = ch(&g);
        if proj { for k in 0..3 { for b in 0..(l/8).pow(3) { let m = l/8; let o = [b/(m*m)*8, b/m%m*8, b%m*8]; let ids: Vec<([usize; 2], usize)> = (0..512).map(|j| ([j/64, j/8%8], k*n+((o[0]+j/64)*l+o[1]+j/8%8)*l+o[2]+j%8)).collect();
            for _ in 0..3 { for (a, c) in [(1, 1), (1, 3), (3, 1), (3, 3)] { let ph = |x: [usize; 2]| [(1f32, 0f32), (0., 1.), (-1., 0.), (0., -1.)][(a*x[0]+c*x[1])%4]; let mut z = [0f32; 2];
                for &(x, i) in &ids { let (e, f) = ph(x); let q = g[i]; z[0] += (q[1]*e+q[2]*f)/512.; z[1] += (q[2]*e-q[1]*f)/512.; }
                for &(x, i) in &ids { let (e, f) = ph(x); let q = &mut g[i]; q[1] -= z[0]*e-z[1]*f; q[2] -= z[1]*e+z[0]*f; let v = q[1]*q[1]+q[2]*q[2]+q[3]*q[3]; if v < 1. { q[0] = (1.-v).sqrt()*q[0].signum() } else { *q = q.map(|y| y/(v+q[0]*q[0]).sqrt()) } } } } } } }
        for j in 0..3*n { let mut x = xs(j%n); x[0] = 0; let u = self.get(x, j/n+1); self.set(x, j/n+1, smul(g[j], u)) }
        eprintln!("noise,{},{},mean a0 before {:.4} after {:.4},charged {:.4} -> {:.4}", beta, l, t0, tr(&g), c0, ch(&g)); }
    /// Matched pin: the pin follows the pattern of the charged field of the annealed state in the cube (largest size phi), turned by chi.
    fn pin_matched(&mut self, phi: f64, chi: f64, f: &str) { let mut o = Lat::new(self.t, self.l, false); o.u.copy_from_slice(&self.u); if !self.clean.is_empty() { o.u[..4*self.n3].copy_from_slice(&self.clean) } o.tile(f); let w = o.w(); let l = self.l; let n = l*l*l;
        let id = |i: usize, k: usize| w[(k-1)*n+(i/16*l+i/4%4)*l+i%4]; let m = (0..64).flat_map(|i| (1..4).map(move |k| (i, k))).map(|(i, k)| id(i, k)[0].hypot(id(i, k)[1])).fold(0f32, f32::max) as f64;
        for i in 0..64 { for k in 1..4 { let z = id(i, k); let a = phi*z[0].hypot(z[1]) as f64/m; let c = chi+(z[1] as f64).atan2(z[0] as f64); let x = [0, i/16, i/4%4, i%4];
            let u = self.get(x, k); self.set(x, k, smul([a.cos() as f32, (a.sin()*c.cos()) as f32, (a.sin()*c.sin()) as f32, 0.], u)) } } }
    /// Exact heat bath of the global U(1) angle of all dynamic links. Only the plaquettes on pinned links feel it.
    fn turn(&mut self, beta: f64, r: &mut Rng) { let mut z = [0f64; 2]; let (n, l) = if self.clean.is_empty() { (64, 4) } else { (self.l.pow(3), self.l) }; for i in 0..n { let x = [i/(l*l), i/l%l, i%l]; for k in 1..4 { let (u, p) = (self.get([1, x[0], x[1], x[2]], k), self.get([0, x[0], x[1], x[2]], k));
            z[0] += (u[1]*p[1]+u[2]*p[2]) as f64; z[1] += (u[2]*p[1]-u[1]*p[2]) as f64; } }
        let kp = (beta*z[0].hypot(z[1])).max(1e-6); let t = 1.+(1.+4.*kp*kp).sqrt(); let rho = (t-(2.*t).sqrt())/(2.*kp); let s = (1.+rho*rho)/(2.*rho); // von Mises, Best-Fisher
        let f = loop { let (a, b) = r.u2(); let (c, _) = r.u2(); let y = (std::f64::consts::PI*a as f64).cos(); let g = (1.+s*y)/(s+y); let h = kp*(s-g); if h*(2.-h) > b as f64 || (h/b as f64).ln()+1.-h >= 0. { break g.clamp(-1., 1.).acos()*if c > 0.5 { 1. } else { -1. } } };
        let f = f-z[1].atan2(z[0]); let (co, si) = (v(f.cos() as f32), v(f.sin() as f32)); for q in &mut self.u[4*self.n3..4*self.n3*(self.t+1)] { let (a, b) = (q[1], q[2]); q[1] = a*co-b*si; q[2] = a*si+b*co; } }
    /// charged part of U_k(1,x) U_k(0,x)^dagger
    fn w(&self) -> Vec<[f32; 2]> { let l = self.l; let n = l*l*l; let mut o = vec![[0.; 2]; 3*n]; for k in 1..4 { for s in 0..self.n3 { let f = if self.clean.is_empty() { &self.u } else { &self.clean }; let q = mul(&self.u[4*(self.n3+s)+k], &dag(&f[4*s+k])); let b = s/self.l3*l; let i = s%self.l3;
        for j in 0..N { o[(k-1)*n+b+j*self.l3+i] = [q[1].0[j], q[2].0[j]] } } } o }
}
fn dft(w: &mut [[f32; 2]], l: usize, ax: usize) { let n = l*l*l; let st = [l*l, l, 1][ax]; let tw: Vec<[f32; 2]> = (0..l).map(|i| { let a = std::f64::consts::TAU*i as f64/l as f64; [a.cos() as f32, -a.sin() as f32] }).collect();
    let (mut re, mut im) = (vec![0f32; l], vec![0f32; l]); let mat: Vec<[f32; 2]> = (0..l*l).map(|i| tw[(i/l)*(i%l)%l]).collect(); let (mr, mi): (Vec<f32>, Vec<f32>) = mat.iter().map(|x| (x[0], x[1])).unzip();
    for b in 0..n { if b/st%l != 0 { continue } let (mut or, mut oi) = (vec![0f32; l], vec![0f32; l]);
        for i in 0..l { re[i] = w[b+i*st][0]; im[i] = w[b+i*st][1]; }
        for i in 0..l { let (a, c) = (re[i], im[i]); let (r, m) = (&mr[i*l..(i+1)*l], &mi[i*l..(i+1)*l]); for q in 0..l { or[q] += a*r[q]-c*m[q]; oi[q] += a*m[q]+c*r[q]; } }
        for q in 0..l { w[b+q*st] = [or[q], oi[q]] } } }

struct Args(HashMap<String, String>);
impl Args { fn f(&self, k: &str, d: f64) -> f64 { self.0.get(k).map_or(d, |x| x.parse().unwrap()) } fn n(&self, k: &str, d: usize) -> usize { self.0.get(k).map_or(d, |x| x.parse().unwrap()) } }
fn stat(x: &[f64]) -> (f64, f64) { let n = x.len() as f64; let m = x.iter().sum::<f64>()/n; (m, (x.iter().map(|y| (y-m)*(y-m)).sum::<f64>()/(n-1.)/n).sqrt()) }

fn main() {
    let a: Vec<String> = std::env::args().collect(); let mode = a[1].clone(); let a = Args(a[2..].iter().map(|x| { let (k, w) = x.split_once('=').unwrap(); (k.into(), w.into()) }).collect());
    let mut r = Rng::new(a.n("seed", 1) as u64); let (t, l, b, nor) = (a.n("T", 8), a.n("L", 16), a.f("beta", 2.4), a.n("nor", 4)); let nl = l*l*l; let pi = std::f64::consts::PI; let th = a.f("th", 0.)*pi/8.;
    match mode.as_str() {
        "speed" => { let mut u = Lat::new(t, l, false); u.face(th); u.start(true, &mut r); let z = std::time::Instant::now(); for _ in 0..5 { u.heat(b as f32, &mut r) } let h = z.elapsed().as_secs_f64()/5.; let z = std::time::Instant::now(); for _ in 0..5 { u.over() } let o = z.elapsed().as_secs_f64()/5.;
            let z = std::time::Instant::now(); let mut w = u.w(); for k in 0..3 { for x in 0..3 { dft(&mut w[k*nl..(k+1)*nl], l, x) } } let n = (4*t*nl) as f64;
            println!("speed L={} heat {:.1} ns/link, over {:.1} ns/link, unit {:.4} s, fft {:.4} s", l, h/n*1e9, o/n*1e9, h+nor as f64*o, z.elapsed().as_secs_f64()); }
        "plaq" => { let mut u = Lat::new(t, l, true); u.start(true, &mut r); for _ in 0..a.n("therm", 200) { u.unit(b, nor, &mut r) } let mut bs = vec![];
            for _ in 0..10 { let mut s = 0.; let m = a.n("meas", 200)/10; for _ in 0..m { u.unit(b, nor, &mut r); for x in 1..=t { let e = u.act(x); s += e[0]+e[1] } } bs.push(1.-s/(m*6*t*nl) as f64) } let (m, e) = stat(&bs); println!("plaq,{},{},{},{:.6},{:.6}", b, t, l, m, e); }
        // heat bath + overrelaxation against Metropolis, with fixed links
        "metro" => { let mut res = vec![]; let mut u = Lat::new(t, l, false); u.face(th); u.pin(0.6, 0.3); u.start(true, &mut r); for _ in 0..1000 { u.unit(b, 4, &mut r) } for alg in 0..2 { let mut bl: [Vec<f64>; 4] = Default::default();
            for k in 0..21 { let mut s = [0.; 4]; let m = a.n("meas", 400)/20; for _ in 0..m { if alg == 0 { u.unit(b, 1, &mut r); u.turn(b, &mut r) } else { for _ in 0..10 { u.metro(b as f32, (2./b.sqrt()) as f32, &mut r) } }
                let (p, q) = (u.act(0), u.act(1)); let w = u.w(); s[0] += p[0]; s[1] += q[0]+q[1]; s[2] += w.iter().map(|x| (x[0]*x[0]+x[1]*x[1]) as f64).sum::<f64>(); for i in 0..64 { s[3] += w[(i/16*l+i/4%4)*l+i%4][0] as f64*nl as f64/64. } }
                if k > 0 { for i in 0..4 { bl[i].push(s[i]/(m*nl) as f64) } } } res.push(bl.map(|x| stat(&x))) }
            for i in 0..4 { let (x, y) = (res[0][i], res[1][i]); println!("metro,{},{:.3},O{},{:.5},{:.5},{:.5},{:.5},{:.1}", b, th, i, x.0, x.1, y.0, y.1, (x.0-y.0)/x.1.hypot(y.1)) } }
        // free field: action per site of the face and <|w_k|^2>, times beta
        "free" => { let mut u = Lat::new(t, l, false); u.start(false, &mut r); for _ in 0..200 { u.unit(b, nor, &mut r) } let (mut o, mut wk) = (vec![], [vec![], vec![], vec![]]); for _ in 0..20 { let (mut s, mut p) = (0., [0.; 3]); for _ in 0..10 { u.unit(b, nor, &mut r); for x in 0..=t { let e = u.act(x); s += e[0] + if x > 0 { e[1] } else { 0. } } let w = u.w(); for i in 0..3*nl { p[i/nl] += (w[i][0]*w[i][0]+w[i][1]*w[i][1]) as f64 } }
            o.push(s*b/(10*nl) as f64); for k in 0..3 { wk[k].push(p[k]*b/(10*nl) as f64) } } let (m, e) = stat(&o); print!("free,{},{},{},{:.4},{:.4}", b, t, l, m, e); for k in 0..3 { let (m, e) = stat(&wk[k]); print!(",{:.5},{:.5}", m, e) } println!(); }
        // slow annealing at L = 16 to the classical state; keeps the configuration of least action over the seeds
        "anneal" => { let mut best = a.f("best", 1e9); for sd in 0..a.n("tries", 3) { let mut u = Lat::new(t, l, false); u.face(th); u.start(true, &mut r); let n = a.n("steps", 1500); let (b0, b1) = (a.f("b0", 4.), a.f("b1", 3000.));
            for i in 0..n { u.unit(b0*(b1/b0).powf(i as f64/n as f64), nor, &mut r) } for _ in 0..50 { u.heat(1e6, &mut r); u.over() } let mut e = 0.; for x in 0..=t { let y = u.act(x); e += y[0] + if x > 0 { y[1] } else { 0. } } e /= nl as f64;
            let mut w = u.w(); let mut pk = [0.; 3]; for i in 0..3*nl { pk[i/nl] += (w[i][0]*w[i][0]+w[i][1]*w[i][1]) as f64/nl as f64 } for k in 0..3 { for x in 0..3 { dft(&mut w[k*nl..(k+1)*nl], l, x) } }
            let pw: Vec<f64> = (0..nl).map(|j| (0..3).map(|k| { let x = w[k*nl+j]; (x[0]*x[0]+x[1]*x[1]) as f64 }).sum::<f64>()/(nl as f64).powi(2)).collect(); let mut ix: Vec<usize> = (0..nl).collect(); ix.sort_by(|&i, &j| pw[j].total_cmp(&pw[i]));
            print!("anneal,{},{},S={:.5},w2={:.3}:{:.3}:{:.3}", th*8./pi, sd, e, pk[0], pk[1], pk[2]); for &i in &ix[..8] { print!(",{}:{}:{}={:.3}", i/(l*l), i/l%l, i%l, pw[i]) } println!();
            if e < best { best = e; let mut o: Vec<u8> = vec![]; for q in &u.u { for c in q { for x in c.0 { o.extend(x.to_le_bytes()) } } } std::fs::write(format!("/tmp/ym-abel/cold{}", th*8./pi), o).unwrap(); } } }
        // mean action of the slab per site of the face (without beta), from an annealed or cold start, over a list of beta going down
        "act" => { let mut u = Lat::new(t, l, false); u.face(th); if th == 0. { u.start(false, &mut r) } else { u.tile(&format!("/tmp/ym-abel/cold{}", a.f("th", 0.))) }
            for b in [14., 10., 8., 6., 5., 4., 3.5, 3.05, 2.5, 2., 1.5, 1., 0.5] { for _ in 0..40 { u.unit(b, nor, &mut r) } let mut bs = vec![]; for _ in 0..10 { let mut s = 0.; for _ in 0..5 { u.unit(b, nor, &mut r); for x in 0..=t { let e = u.act(x); s += e[0] + if x > 0 { e[1] } else { 0. } } } bs.push(s/(5*nl) as f64) } let (m, e) = stat(&bs); println!("act,{},{},{:.6},{:.6}", a.f("th", 0.), b, m, e) } }
        "run" => run(&a, &mut r, t, l, b, nor, th),
        _ => panic!() }
}

fn run(a: &Args, r: &mut Rng, t: usize, l: usize, b: f64, nor: usize, th: f64) {
    let nl = l*l*l; let phi = a.f("phi", 0.); let dchi = a.f("dchi", 0.); let (ntherm, nm, gap) = (a.n("therm", 200), a.n("meas", 200), a.n("gap", 2)); let nb = a.n("blocks", 20);
    let tag = format!("{},{},{},{},{},{}", a.f("th", 0.), b, l, t, phi, dchi); let z = std::time::Instant::now();
    let mut c: Vec<Lat> = (0..2).map(|i| { let mut u = Lat::new(t, l, false); u.face(th); let nz = a.n("noise", 0); if nz > 0 { u.noise(b, nz == 2, &mut Rng::new(a.n("nseed", 1) as u64+9000)); eprintln!("face magnetic action per site {:.4}", b*u.act(0)[1]/nl as f64) } if phi != 0. { if a.n("mp", 0) == 1 { u.pin_matched(phi, i as f64*dchi, &format!("/tmp/ym-abel/cold{}", a.f("th", 0.))) } else { u.pin(phi, i as f64*dchi) } } if (i == 1 && a.n("both", 0) == 0) || th == 0. { u.start(i == 1, r) } else { u.tile(&format!("/tmp/ym-abel/cold{}", a.f("th", 0.))) } u }).collect();
    for _ in 0..ntherm { for u in &mut c { u.unit(b, nor, r); if phi != 0. { u.turn(b, r) } } }
    let mut wb = vec![vec![[0f64; 2]; 3*nl]; 2*nb]; let mut pw = vec![0f64; nl]; let mut p0b = vec![0.; nb]; let per = nm/nb;
    for m in 0..per*nb { for _ in 0..gap { for u in &mut c { u.unit(b, nor, r); if phi != 0. { u.turn(b, r) } } }
        let ws: Vec<_> = c.iter().map(|u| u.w()).collect(); let bl = m/per; let mut q = [0f64; 2]; print!("m,{},{}", tag, m);
        for i in 0..3*nl { let (x, y) = (ws[0][i], ws[1][i]); q[0] += (x[0]*y[0]+x[1]*y[1]) as f64; q[1] += (x[1]*y[0]-x[0]*y[1]) as f64; }
        print!(",{:.6e},{:.6e}", q[0]/nl as f64, q[1]/nl as f64);
        for (i, mut w) in ws.into_iter().enumerate() { let mut p = [0.; 3]; for j in 0..3*nl { p[j/nl] += (w[j][0]*w[j][0]+w[j][1]*w[j][1]) as f64/nl as f64; for d in 0..2 { wb[2*bl+i][j][d] += w[j][d] as f64/per as f64 } }
            let p0 = p[0]+p[1]+p[2]; p0b[bl] += p0/(2*per) as f64; for k in 0..3 { dft(&mut w[k*nl..(k+1)*nl], l, 2) }
            // s3[q] = |W(x1,x2;q3)|^2 averaged, so that sum over q3 of s3 = p0
            let mut s3 = vec![0f64; l]; for j in 0..3*nl { s3[j%l] += (w[j][0]*w[j][0]+w[j][1]*w[j][1]) as f64/(nl*l) as f64 }
            let g3: f64 = (0..l).map(|q| if q%2 == 0 { s3[q] } else { -s3[q] }).sum();
            for k in 0..3 { dft(&mut w[k*nl..(k+1)*nl], l, 1); dft(&mut w[k*nl..(k+1)*nl], l, 0) }
            let mut gd = 0.; let mut mx = 0f64; let mut y4 = 0.; for j in 0..nl { let mut s = 0.; for k in 0..3 { let x = w[k*nl+j]; s += (x[0]*x[0]+x[1]*x[1]) as f64 } s /= (nl as f64).powi(2); pw[j] += s/(2*per*nb) as f64; mx = mx.max(s); y4 += s*s; gd += if (j/(l*l)+j/l%l+j%l)%2 == 0 { s } else { -s }; }
            print!(",{:.5},{:.5},{:.5},{:.6e},{:.6e},{:.6e},{:.6e},{:.6e},{:.6e}", p[0], p[1], p[2], s3[0], (s3[1]+s3[l-1])/2., g3, gd, mx, y4); }
        println!(); }
    // structure factor maxima over all momenta
    let p0 = p0b.iter().sum::<f64>()/nb as f64; let mut ix: Vec<usize> = (0..nl).collect(); ix.sort_by(|&i, &j| pw[j].total_cmp(&pw[i])); print!("s,{},{:.5}", tag, p0); for &i in &ix[..6] { print!(",{}:{}:{}={:.5}", i/(l*l), i/l%l, i%l, pw[i]/p0) } println!();
    // pin response from products of time averages of independent copies; jackknife over blocks
    let far = |i: usize| { let d = |x: usize| { let y = (2*x+l*2-3)%(2*l); y.min(2*l-y) as f64/2. }; [i/(l*l), i/l%l, i%l].iter().any(|&x| d(x) >= l as f64/4.) };
    let cube = |i: usize| [i/(l*l), i/l%l, i%l].iter().all(|&x| x >= l/2 && x < l/2+4);
    let mut out = String::new(); for (nam, sel) in [("cube", &cube as &dyn Fn(usize) -> bool), ("far", &far)] { let ids: Vec<usize> = (0..3*nl).filter(|&i| sel(i%nl)).collect(); let nn = ids.len() as f64/3.;
        for im in 0..2 { let f = |skip: usize| { let nbk = if skip < nb { nb-1 } else { nb } as f64; let mut s = 0.; for &i in &ids { let mut x = [[0f64; 2]; 2]; for k in 0..nb { if k != skip { for c in 0..2 { for d in 0..2 { x[c][d] += wb[2*k+c][i][d]/nbk } } } } s += if im == 0 { x[0][0]*x[1][0]+x[0][1]*x[1][1] } else { x[0][1]*x[1][0]-x[0][0]*x[1][1] } } s/nn/p0 };
            let full = f(nb); let j: Vec<f64> = (0..nb).map(|k| f(k)).collect(); let mj = j.iter().sum::<f64>()/nb as f64; let e = ((nb-1) as f64/nb as f64*j.iter().map(|x| (x-mj)*(x-mj)).sum::<f64>()).sqrt(); out += &format!(",{}{},{:.6},{:.6}", nam, ["Re", "Im"][im], full, e); } }
    println!("p,{}{}", tag, out); eprintln!("time,{},{:.1}", tag, z.elapsed().as_secs_f64());
}
