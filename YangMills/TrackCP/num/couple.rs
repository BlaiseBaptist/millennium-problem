// Track CP. Influence of one outside cell on a box, in total variation. Lattice core from ../../TrackHT/num/heal.rs.
// Weight exp(beta * sum_p (1/2) Re tr U_p); for group=u1, exp(beta * sum_p cos(theta_p)). A link belongs to the cell of its base site.
// Build: rustc --edition 2021 -O -C target-cpu=native -o couple couple.rs
use std::collections::HashMap;
type Q = [f64; 4];
const ONE: Q = [1., 0., 0., 0.];
#[inline(always)]
fn mul(a: Q, b: Q) -> Q {
    // (i s_j)(i s_k) = -delta - i eps s : vector part a0 b + b0 a - a x b
    [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
     a[0]*b[1]+a[1]*b[0]-(a[2]*b[3]-a[3]*b[2]),
     a[0]*b[2]+a[2]*b[0]-(a[3]*b[1]-a[1]*b[3]),
     a[0]*b[3]+a[3]*b[0]-(a[1]*b[2]-a[2]*b[1])]
}
#[inline(always)] fn dag(a: Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
#[inline(always)] fn add(a: &mut Q, b: Q) { for i in 0..4 { a[i] += b[i] } }
fn norm(a: Q) -> f64 { (a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+a[3]*a[3]).sqrt() }
fn scale(a: Q, s: f64) -> Q { [a[0]*s, a[1]*s, a[2]*s, a[3]*s] }
fn expv(v: [f64; 3]) -> Q {
    let t = (v[0]*v[0]+v[1]*v[1]+v[2]*v[2]).sqrt();
    let f = if t < 1e-12 { 1. } else { t.sin()/t };
    [t.cos(), f*v[0], f*v[1], f*v[2]]
}

struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64) -> Rng {
        let mut z = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x1234567; let mut s = [0; 4];
        for x in s.iter_mut() { z = z.wrapping_add(0x9E3779B97F4A7C15); let mut y = z;
            y = (y ^ (y>>30)).wrapping_mul(0xBF58476D1CE4E5B9); y = (y ^ (y>>27)).wrapping_mul(0x94D049BB133111EB); *x = y ^ (y>>31); }
        Rng(s)
    }
    fn next(&mut self) -> u64 { let s = &mut self.0; // xoshiro256++
        let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]); let t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = s[3].rotate_left(45); r }
    fn u(&mut self) -> f64 { ((self.next() >> 11) as f64 + 0.5) / (1u64 << 53) as f64 }
    fn sphere(&mut self) -> [f64; 3] { let z = 2.*self.u()-1.; let p = std::f64::consts::TAU*self.u(); let r = (1.-z*z).sqrt(); [r*p.cos(), r*p.sin(), z] }
    fn haar(&mut self) -> Q { loop { let q = [2.*self.u()-1., 2.*self.u()-1., 2.*self.u()-1., 2.*self.u()-1.]; let n = norm(q); if n < 1. && n > 0.01 { return scale(q, 1./n) } } }
    /// a0 with density sqrt(1-a0^2) exp(x a0): Kennedy-Pendleton, or Creutz for small x.
    fn a0(&mut self, x: f64) -> f64 {
        if x < 2. { let lo = (-2.*x).exp(); loop {
            let a = if x < 1e-9 { 2.*self.u()-1. } else { 1. + (lo + self.u()*(1.-lo)).ln()/x };
            let r = self.u(); if r*r <= 1.-a*a { return a } } }
        loop { let c = (std::f64::consts::TAU*self.u()).cos();
            let d = -(self.u().ln() + c*c*self.u().ln())/x; let r = self.u();
            if r*r <= 1. - 0.5*d { return 1.-d } }
    }
}


/// Torus of extent m = (n+2) d. Box = cells 1..n. Outside links are fixed. y = one outside cell, with links u (law U) and alt (law V).
struct Lat { m: usize, v: usize, u1: bool, u: Vec<Q>, alt: Vec<Q>, isy: Vec<bool>, flag: Vec<bool>, up: Vec<[usize; 4]>, dn: Vec<[usize; 4]>, x: Vec<[usize; 4]>, t: f64 }
impl Lat {
    fn new(m: usize, u1: bool) -> Lat {
        let v = m*m*m*m; let (mut up, mut dn, mut xs) = (vec![[0; 4]; v], vec![[0; 4]; v], vec![[0; 4]; v]); let w = [m*m*m, m*m, m, 1];
        for s in 0..v { for k in 0..4 { let c = s/w[k]%m; xs[s][k] = c; up[s][k] = s - c*w[k] + (c+1)%m*w[k]; dn[s][k] = s - c*w[k] + (c+m-1)%m*w[k]; } }
        Lat { m, v, u1, u: vec![ONE; 4*v], alt: vec![ONE; 4*v], isy: vec![false; 4*v], flag: vec![false; 4*v], up, dn, x: xs, t: 0. }
    }
    #[inline(always)]
    fn stap(&self, s: usize, k: usize, g: impl Fn(usize) -> Q) -> Q {
        let mut r = [0.; 4]; let sk = self.up[s][k];
        for n in 0..4 { if n != k {
            add(&mut r, mul(g(4*sk+n), dag(mul(g(4*s+n), g(4*self.up[s][n]+k)))));
            let d = self.dn[s][n]; add(&mut r, mul(dag(mul(g(4*d+k), g(4*self.dn[sk][n]+n))), g(4*d+n)));
        } } r
    }
    /// Staple of the action (1-t) S_U + t S_V.
    #[inline]
    fn staple(&self, l: usize) -> Q {
        let a = self.stap(l/4, l%4, |i| self.u[i]); if !self.flag[l] || self.t == 0. { return a }
        let b = self.stap(l/4, l%4, |i| if self.isy[i] { self.alt[i] } else { self.u[i] });
        let mut o = scale(a, 1.-self.t); add(&mut o, scale(b, self.t)); o
    }
    fn haar(&self, r: &mut Rng) -> Q { if self.u1 { let p = std::f64::consts::TAU*r.u(); [p.cos(), 0., 0., p.sin()] } else { r.haar() } }
    fn draw(&self, x: f64, r: &mut Rng) -> Q {
        if self.u1 { if x < 1e-6 { return self.haar(r) } // von Mises, Best and Fisher
            let ta = 1.+(1.+4.*x*x).sqrt(); let rh = (ta-(2.*ta).sqrt())/(2.*x); let q = (1.+rh*rh)/(2.*rh);
            loop { let z = (std::f64::consts::PI*r.u()).cos(); let f = (1.+q*z)/(q+z); let c = x*(q-f); let w = r.u();
                if c*(2.-c) > w || (c/w).ln()+1. >= c { let s = (1.-f*f).max(0.).sqrt(); return [f, 0., 0., if r.u() < 0.5 { s } else { -s }] } } }
        let a = r.a0(x); let n = r.sphere(); let t = (1.-a*a).max(0.).sqrt(); [a, t*n[0], t*n[1], t*n[2]]
    }
    fn heat(&mut self, l: usize, beta: f64, r: &mut Rng) { let v = self.staple(l); let k = norm(v);
        self.u[l] = if k < 1e-12 { self.haar(r) } else { mul(self.draw(beta*k, r), scale(dag(v), 1./k)) }; }
    fn over(&mut self, l: usize) { let v = self.staple(l); let k = norm(v); if k < 1e-12 { return }
        let w = scale(dag(v), 1./k); let q = mul(mul(w, dag(self.u[l])), w); self.u[l] = scale(q, 1./norm(q)); }
    fn unit(&mut self, ls: &[usize], beta: f64, nor: usize, r: &mut Rng) { for &l in ls { self.heat(l, beta, r) } for _ in 0..nor { for &l in ls { self.over(l) } } }
    fn links(&self, s: usize, k: usize, n: usize) -> [usize; 4] { [4*s+k, 4*self.up[s][k]+n, 4*self.up[s][n]+k, 4*s+n] }
    fn p(&self, q: &[usize; 4], alt: bool) -> f64 { let g = |i: usize| if alt && self.isy[i] { self.alt[i] } else { self.u[i] };
        mul(mul(g(q[0]), g(q[1])), dag(mul(g(q[3]), g(q[2]))))[0] }
    fn plaq(&self) -> f64 { let mut t = 0.; for s in 0..self.v { for k in 0..4 { for n in k+1..4 { t += self.p(&self.links(s, k, n), false) } } } t/(6*self.v) as f64 }
}
fn stat(x: &[f64]) -> (f64, f64) { let n = x.len() as f64; let m = x.iter().sum::<f64>()/n; (m, (x.iter().map(|y| (y-m)*(y-m)).sum::<f64>()/(n-1.)/n).sqrt()) }

struct Args(HashMap<String, String>);
impl Args {
    fn f(&self, k: &str, d: f64) -> f64 { self.0.get(k).map_or(d, |x| x.parse().unwrap()) }
    fn n(&self, k: &str, d: usize) -> usize { self.0.get(k).map_or(d, |x| x.parse().unwrap()) }
    fn s(&self, k: &str, d: &str) -> String { self.0.get(k).cloned().unwrap_or(d.into()) }
}

/// The set-up: a thermal torus, the box, the outside cell y, a second draw of y.
struct Setup { l: Lat, d: usize, n: usize, beta: f64, y: [usize; 4], all: Vec<usize>, bx: Vec<usize>, touch: Vec<[usize; 4]>, saved: Vec<Q>, rough: String, fl: Vec<usize>, div: f64 }
/// Mean of the scalar part under the one-link law: I2/I1 for SU(2), I1/I0 for U(1), by the continued fraction.
fn ratio(nu: f64, x: f64) -> f64 { let top = 30+(1.5*x) as usize; let mut r = 0.; for k in (0..top).rev() { r = x/(2.*(nu+k as f64)+x*r) } r }
impl Setup {
    fn new(a: &Args, r: &mut Rng) -> Setup {
        let (d, n, beta) = (a.n("D", 1), a.n("n", 6), a.f("beta", 2.3)); let mut l = Lat::new((n+2)*d, a.s("group", "su2") == "u1");
        if a.s("start", "hot") == "hot" { for i in 0..4*l.v { l.u[i] = l.haar(r) } }
        let all: Vec<usize> = (0..4*l.v).collect(); for _ in 0..a.n("therm", 150) { l.unit(&all, beta, 3, r) }
        let bx = all.iter().cloned().filter(|&i| l.x[i/4].iter().all(|&c| c >= d && c < (n+1)*d)).collect();
        Setup { saved: l.u.clone(), l, d, n, beta, y: [0; 4], all, bx, touch: vec![], rough: a.s("rough", "none"), fl: vec![], div: 1. }
    }
    fn cell(&self, l: usize) -> [usize; 4] { self.l.x[l/4].map(|c| c/self.d) }
    fn d2(&self, l: usize) -> usize { let c = self.cell(l); (0..4).map(|k| { let e = c[k] as i64-self.y[k] as i64; (e*e) as usize }).sum() }
    /// Dynamic links in cells with squared distance at most q from y.
    fn region(&self, q: usize) -> Vec<usize> { self.bx.iter().cloned().filter(|&i| self.d2(i) <= q).collect() }
    /// New boundary pair. kind 0: y below the box, 1: above.
    fn pair(&mut self, i: usize, gap: usize, qmax: usize, r: &mut Rng) {
        let (b, n, d) = (self.beta, self.n, self.d); self.l.t = 0.; self.l.u.copy_from_slice(&self.saved);
        for _ in 0..gap { let v = std::mem::take(&mut self.all); self.l.unit(&v, b, 3, r); self.all = v; } self.saved.copy_from_slice(&self.l.u);
        let ax = (i/2)%4; self.y = [(n+1)/2; 4]; self.y[ax] = if i%2 == 0 { 0 } else { n+1 };
        let y = self.y; let ys: Vec<usize> = self.all.iter().cloned().filter(|&l| self.cell(l) == y).collect();
        let layer = if i%2 == 0 { d-1 } else { (n+1)*d };
        if self.rough == "abelian" { // constant field strength in the plane (a+1,a+2) of the outside layer, flux 1/6 per plaquette
            let th = std::f64::consts::TAU/6.; for s in 0..self.l.v { let x = self.l.x[s]; if x[ax] == layer { for k in 1..4 { let e = (ax+k)%4;
                self.l.u[4*s+e] = if k == 2 { let p = th*x[(ax+1)%4] as f64; [p.cos(), 0., 0., p.sin()] } else { ONE }; } } } }
        for k in 0..4*self.l.v { self.l.isy[k] = false; self.l.flag[k] = false }
        let mut near = ys.clone(); near.extend(self.region(qmax)); for _ in 0..5 { self.l.unit(&near, b, 3, r) }
        let keep: Vec<Q> = ys.iter().map(|&l| self.l.u[l]).collect(); for _ in 0..20 { self.l.unit(&near, b, 3, r) }
        for (j, &l) in ys.iter().enumerate() { self.l.alt[l] = self.l.u[l]; self.l.u[l] = keep[j]; self.l.isy[l] = true; }
        if self.rough == "full" || self.rough == "sparse" { let sp = self.rough == "sparse"; let (c, e) = ((ax+1)%4, (ax+2)%4);
            for s in 0..self.l.v { let x = self.l.x[s]; if x[ax] != layer { continue }
                if (if sp { x[c]%4 == 1 || x[c]%4 == 2 } else { x[c]%2 == 1 }) && (!sp || x[e]%2 == 0) { let l = 4*s+e; self.l.u[l] = scale(self.l.u[l], -1.); if self.l.isy[l] { self.l.alt[l] = scale(self.l.alt[l], -1.) } } } }
        let mut dy = vec![false; 4*self.l.v]; for &l in &self.bx { dy[l] = true }
        self.touch.clear(); for s in 0..self.l.v { for k in 0..4 { for m in k+1..4 { let q = self.l.links(s, k, m);
            if q.iter().any(|&j| self.l.isy[j]) && q.iter().any(|&j| dy[j]) { self.touch.push(q); for j in q { if dy[j] { self.l.flag[j] = true } } } } } }
        self.fl = self.bx.iter().cloned().filter(|&j| self.l.flag[j]).collect();
        let c: Vec<usize> = self.touch.iter().map(|q| q.iter().filter(|&&j| dy[j]).count()).collect(); assert!(c.iter().all(|&e| e == c[0])); self.div = c[0] as f64;
    }
    /// The same G with each dynamic link replaced by its mean given its neighbours. It has the same conditional expectations and less noise.
    /// Only right if all links that carry G are being updated.
    fn gm(&self) -> f64 { let mut t = 0.; for &l in &self.fl { let l0 = &self.l; let a = l0.stap(l/4, l%4, |i| l0.u[i]); let b = l0.stap(l/4, l%4, |i| if l0.isy[i] { l0.alt[i] } else { l0.u[i] });
        let mut v = scale(a, 1.-l0.t); add(&mut v, scale(b, l0.t)); let k = norm(v).max(1e-12); let m = ratio(if l0.u1 { 1. } else { 2. }, self.beta*k)/k;
        let dv = [b[0]-a[0], b[1]-a[1], b[2]-a[2], b[3]-a[3]]; t += m*(0..4).map(|i| v[i]*dv[i]).sum::<f64>() } self.beta*t/self.div }
    /// G = log of the density ratio V : U, up to a constant.
    fn g(&self) -> f64 { self.beta*self.touch.iter().map(|q| self.l.p(q, true)-self.l.p(q, false)).sum::<f64>() }
    /// Average of G over m units on the links ls.
    fn inner(&mut self, ls: &[usize], burn: usize, m: usize, r: &mut Rng) -> f64 { for _ in 0..burn { self.l.unit(ls, self.beta, 3, r) }
        let s: std::collections::HashSet<usize> = ls.iter().cloned().collect(); let full = self.fl.iter().all(|l| s.contains(l));
        let mut t = 0.; for _ in 0..m { self.l.unit(ls, self.beta, 3, r); t += if full { self.gm() } else { self.g() } } t/m as f64 }
}
fn cov(a: &[f64], b: &[f64]) -> f64 { let n = a.len() as f64; let (x, y) = (a.iter().sum::<f64>()/n, b.iter().sum::<f64>()/n); a.iter().zip(b).map(|(p, q)| (p-x)*(q-y)).sum::<f64>()/(n-1.) }
/// TV of two laws with densities exp(+-f/2), normalised, against the midpoint law.
fn tv(f: &[f64]) -> f64 { let n = f.len() as f64; let m = f.iter().sum::<f64>()/n; let p: Vec<f64> = f.iter().map(|x| ((x-m)/2.).exp()).collect();
    let q: Vec<f64> = p.iter().map(|x| 1./x).collect(); let (a, b) = (p.iter().sum::<f64>()/n, q.iter().sum::<f64>()/n); p.iter().zip(&q).map(|(x, y)| (x/a-y/b).abs()).sum::<f64>()/n/2. }

fn main() {
    let v: Vec<String> = std::env::args().collect();
    let a = Args(v[2..].iter().map(|x| { let (k, w) = x.split_once('=').unwrap(); (k.into(), w.into()) }).collect());
    let mut r = Rng::new(a.n("seed", 1) as u64);
    match v[1].as_str() {
        "plaq" => { let mut l = Lat::new(a.n("L", 8), a.s("group", "su2") == "u1"); let b = a.f("beta", 2.3); let all: Vec<usize> = (0..4*l.v).collect();
            for _ in 0..100 { l.unit(&all, b, 3, &mut r) } let mut bs = vec![]; for _ in 0..10 { let mut t = 0.; for _ in 0..20 { l.unit(&all, b, 3, &mut r); t += l.plaq()/20. } bs.push(t) }
            let (m, e) = stat(&bs); println!("plaq,{},{},{:.5},{:.5}", a.s("group", "su2"), b, m, e); }
        "tv" => run_tv(&a, &mut r), "jcheck" => jcheck(&a, &mut r), "mid" => mid(&a, &mut r), "couple" => couple(&a, &mut r), _ => panic!("mode") }
}

/// Main measurement. One line per pair and q: variance of E[G | cells farther than q], by two inner averages; TV with inner noise.
fn run_tv(a: &Args, r: &mut Rng) {
    let qs: Vec<usize> = a.s("qs", "0,1,2,3,5,8,12").split(',').map(|x| x.parse().unwrap()).collect(); let qm = *qs.last().unwrap();
    let mut s = Setup::new(a, r); let (kk, m) = (a.n("K", 60), a.n("m", 12)); let t0 = std::time::Instant::now(); let lim = a.f("secs", 1e9);
    for i in 0..a.n("pairs", 10) { if t0.elapsed().as_secs_f64() > lim { break }
        s.pair(i, a.n("gap", 15), qm, r); s.l.t = 0.5;
        let regs: Vec<Vec<usize>> = qs.iter().map(|&q| s.region(q)).collect(); let bx = s.bx.clone(); let near = regs.last().unwrap().clone();
        for _ in 0..15 { s.l.unit(&bx, s.beta, 3, r); s.l.unit(&near, s.beta, 3, r) }
        let mut f = vec![[vec![], vec![]]; qs.len()];
        for _ in 0..kk { s.l.unit(&bx, s.beta, 3, r); for _ in 0..2 { s.l.unit(&near, s.beta, 3, r) }
            for (j, reg) in regs.iter().enumerate() {
                if qs[j] == 0 { let g = s.g(); f[j][0].push(g); f[j][1].push(g); continue }
                let sv: Vec<Q> = reg.iter().map(|&l| s.l.u[l]).collect();
                for h in 0..2 { let x = s.inner(reg, 4, m, r); f[j][h].push(x) }
                for (z, &l) in reg.iter().enumerate() { s.l.u[l] = sv[z] } } }
        for (j, q) in qs.iter().enumerate() { let [x, y] = &f[j]; let w: Vec<f64> = x.iter().zip(y).map(|(p, q)| (p+q)/2.).collect();
            println!("tv,{},{},{},{},{},{},{},{},{},{:.5},{:.5},{:.5}", a.s("group", "su2"), s.beta, s.d, s.n, s.rough, a.n("seed", 1), i, i%2, q, cov(x, y), (cov(x, x)+cov(y, y))/2., tv(&w)); } }
}

/// Test of the midpoint rule: J = E_V F - E_U F with F by three Gauss points in t, against the variance at the midpoint.
fn jcheck(a: &Args, r: &mut Rng) {
    let mut s = Setup::new(a, r); let kk = a.n("K", 3000); let q = a.n("q", 1);
    for i in 0..a.n("pairs", 4) { s.pair(i, 15, 5, r); let bx = s.bx.clone(); let reg = s.region(q); let mut mean = vec![]; let mut var = (0., 0.);
        for t in [0., 1., 0.5] { s.l.t = t; for _ in 0..30 { s.l.unit(&bx, s.beta, 3, r) } let mut f = [vec![], vec![]];
            for _ in 0..kk { s.l.t = t; s.l.unit(&bx, s.beta, 3, r); s.l.unit(&reg, s.beta, 3, r); let sv = s.l.u.clone();
                if t == 0.5 { for h in 0..2 { let x = s.inner(&reg, 4, 12, r); f[h].push(x) } }
                else { let mut z = 0.; for (p, w) in [(0.5-0.15f64.sqrt(), 5./18.), (0.5, 8./18.), (0.5+0.15f64.sqrt(), 5./18.)] { s.l.t = p; z += w*s.inner(&reg, 4, 6, r) } f[0].push(z) }
                s.l.u = sv; }
            if t == 0.5 { let bl: Vec<f64> = (0..10).map(|b| { let w = b*kk/10..(b+1)*kk/10; cov(&f[0][w.clone()], &f[1][w]) }).collect(); var = stat(&bl) }
            else { let bl: Vec<f64> = f[0].chunks(kk/20).map(|c| c.iter().sum::<f64>()/c.len() as f64).collect(); mean.push(stat(&bl)) } }
        println!("jcheck,{},{},{},{},J={:.4},{:.4},var={:.4},{:.4}", s.beta, s.d, q, i, mean[1].0-mean[0].0, mean[0].1.hypot(mean[1].1), var.0, var.1); }
}
/// Heat bath at the midpoint action against plain Metropolis: mean of G and of the energy of the flagged links.
fn mid(a: &Args, r: &mut Rng) {
    let mut s = Setup::new(a, r); s.pair(0, 5, 3, r); s.l.t = 0.5; let bx = s.bx.clone(); let start = s.l.u.clone(); let mut o = vec![];
    for alg in 0..2 { s.l.u = start.clone(); let mut bl = [vec![], vec![], vec![], vec![]]; let nn = a.n("K", 2000);
        for b in 0..21 { let mut t = [0.; 4]; for _ in 0..nn { if alg == 0 { s.l.unit(&bx, s.beta, 1, r) } else { for _ in 0..4 { for &l in &bx { let v = s.l.staple(l); let w = r.sphere(); let e = 1.2*r.u();
                    let g = mul(if s.l.u1 { let p = 2.*e-1.2; [p.cos(), 0., 0., p.sin()] } else { expv(w.map(|y| y*e)) }, s.l.u[l]); if r.u().ln() < s.beta*(mul(g, v)[0]-mul(s.l.u[l], v)[0]) { s.l.u[l] = g } } } }
                let g = s.g(); t[0] += g/nn as f64; t[1] += g*g/nn as f64; t[3] += s.gm()/nn as f64; t[2] += s.touch.iter().map(|q| s.l.p(q, false)).sum::<f64>()/nn as f64 } if b > 0 { for j in 0..4 { bl[j].push(t[j]) } } }
        o.push(bl.map(|x| stat(&x))); }
    for j in 0..4 { let (x, y) = (o[0][j], o[1][j]); println!("mid,{},{},O{},{:.4},{:.4},{:.4},{:.4},{:.1}", a.s("group", "su2"), s.beta, j, x.0, x.1, y.0, y.1, (x.0-y.0)/x.1.hypot(y.1)); }
}

/// ln(I1(x)/x), up to a constant, tabulated.
struct Tab(Vec<f64>);
impl Tab { fn new(top: f64) -> Tab { let n = (top*500.) as usize+3; Tab((0..n).map(|i| { let x = i as f64/500.; let (mut s, mut t) = (0., 1.); for k in 0..300 { s += t; t *= x*x/4./((k+1) as f64*(k+2) as f64); } f64::ln(s) }).collect()) }
    fn at(&self, x: f64) -> f64 { let y = x*500.; let i = y as usize; let f = y-i as f64; self.0[i]*(1.-f)+self.0[i+1]*f - f*(1.-f)/2.*(self.0[i+2]-2.*self.0[i+1]+self.0[i]) } }
/// Two copies. how: "max" = maximal coupling of each link update; "crn" = common random numbers.
struct Two { a: Lat, b: Lat }
impl Two {
    fn sweep(&mut self, ls: &[usize], beta: f64, crn: bool, tab: &Tab, r: &mut Rng) { for &l in ls {
        let (v, w) = (self.a.staple(l), self.b.staple(l)); let (k, q) = (norm(v), norm(w));
        if v == w { let g = mul(self.a.draw(beta*k, r), scale(dag(v), 1./k)); self.a.u[l] = g; self.b.u[l] = g; continue }
        if crn { let mut c = Rng(r.0); self.b.u[l] = mul(self.b.draw(beta*q, &mut c), scale(dag(w), 1./q)); self.a.u[l] = mul(self.a.draw(beta*k, r), scale(dag(v), 1./k)); for _ in 0..8 { r.next(); } continue }
        let (za, zb) = (tab.at(beta*k), tab.at(beta*q)); let g = mul(self.a.draw(beta*k, r), scale(dag(v), 1./k)); self.a.u[l] = g;
        let ratio = |h: Q| beta*(mul(h, w)[0]-mul(h, v)[0])-zb+za; // ln p_b/p_a
        if r.u().ln() < ratio(g) { self.b.u[l] = g } else { loop { let h = mul(self.b.draw(beta*q, r), scale(dag(w), 1./q)); if r.u().ln() > -ratio(h) { self.b.u[l] = h; break } } }
    } }
    /// Gauge transformation of copy b at each inner site: the one that makes most links equal.
    fn gauge(&mut self, d: usize, n: usize) { for s in 0..self.a.v { let x = self.a.x[s]; if x.iter().any(|&c| c <= d || c >= (n+1)*d) { continue }
        let mut c = vec![]; for k in 0..4 { let l = 4*s+k; c.push(mul(self.a.u[l], dag(self.b.u[l]))); let j = 4*self.a.dn[s][k]+k; c.push(mul(dag(self.a.u[j]), self.b.u[j])); }
        // forward link: g u_b = u_a. backward link: u_b g^-1 = u_a, so g = u_a^-1 u_b.
        let near = |p: Q, q: Q| (0..4).all(|i| (p[i]-q[i]).abs() < 1e-9); let cnt = |g: Q| c.iter().filter(|&&h| near(g, h)).count();
        let mut best = (cnt(ONE), ONE); for &g in &c { let m = cnt(g); if m > best.0 { best = (m, g) } } if best.1 == ONE { continue } let g = scale(best.1, 1./norm(best.1));
        for k in 0..4 { for (l, f) in [(4*s+k, true), (4*self.a.dn[s][k]+k, false)] { let q = if f { mul(g, self.b.u[l]) } else { mul(self.b.u[l], dag(g)) }; self.b.u[l] = if near(q, self.a.u[l]) { self.a.u[l] } else { q }; } }
    } }
}
/// Damage of coupled heat baths. Output: mean number of differing cells, and the fraction by squared distance.
fn couple(a: &Args, r: &mut Rng) {
    let mut s = Setup::new(a, r); let how = a.s("how", "max"); let (gau, crn) = (how.contains('g'), how.contains("crn")); let tab = Tab::new(6.5*s.beta); let (th, me) = (a.n("burn", 200), a.n("meas", 200));
    for i in 0..a.n("pairs", 6) { s.pair(i, 15, 5, r); let mut b = Lat::new(s.l.m, false); b.u = s.l.u.clone(); for l in 0..4*b.v { if s.l.isy[l] { b.u[l] = s.l.alt[l] } }
        let mut c = Lat::new(s.l.m, false); c.u = s.l.u.clone(); let mut two = Two { a: c, b }; let bx = s.bx.clone();
        if a.s("from", "equal") == "apart" { for &l in &bx { two.b.u[l] = r.haar() } }
        let nc = bx.len()/(4*s.d.pow(4)); let mut near = 0.; let mut o = vec![]; let mut dist = 0.; let mut en = [0.; 2]; let cid = |x: [usize; 4]| x.iter().fold(0, |t, &c| t*(s.n+2)+c);
        for z in 0..th+me { two.sweep(&bx, s.beta, crn, &tab, r); if gau { two.gauge(s.d, s.n) } if z < th { continue } if z%5 > 0 { continue }
            for l in &bx { let mut e = 0.; for k in 0..4 { e += (two.a.u[*l][k]-two.b.u[*l][k]).powi(2) } dist += e/(bx.len()*me/5) as f64 }
            for q in &s.touch { en[0] += two.a.p(q, false)*5./me as f64; en[1] += two.b.p(q, false)*5./me as f64 }
            let keep = if crn { let k = (two.a.u.clone(), two.b.u.clone()); two.sweep(&bx, s.beta, false, &tab, r); if gau { two.gauge(s.d, s.n) } Some(k) } else { None };
            let mut dif = std::collections::HashSet::new(); for &l in &bx { if two.a.u[l] != two.b.u[l] { let c = s.cell(l); if dif.insert(cid(c)) && s.d2(l) == 1 { near += 5./me as f64 } } } o.push(dif.len() as f64);
            if let Some(k) = keep { two.a.u = k.0; two.b.u = k.1 } }
        let h = o.len()/2; println!("couple,{},{},{},{},{},{},{},{:.2},{:.2},{},{:.3},{:.5},{:.3},{:.3}", s.beta, s.d, s.n, how, a.s("from", "equal"), a.n("seed", 1), i, stat(&o[..h]).0, stat(&o[h..]).0, nc, near, dist, en[0], en[1]);
        if a.n("single", 0) == 1 { // each copy alone, by the ordinary heat bath
            for w in 0..2 { let mut l = Lat::new(s.l.m, false); l.u = if w == 0 { two.a.u.clone() } else { two.b.u.clone() }; let mut e = vec![]; for _ in 0..20 { let mut t = 0.; for _ in 0..me/20 { l.unit(&bx, s.beta, 1, r); for q in &s.touch { t += l.p(q, false)*20./me as f64 } } e.push(t) } let (m, er) = stat(&e); println!("single,{},{:.3},{:.3}", w, m, er) } }
    }
}
