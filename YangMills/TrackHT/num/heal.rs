// Track HT. SU(2) lattice gauge theory on a torus of extent m; the box is dynamic, a shell of cells is fixed.
// Weight exp(beta * sum_p (1/2) Re tr U_p). A link belongs to the cell of its base site.
// Build: rustc --edition 2021 -O -C target-cpu=native -o /tmp/ym-heal/heal heal.rs
// Quaternion q = (a0,a1,a2,a3) stands for a0 + i a.sigma.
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
fn axis(a: usize, phi: f64) -> Q { let mut v = [0.; 3]; v[a-1] = phi; expv(v) }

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

struct Lat { m: usize, v: usize, u: Vec<Q>, dy: Vec<bool>, up: Vec<[usize; 4]>, dn: Vec<[usize; 4]>, x: Vec<[usize; 4]> }
impl Lat {
    fn new(m: usize) -> Lat {
        let v = m*m*m*m; let (mut up, mut dn, mut xs) = (vec![[0; 4]; v], vec![[0; 4]; v], vec![[0; 4]; v]);
        let w = [m*m*m, m*m, m, 1];
        for s in 0..v { for k in 0..4 { let c = s/w[k]%m; xs[s][k] = c; up[s][k] = s - c*w[k] + (c+1)%m*w[k]; dn[s][k] = s - c*w[k] + (c+m-1)%m*w[k]; } }
        Lat { m, v, u: vec![ONE; 4*v], dy: vec![true; 4*v], up, dn, x: xs }
    }
    fn site(&self, x: [usize; 4]) -> usize { ((x[0]*self.m+x[1])*self.m+x[2])*self.m+x[3] }
    /// V with sum of plaquettes through the link = tr(U V)/2
    #[inline]
    fn staple(&self, s: usize, k: usize) -> Q {
        let mut r = [0.; 4]; let u = &self.u; let sk = self.up[s][k];
        for n in 0..4 { if n != k {
            let a = u[4*sk+n]; let b = u[4*self.up[s][n]+k]; let c = u[4*s+n];
            add(&mut r, mul(a, dag(mul(c, b))));
            let d = self.dn[s][n]; let a = u[4*self.dn[sk][n]+n]; let b = u[4*d+k]; let c = u[4*d+n];
            add(&mut r, mul(dag(mul(b, a)), c));
        } } r
    }
    fn heat(&mut self, l: usize, beta: f64, r: &mut Rng) {
        let v = self.staple(l/4, l%4); let k = norm(v); let a = r.a0(beta*k); let n = r.sphere(); let t = (1.-a*a).max(0.).sqrt();
        let g = [a, t*n[0], t*n[1], t*n[2]];
        self.u[l] = if k < 1e-12 { r.haar() } else { mul(g, scale(dag(v), 1./k)) };
    }
    fn over(&mut self, l: usize) {
        let v = self.staple(l/4, l%4); let k = norm(v); if k < 1e-12 { return }
        let w = scale(dag(v), 1./k); let q = mul(mul(w, dag(self.u[l])), w); self.u[l] = scale(q, 1./norm(q));
    }
    fn unit(&mut self, beta: f64, nor: usize, r: &mut Rng) {
        for l in 0..4*self.v { if self.dy[l] { self.heat(l, beta, r) } }
        for _ in 0..nor { for l in 0..4*self.v { if self.dy[l] { self.over(l) } } }
    }
    fn s(&self, s: usize, k: usize, n: usize) -> f64 { // 1 - tr/2
        1. - mul(mul(self.u[4*s+k], self.u[4*self.up[s][k]+n]), dag(mul(self.u[4*s+n], self.u[4*self.up[s][n]+k])))[0]
    }
    fn plaq(&self) -> f64 { let mut t = 0.; for s in 0..self.v { for k in 0..4 { for n in k+1..4 { t += 1.-self.s(s, k, n) } } } t/(6*self.v) as f64 }
    /// Links of the box: base site with every coordinate >= d. The rest is the shell.
    fn freeze(&mut self, d: usize) { for l in 0..4*self.v { self.dy[l] = self.x[l/4].iter().all(|&c| c >= d) } }
    fn flow(&self, steps: usize, rho: f64) -> Lat {
        let mut l = Lat { m: self.m, v: self.v, u: self.u.clone(), dy: vec![], up: self.up.clone(), dn: self.dn.clone(), x: self.x.clone() };
        for _ in 0..steps { let mut nu = l.u.clone();
            for s in 0..l.v { for k in 0..4 { let p = mul(l.u[4*s+k], l.staple(s, k));
                let q = mul(expv([-rho*p[1], -rho*p[2], -rho*p[3]]), l.u[4*s+k]); nu[4*s+k] = scale(q, 1./norm(q)); } }
            l.u = nu; } l
    }
    /// Per cell: [beta sum s, beta sum (s-1/2)_+]. part: 0 = all plaquettes by base site, 1 = those with only fixed links by
    /// base site, 2 = those with a dynamic link, given to the cell of the first dynamic link.
    fn cells(&self, d: usize, beta: f64, part: u8) -> Vec<[f64; 2]> {
        let c = self.m/d; let mut o = vec![[0.; 2]; c*c*c*c];
        for s in 0..self.v { for k in 0..4 { for n in k+1..4 {
            let mut b = s;
            if part > 0 { let ls = [(s, k), (s, n), (self.up[s][k], n), (self.up[s][n], k)];
                let f = ls.iter().find(|&&(a, j)| self.dy[4*a+j]);
                match (f, part) { (None, 1) => {}, (Some(&(a, _)), 2) => b = a, _ => continue } }
            let x = self.x[b]; let i = ((x[0]/d*c+x[1]/d)*c+x[2]/d)*c+x[3]/d; let e = self.s(s, k, n);
            o[i][0] += beta*e; o[i][1] += beta*(e-0.5).max(0.);
        } } } o
    }
}

struct Args(HashMap<String, String>);
impl Args {
    fn f(&self, k: &str, d: f64) -> f64 { self.0.get(k).map_or(d, |x| x.parse().unwrap()) }
    fn n(&self, k: &str, d: usize) -> usize { self.0.get(k).map_or(d, |x| x.parse().unwrap()) }
    fn s(&self, k: &str, d: &str) -> String { self.0.get(k).cloned().unwrap_or(d.into()) }
}

/// Multiply the links of the pattern on the face layer x_a = pos by -1: links in direction b where x_c is odd (from the box start).
/// Thinned: stripe = x_c mod 4 in {1,2} (half of the columns frustrated), dash = x_c odd and x_b even, sparse = both.
fn pattern(l: &mut Lat, a: usize, pos: usize, d: usize, q: f64, bc: &str, r: &mut Rng) {
    let (c, b) = ((a+1)%4, (a+2)%4);
    let on = |c: usize, b: usize| { let t = bc.contains("stripe") || bc.contains("sparse"); let h = bc.contains("dash") || bc.contains("sparse");
        (if t { c%4 == 1 || c%4 == 2 } else { c%2 == 1 }) && (!h || b%2 == 0) };
    for s in 0..l.v { let x = l.x[s]; if x[a] != pos { continue }
        if (0..4).all(|j| j == a || x[j] >= d) && on(x[c]-d, x[b]-d) && r.u() < q { l.u[4*s+b] = scale(l.u[4*s+b], -1.); } }
}
/// Shell for the boundary type; returns the fill used for the flow roughness of the shell.
fn boundary(l: &mut Lat, bc: &str, d: usize, beta: f64, q: f64, eps: f64, ntherm: usize, r: &mut Rng) {
    let m = l.m;
    if bc.starts_with("thermal") { for _ in 0..ntherm { l.unit(beta, 3, r) } }
    if bc == "abelian" { let k = (m as f64/6.).round(); let th = std::f64::consts::TAU*k/m as f64;
        for s in 0..l.v { let x = l.x[s]; for (a, b) in [(0, 1), (2, 3)] {
            l.u[4*s+b] = axis(3, th*x[a] as f64); if x[a] == m-1 { l.u[4*s+a] = axis(3, -th*(m*x[b]) as f64); } } } }
    l.freeze(d);
    if bc == "haar" { for i in 0..4*l.v { if !l.dy[i] { l.u[i] = r.haar() } } }
    if bc.contains("face") { pattern(l, 0, d-1, d, q, bc, r) }
    if bc.contains("all") { for a in 0..4 { pattern(l, a, d-1, d, q, bc, r); pattern(l, a, 0, d, q, bc, r) } }
    if eps > 0. { for i in 0..4*l.v { if !l.dy[i] { let v = r.sphere(); l.u[i] = mul(expv([eps*v[0], eps*v[1], eps*v[2]]), l.u[i]); } } }
}
fn start(l: &mut Lat, kind: &str, r: &mut Rng) { for i in 0..4*l.v { if l.dy[i] { l.u[i] = if kind == "hot" { r.haar() } else { ONE } } } }

fn main() {
    let v: Vec<String> = std::env::args().collect();
    let a = Args(v[2..].iter().map(|x| { let (k, w) = x.split_once('=').unwrap(); (k.into(), w.into()) }).collect());
    let mut r = Rng::new(a.n("seed", 1) as u64);
    match v[1].as_str() {
        "plaq" => { let mut l = Lat::new(a.n("L", 8)); let b = a.f("beta", 2.3); start(&mut l, &a.s("start", "hot"), &mut r);
            for _ in 0..a.n("therm", 200) { l.unit(b, 3, &mut r) } let nb = 10; let n = a.n("meas", 400)/nb; let mut bs = vec![];
            for _ in 0..nb { let mut t = 0.; for _ in 0..n { l.unit(b, 3, &mut r); t += l.plaq() } bs.push(t/n as f64) }
            let (m, e) = stat(&bs); println!("plaq,{},{},{:.5},{:.5}", b, l.m, m, e); }
        "check" => check(&mut r),
        "resp" => resp(&a, &mut r),
        "heal" => heal(&a, &mut r),
        "cells" => { // cell roughness in a periodic equilibrium lattice
            let (b, d, m) = (a.f("beta", 20.), a.n("D", 2), a.n("M", 12)); let mut l = Lat::new(m); start(&mut l, "cold", &mut r);
            for _ in 0..a.n("therm", 200) { l.unit(b, 3, &mut r) } let st = (10*d*d+2)/4; let mut o: [Vec<f64>; 3] = Default::default();
            for _ in 0..a.n("meas", 20) { for _ in 0..5 { l.unit(b, 3, &mut r) }
                for c in l.cells(d, b, 0) { o[0].push(c[0]); o[2].push(c[1]) } for c in l.flow(st, 0.1).cells(d, b, 0) { o[1].push(c[0]) } }
            for (i, x) in o.iter_mut().enumerate() { x.sort_by(f64::total_cmp); let n = x.len(); let q = |p: f64| x[(p*(n-1) as f64) as usize];
                println!("cells,{},{},{},R{},{:.3},{:.3},{:.3},{:.3},{:.3}", b, d, m, i+1, x.iter().sum::<f64>()/n as f64, q(0.01), q(0.5), q(0.99), x[n-1]); } }
        _ => panic!("mode"),
    }
}
fn stat(x: &[f64]) -> (f64, f64) { let n = x.len() as f64; let m = x.iter().sum::<f64>()/n; (m, (x.iter().map(|y| (y-m)*(y-m)).sum::<f64>()/(n-1.)/n).sqrt()) }

/// Response across the layer behind the lower 0-face to a pin on the face.
fn resp(a: &Args, r: &mut Rng) {
    let (b, n, d) = (a.f("beta", 20.), a.n("L", 8), 2); let mut l = Lat::new(n+d);
    let (s, off, ax, phi) = (a.n("s", 2), a.n("off", 0), a.n("axis", 1), a.f("phi", std::f64::consts::FRAC_PI_2));
    let (bc, q, eps) = (a.s("bc", "face"), a.f("q", 1.), a.f("eps", 0.));
    let mut rb = Rng::new(a.n("bseed", 1) as u64 + 777); boundary(&mut l, &bc, d, b, q, eps, 150, &mut rb);
    let rough = |l: &Lat| { let c = l.m/d; let v = l.cells(d, b, 1); let mut o = [0f64; 4]; // mean and max over the cells of the face
        for i in 0..v.len() { let x = [i/(c*c*c), i/(c*c)%c, i/c%c, i%c]; if x[0] == 0 && x[1..].iter().all(|&y| y > 0) {
            for j in 0..2 { o[2*j] += v[i][j]/((c-1).pow(3) as f64); o[2*j+1] = o[2*j+1].max(v[i][j]); } } } o };
    let h0 = rough(&l);
    let f = l.site([d-1, 0, 0, 0]);
    for s0 in f..f+l.m.pow(3) { let x = l.x[s0]; if (1..4).all(|k| x[k] >= d+off && x[k] < d+off+s) { for k in 1..4 { l.u[4*s0+k] = mul(axis(ax, phi), l.u[4*s0+k]) } } }
    let h1 = rough(&l);
    start(&mut l, &a.s("start", "cold"), r);
    let nor = a.n("nor", 4); for _ in 0..a.n("therm", 200) { l.unit(b, nor, r) }
    let nm = a.n("meas", 600); let mut p = [0.; 3]; let mut qd = [0.; 3]; let mut qi = [[0.; 3]; 3]; let mut ord = 0.;
    for _ in 0..nm { l.unit(b, nor, r); let mut t = [0.; 3]; let mut lay = [[0.; 3]; 3]; let mut tl = 0.;
        for s0 in 0..l.v { let x = l.x[s0]; if x[0] != d || x[1..].iter().any(|&y| y < d) { continue }
            let near = (1..4).all(|k| x[k] >= n+d-2);
            for k in 1..4 { let u = l.u[4*s0+k]; let w = [u[1], u[2], u[3]];
                for i in 0..3 { for j in 0..3 { lay[i][j] += w[i]*w[j] } tl += w[i]*w[i]; if near { t[i] += w[i]*w[i]; qi[k-1][i] += w[i]*w[i]/8./nm as f64 } } } }
        let i = (0..3).max_by(|&i, &j| t[i].total_cmp(&t[j])).unwrap(); p[i] += 1./nm as f64;
        let tt = t[0]+t[1]+t[2]; for i in 0..3 { qd[i] += t[i]/tt/nm as f64 }
        // order parameter: trace of the square of the traceless normalised layer tensor
        let mut o = 0.; for i in 0..3 { for j in 0..3 { let z = lay[i][j]/tl - if i == j { 1./3. } else { 0. }; o += z*z } } ord += o.sqrt()/nm as f64;
    }
    print!("resp,{},{},{},{},{},{},{:.3},{},{},{},{},{}", b, n, s, off, ax, bc, phi, q, eps, a.s("start", "cold"), a.n("bseed", 1), a.n("seed", 1));
    print!(",{:.4}", p[ax-1]); for x in p.iter().chain(&qd) { print!(",{:.4}", x) } print!(",{:.4}", ord);
    for x in h0.iter().chain(&h1) { print!(",{:.1}", x) } for k in qi { for x in k { print!(",{:.3}", x) } } println!();
}

/// Mean roughness of the cells of the box against the distance from the lower 0-face (f) and from the nearest face (n).
fn heal(a: &Args, r: &mut Rng) {
    let (b, d, nc) = (a.f("beta", 2.3), a.n("D", 2), a.n("Nc", 5)); let c = nc+1; let bc = a.s("bc", "trivial");
    let mut l = Lat::new(c*d); let st = (10*d*d+2)/4; // flow time about (D/2)^2, step 0.1
    boundary(&mut l, &bc, d, b, a.f("q", 1.), a.f("eps", 0.), a.n("btherm", 150), r);
    let pos = |i: usize| [i/(c*c*c), i/(c*c)%c, i/c%c, i%c]; let nn = c.pow(4);
    let sh = l.cells(d, b, 1); let fl = l.flow(st, 0.1).cells(d, b, 0); let mut h = [0.; 3];
    for i in 0..nn { let x = pos(i); if x[0] == 0 && x[1..].iter().all(|&y| y > 0) { let w = 1./(nc.pow(3)) as f64; h[0] += w*sh[i][0]; h[1] += w*fl[i][0]; h[2] += w*sh[i][1]; } }
    let tag = format!("{},{},{},{},{},{},{}", b, d, nc, bc, a.f("q", 1.), a.s("start", "cold"), a.n("seed", 1));
    println!("shell,{},{:.4},{:.4},{:.4}", tag, h[0], h[1], h[2]);
    start(&mut l, &a.s("start", "cold"), r); for _ in 0..a.n("therm", 100) { l.unit(b, 3, r) }
    let nm = a.n("meas", 10); let gap = a.n("gap", 5); let mut pf = vec![[0.; 3]; nc]; let mut pn = vec![[0.; 3]; nc]; let (mut cf, mut cn) = (vec![0.; nc], vec![0.; nc]); let mut all = [0.; 3];
    for _ in 0..nm { for _ in 0..gap { l.unit(b, 3, r) } let e = l.cells(d, b, 2); let g = l.flow(st, 0.1).cells(d, b, 0);
        for i in 0..nn { let x = pos(i); if x.iter().any(|&y| y == 0) { continue }
            let f = x[0]-1; let m = x.iter().map(|&y| (y-1).min(nc-y)).min().unwrap(); let w = [e[i][0], g[i][0], e[i][1]];
            cf[f] += 1.; cn[m] += 1.; for j in 0..3 { pf[f][j] += w[j]; pn[m][j] += w[j]; all[j] += w[j]/(nm*nc.pow(4)) as f64 } } }
    println!("box,{},{:.4},{:.4},{:.4}", tag, all[0], all[1], all[2]);
    for i in 0..nc { println!("f{},{},{:.4},{:.4},{:.4}", i, tag, pf[i][0]/cf[i], pf[i][1]/cf[i], pf[i][2]/cf[i]); }
    for i in 0..(nc+1)/2 { println!("n{},{},{:.4},{:.4},{:.4}", i, tag, pn[i][0]/cn[i], pn[i][1]/cn[i], pn[i][2]/cn[i]); }
}

fn bessel(n: i32, x: f64) -> f64 { let mut t = 1.; for i in 1..=n { t *= x/2./i as f64 } let mut s = 0.; for k in 0..400 { s += t; t *= x*x/4./((k+1) as f64*(k+1+n) as f64) } s }
fn check(r: &mut Rng) {
    for x in [0.3, 1.5, 2.5, 10., 60., 200.] { let v: Vec<f64> = (0..400000).map(|_| r.a0(x)).collect(); let (m, e) = stat(&v);
        let ex = bessel(2, x)/bessel(1, x); println!("a0,{},{:.6},{:.6},{:.6},{:.1}", x, m, e, ex, (m-ex)/e); }
    // energy is unchanged by overrelaxation
    let mut l = Lat::new(4); start(&mut l, "hot", r); let p = l.plaq(); for i in 0..4*l.v { l.over(i) } println!("over,{:.2e}", l.plaq()-p);
    for (b, bc) in [(2.3, "face"), (6., "face"), (2.3, "haar")] {
        // fixed boundary, box of side 2: heat bath and overrelaxation against plain Metropolis
        let mk = |r: &mut Rng| { let mut l = Lat::new(4); boundary(&mut l, bc, 2, b, 1., 0., 0, &mut Rng::new(5)); start(&mut l, "hot", r); l };
        let obs = |l: &Lat| { let c = l.cells(2, b, 2); let mut p2 = 0.; for i in 0..4*l.v { if l.dy[i] && l.x[i/4][0] == 2 { p2 += l.u[i][1].powi(2) } } [c[15][0], c[15][1], p2] };
        let mut res = vec![];
        for alg in 0..2 { let mut l = mk(r); let ls: Vec<usize> = (0..4*l.v).filter(|&i| l.dy[i]).collect(); let w = if b > 4. { 0.7 } else { 1.2 };
            let mut bl: [Vec<f64>; 3] = Default::default(); let n = 4000;
            for k in 0..41 { let mut t = [0.; 3]; for _ in 0..n { if alg == 0 { l.unit(b, 1, r) } else { for _ in 0..4 { for &i in &ls {
                    let v = l.staple(i/4, i%4); let s = r.sphere(); let g = mul(expv(s.map(|y| y*w*r.u())), l.u[i]);
                    if r.u().ln() < b*(mul(g, v)[0]-mul(l.u[i], v)[0]) { l.u[i] = g } } } }
                let o = obs(&l); for j in 0..3 { t[j] += o[j]/n as f64 } } if k > 0 { for j in 0..3 { bl[j].push(t[j]) } } }
            res.push(bl.map(|x| stat(&x))); }
        for j in 0..3 { let (x, y) = (res[0][j], res[1][j]); println!("metro,{},{},O{},{:.4},{:.4},{:.4},{:.4},{:.1}", b, bc, j, x.0, x.1, y.0, y.1, (x.0-y.0)/x.1.hypot(y.1)); }
        // reversibility: updates of random links in stationarity, E[f(U)g(U') - g(U)f(U')] = 0
        let mut l = mk(r); let ls: Vec<usize> = (0..4*l.v).filter(|&i| l.dy[i]).collect(); for _ in 0..500 { l.unit(b, 1, r) }
        let mut bl: [Vec<f64>; 3] = Default::default(); let mut o = obs(&l); for _ in 0..40 { let mut t = [0.; 3]; let n = 20000;
            for _ in 0..n { for _ in 0..8 { let i = ls[(r.u()*ls.len() as f64) as usize]; if r.u() < 0.5 { l.heat(i, b, r) } else { l.over(i) } }
                let p = obs(&l); for (z, (i, j)) in [(0, 1), (0, 2), (1, 2)].into_iter().enumerate() { t[z] += (o[i]*p[j]-o[j]*p[i])/n as f64
; let f = |x: f64| x*x; if z == 0 { t[0] += (f(o[0])*p[0]-o[0]*f(p[0]))/n as f64 } } o = p }
            for z in 0..3 { bl[z].push(t[z]) } }
        for z in 0..3 { let (m, e) = stat(&bl[z]); println!("revers,{},{},C{},{:.5},{:.5},{:.1}", b, bc, z, m, e, m/e); }
    }
}
