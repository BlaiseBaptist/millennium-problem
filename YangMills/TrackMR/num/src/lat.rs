// Quaternions, random numbers, loops and the force basis on the CPU.
use std::collections::BTreeMap;
pub type V4 = [f64; 4]; pub type F4 = [f32; 4];
#[inline(always)] pub fn mul(a: V4, b: V4) -> V4 { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]-(a[2]*b[3]-a[3]*b[2]), a[0]*b[2]+a[2]*b[0]-(a[3]*b[1]-a[1]*b[3]), a[0]*b[3]+a[3]*b[0]-(a[1]*b[2]-a[2]*b[1])] }
#[inline(always)] pub fn dag(a: V4) -> V4 { [a[0], -a[1], -a[2], -a[3]] }
#[inline(always)] pub fn dot(a: V4, b: V4) -> f64 { a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3] }
#[inline(always)] pub fn sc(a: V4, s: f64) -> V4 { [a[0]*s, a[1]*s, a[2]*s, a[3]*s] }
#[inline(always)] pub fn addto(a: &mut V4, b: V4, s: f64) { for i in 0..4 { a[i] += s*b[i] } }
pub fn unit(a: V4) -> V4 { sc(a, 1./dot(a, a).sqrt()) }
pub fn f4(a: V4) -> F4 { [a[0] as f32, a[1] as f32, a[2] as f32, a[3] as f32] }
pub fn v4(a: F4) -> V4 { [a[0] as f64, a[1] as f64, a[2] as f64, a[3] as f64] }
pub struct Rng([u64; 4]);
impl Rng {
    pub fn new(seed: u64) -> Rng { let mut z = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x51ab; let mut s = [0; 4];
        for x in s.iter_mut() { z = z.wrapping_add(0x9E3779B97F4A7C15); let mut y = z; y = (y^(y>>30)).wrapping_mul(0xBF58476D1CE4E5B9); y = (y^(y>>27)).wrapping_mul(0x94D049BB133111EB); *x = y^(y>>31); } Rng(s) }
    fn next(&mut self) -> u64 { let s = &mut self.0; let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]); let t = s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=s[3].rotate_left(45); r }
    pub fn u(&mut self) -> f64 { ((self.next()>>11) as f64 + 0.5)/(1u64<<53) as f64 }
    pub fn gauss(&mut self) -> f64 { (-2.*self.u().ln()).sqrt()*(std::f64::consts::TAU*self.u()).cos() }
    pub fn haar(&mut self, u1: bool) -> V4 { if u1 { let t = std::f64::consts::TAU*self.u(); return [t.cos(), 0., 0., t.sin()] } unit([self.gauss(), self.gauss(), self.gauss(), self.gauss()]) }
    /// exp(i e.sigma), e Gaussian with standard deviation s in each direction
    pub fn near(&mut self, s: f64, u1: bool) -> V4 { let e = if u1 { [0., 0., s*self.gauss()] } else { [s*self.gauss(), s*self.gauss(), s*self.gauss()] };
        let t = (e[0]*e[0]+e[1]*e[1]+e[2]*e[2]).sqrt(); let f = if t < 1e-9 { 1. } else { t.sin()/t }; [t.cos(), f*e[0], f*e[1], f*e[2]] }
}
/// log of the integral over the group of exp(k u0)
pub fn lnn(k: f64, u1: bool) -> f64 { let x = k*k/4.; let (mut t, mut s, mut n) = (1f64, 1f64, 1.); loop { t *= x/(n*(n + if u1 {0.} else {1.})); s += t; if t < 1e-17*s { return s.ln() } n += 1.; } }

pub struct Geo { pub l: usize, pub v: usize }
impl Geo {
    pub fn new(l: usize) -> Geo { Geo { l, v: l*l*l*l } }
    pub fn x(&self, s: usize) -> [usize; 4] { let l = self.l; [s%l, s/l%l, s/l/l%l, s/l/l/l] }
    pub fn i(&self, x: [usize; 4]) -> usize { x[0]+self.l*(x[1]+self.l*(x[2]+self.l*x[3])) }
    pub fn up(&self, s: usize, d: usize) -> usize { let w = self.l.pow(d as u32); let c = s/w%self.l; if c+1 == self.l { s-c*w } else { s+w } }
    pub fn dn(&self, s: usize, d: usize) -> usize { let w = self.l.pow(d as u32); let c = s/w%self.l; if c == 0 { s+(self.l-1)*w } else { s-w } }
    /// neighbour table: nb[8*s+k], k<4 forward, k>=4 backward
    pub fn nb(&self) -> Vec<u32> { let mut n = vec![0; 8*self.v]; for s in 0..self.v { for d in 0..4 { n[8*s+d] = self.up(s, d) as u32; n[8*s+d+4] = self.dn(s, d) as u32; } } n }
}

/// All closed walks of length n that use no link twice. Steps 0..3 forward, 4..7 backward.
pub fn walks(n: usize) -> Vec<Vec<u8>> {
    fn rec(n: usize, p: [i32; 4], w: &mut Vec<u8>, seen: &mut Vec<([i32; 4], u8)>, out: &mut Vec<Vec<u8>>) {
        if w.len() == n { if p == [0; 4] { out.push(w.clone()) } return }
        if p.iter().map(|a| a.unsigned_abs() as usize).sum::<usize>() > n-w.len() { return }
        for s in 0..8u8 { let d = (s&3) as usize; let mut q = p; let link; if s < 4 { link = (p, d as u8); q[d] += 1 } else { q[d] -= 1; link = (q, d as u8) }
            if seen.contains(&link) { continue } seen.push(link); w.push(s); rec(n, q, w, seen, out); w.pop(); seen.pop(); } }
    let mut out = vec![]; rec(n, [0; 4], &mut vec![], &mut vec![], &mut out); out }
fn variants(w: &[u8]) -> Vec<Vec<u8>> { let n = w.len(); let r: Vec<u8> = w.iter().rev().map(|s| s^4).collect(); let mut o = vec![];
    for b in [w.to_vec(), r] { for k in 0..n { o.push((0..n).map(|i| b[(i+k)%n]).collect()) } } o }
/// class under rotations and reflections of the lattice, start point and direction of the loop
pub fn canon(w: &[u8]) -> Vec<u8> { variants(w).into_iter().map(|b| { let mut map = [255u8; 4]; let mut k = 0; b.iter().map(|&s| { let d = (s&3) as usize; if map[d] == 255 { map[d] = k | (s&4); k += 1 } (map[d]&3) | ((map[d]^s)&4) }).collect::<Vec<u8>>() }).min().unwrap() }
/// one representative of each loop up to translation
pub fn loops(n: usize) -> BTreeMap<Vec<u8>, Vec<Vec<u8>>> { let mut m: BTreeMap<Vec<u8>, Vec<Vec<u8>>> = BTreeMap::new();
    for w in walks(n) { if variants(&w).into_iter().min().unwrap() == w { m.entry(canon(&w)).or_default().push(w) } } m }

/// Basis of the coarse action: ln P = sum K_a S_a.
pub struct Basis { pub names: Vec<String>, tree: Vec<Node>, roots: [usize; 4], pub nl: usize }
#[derive(Default, Clone)] struct Node { step: u8, kids: Vec<usize>, class: Option<usize> }
impl Basis {
    pub fn new(maxlen: usize) -> Basis {
        let mut names = vec![]; let mut idx: BTreeMap<Vec<u8>, usize> = BTreeMap::new(); let mut tree = vec![Node::default(); 4]; for d in 0..4 { tree[d].step = d as u8 }
        for n in [4, 6, 8] { if n > maxlen { break } let ws = walks(n);
            for w in &ws { let c = canon(w); if !idx.contains_key(&c) { idx.insert(c.clone(), names.len()); names.push(format!("L{}:{}", n, c.iter().map(|s| char::from(if s&4 == 0 { b"xyzt"[*s as usize] } else { b"XYZT"[(s&3) as usize] })).collect::<String>())); } }
            for w in ws { if w[0] < 4 { let mut n = w[0] as usize; for &s in &w[1..] { let f = tree[n].kids.iter().copied().find(|&k| tree[k].step == s); n = match f { Some(k) => k, None => { tree.push(Node { step: s, ..Default::default() }); let k = tree.len()-1; tree[n].kids.push(k); k } } } tree[n].class = Some(idx[&canon(&w)]); } } }
        let nl = names.len();
        for s in ["P^2", "P^3", "P^4", "PP coplanar", "PP bent", "PP cube", "R^2 (6-loops)"] { names.push(s.into()) }
        Basis { names, tree, roots: [0, 1, 2, 3], nl } }
    pub fn n(&self) -> usize { self.names.len() }
    /// staples of one link: calls f(class, length, R+) for each loop V R through it
    pub fn staples(&self, v: &[V4], nb: &[u32], s: usize, mu: usize, f: &mut impl FnMut(usize, usize, V4)) {
        fn go(b: &Basis, n: usize, x: usize, r: V4, depth: usize, v: &[V4], nb: &[u32], f: &mut impl FnMut(usize, usize, V4)) {
            if let Some(c) = b.tree[n].class { f(c, depth, dag(r)) }
            for &k in &b.tree[n].kids { let st = b.tree[k].step as usize; let y = nb[8*x+st] as usize; let u = if st < 4 { v[4*x+st] } else { dag(v[4*y+st-4]) }; go(b, k, y, mul(r, u), depth+1, v, nb, f) } }
        go(self, self.roots[mu], nb[8*s+mu] as usize, [1., 0., 0., 0.], 1, v, nb, f) }
    /// degree of S_a in the links
    pub fn deg(&self, a: usize) -> f64 { if a >= self.nl+7 { 0. } else if a < self.nl { self.names[a][1..2].parse().unwrap() } else { [8., 12., 16., 8., 8., 8., 12.][a-self.nl] } }
    /// traces (1/2)tr of all plaquettes, index 6*s + pair
    pub fn plaq(v: &[V4], nb: &[u32]) -> Vec<f64> { let n = v.len()/4; let mut t = vec![0.; 6*n];
        for s in 0..n { let mut k = 0; for a in 0..4 { for b in a+1..4 { let (x, y) = (nb[8*s+a] as usize, nb[8*s+b] as usize); t[6*s+k] = dot(mul(v[4*s+a], v[4*x+b]), mul(v[4*s+b], v[4*y+a])); k += 1 } } } t }
    /// gradient of each S_a with respect to V (as a vector in R^4)
    pub fn grad(&self, v: &[V4], nb: &[u32], pl: &[f64], s: usize, mu: usize, g: &mut [V4]) {
        for x in g.iter_mut() { *x = [0.; 4] } let nl = self.nl; let v0 = v[4*s+mu];
        self.staples(v, nb, s, mu, &mut |c, len, r| { addto(&mut g[c], r, 1.); if len == 4 { let t = dot(v0, r); addto(&mut g[nl], r, 2.*t); addto(&mut g[nl+1], r, 3.*t*t); addto(&mut g[nl+2], r, 4.*t*t*t); }
            if len == 6 { addto(&mut g[nl+6], r, 2.*dot(v0, r)) } });
        let pi = |a: usize, b: usize| [[9, 0, 1, 2], [0, 9, 3, 4], [1, 3, 9, 5], [2, 4, 5, 9usize]][a][b];
        for nu in 0..4 { if nu != mu { for back in [false, true] {
            let c = if back { nb[8*s+4+nu] as usize } else { s }; let (cm, cn) = (nb[8*c+mu] as usize, nb[8*c+nu] as usize);
            let r = if back { let z = nb[8*c+mu] as usize; mul(mul(dag(v[4*c+nu]), v[4*c+mu]), v[4*z+nu]) } else { mul(mul(v[4*s+nu], v[4*cn+mu]), dag(v[4*cm+nu])) };
            let q = pi(mu, nu); let t = |x: usize, p: usize| pl[6*x+p]; let d = |x: usize, k: usize| nb[8*x+4+k] as usize; let up = |x: usize, k: usize| nb[8*x+k] as usize;
            let a = t(cm, q)+t(cn, q)+t(d(c, mu), q)+t(d(c, nu), q); let (mut b, mut e) = (0., 0.);
            for h in 0..4 { if h != mu && h != nu { e += t(up(c, h), q)+t(d(c, h), q);
                let (p, z) = (pi(mu, h), pi(nu, h)); let l = |x: usize, p: usize| t(x, p)+t(d(x, h), p); b += l(c, p)+l(cn, p)+l(c, z)+l(cm, z) } }
            addto(&mut g[nl+3], r, a); addto(&mut g[nl+4], r, b); addto(&mut g[nl+5], r, e); } } } }
}

/// Functions of smeared links: W = (V + rho sum of staples)/norm, `lev` times; S = sum (tr P(W)/2)^pw. Their gradients contain loops of all lengths up to 4*3^lev and products.
pub struct Fat { pub rho: f64, pub lev: usize, pub pw: usize }
pub fn fats() -> Vec<Fat> { let mut o = vec![]; for lev in [1, 2] { for rho in [0.03, 0.1, 0.25, 0.6] { for pw in [1, 2, 3] { o.push(Fat { rho, lev, pw }) } } } o }
impl Fat {
    pub fn name(&self) -> String { format!("fat{}({}) P^{}", self.lev, self.rho, self.pw) }
    fn smear(&self, v: &[V4], nb: &[u32]) -> Vec<V4> { (0..v.len()).map(|i| { let (s, m) = (i/4, i%4); let mut w = v[i]; for n in 0..4 { if n != m {
        let (sn, sm) = (nb[8*s+n] as usize, nb[8*s+m] as usize); addto(&mut w, mul(mul(v[4*s+n], v[4*sn+m]), dag(v[4*sm+n])), self.rho);
        let d = nb[8*s+4+n] as usize; let dm = nb[8*d+m] as usize; addto(&mut w, mul(mul(dag(v[4*d+n]), v[4*d+m]), v[4*dm+n]), self.rho); } } w }).collect() }
    fn chain(&self, v: &[V4], w: &[V4], g: &[V4], nb: &[u32]) -> Vec<V4> { // gradient with respect to V from the one with respect to W/|W|
        let h: Vec<V4> = w.iter().zip(g).map(|(w, g)| { let n = dot(*w, *w).sqrt(); let u = sc(*w, 1./n); let mut h = *g; addto(&mut h, u, -dot(u, *g)); sc(h, 1./n) }).collect(); let mut o = h.clone();
        for i in 0..v.len() { let (s, m) = (i/4, i%4); let r = self.rho; for n in 0..4 { if n != m { let (sn, sm) = (nb[8*s+n] as usize, nb[8*s+m] as usize);
            { let (ia, ib, ic) = (4*s+n, 4*sn+m, 4*sm+n); let (a, b, c) = (v[ia], v[ib], v[ic]); addto(&mut o[ia], mul(mul(h[i], c), dag(b)), r); addto(&mut o[ib], mul(mul(dag(a), h[i]), c), r); addto(&mut o[ic], mul(dag(h[i]), mul(a, b)), r); }
            { let d = nb[8*s+4+n] as usize; let dm = nb[8*d+m] as usize; let (ia, ib, ic) = (4*d+n, 4*d+m, 4*dm+n); let (a, b, c) = (v[ia], v[ib], v[ic]); // a+ b c
              addto(&mut o[ia], mul(mul(b, c), dag(h[i])), r); addto(&mut o[ib], mul(mul(a, h[i]), dag(c)), r); addto(&mut o[ic], mul(mul(dag(b), a), h[i]), r); } } } } o }
    pub fn grad(&self, v: &[V4], nb: &[u32]) -> Vec<V4> { let mut vs = vec![v.to_vec()]; let mut ws = vec![]; for k in 0..self.lev { let w = self.smear(&vs[k], nb); vs.push(w.iter().map(|x| unit(*x)).collect()); ws.push(w) }
        let u = &vs[self.lev]; let mut g = vec![[0.; 4]; v.len()];
        for s in 0..v.len()/4 { for m in 0..4 { for n in 0..4 { if n != m { let (sn, sm) = (nb[8*s+n] as usize, nb[8*s+m] as usize); let r1 = mul(mul(u[4*s+n], u[4*sn+m]), dag(u[4*sm+n])); let d = nb[8*s+4+n] as usize; let dm = nb[8*d+m] as usize; let r2 = mul(mul(dag(u[4*d+n]), u[4*d+m]), u[4*dm+n]);
            for r in [r1, r2] { addto(&mut g[4*s+m], r, self.pw as f64*dot(u[4*s+m], r).powi(self.pw as i32-1)) } } } } }
        for k in (0..self.lev).rev() { g = self.chain(&vs[k], &ws[k], &g, nb) } g }
    pub fn val(&self, v: &[V4], nb: &[u32]) -> f64 { let mut u = v.to_vec(); for _ in 0..self.lev { u = self.smear(&u, nb).into_iter().map(unit).collect() } Basis::plaq(&u, nb).iter().map(|t| t.powi(self.pw as i32)).sum() }
}
