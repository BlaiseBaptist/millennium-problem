// Track RS: Migdal-Kadanoff step inequality in 2D O(n) spin models. No crates: rustc -O -C target-cpu=native rs.rs
// rs orbit n                      table of widths, margins, tuned powers
// rs exact                        exact small-box defects next to the swap Monte Carlo
// rs run jobs out threads         jobs: "D n kappa kind L W nsamp reps seed" or "R n kappa kind N sweeps reps seed"
// kind: base | p2 | p3 (plain step, b) | t<M> | u<M> (tuned step b=2 | b=3 with slack M) | w (cos weight, kappa=beta)
use std::f64::consts::PI;
use std::io::Write;
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};

#[derive(Clone)]
struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64) -> Rng {
        let mut z = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0xD1B54A32D192ED03;
        let mut s = [0u64; 4];
        for x in s.iter_mut() {
            z = z.wrapping_add(0x9E3779B97F4A7C15);
            let mut y = z;
            y = (y ^ (y >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            y = (y ^ (y >> 27)).wrapping_mul(0x94D049BB133111EB);
            *x = y ^ (y >> 31);
        }
        Rng(s)
    }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let s = &mut self.0;
        let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]);
        let t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = s[3].rotate_left(45);
        r
    }
    #[inline(always)]
    fn u(&mut self) -> f64 { (self.next() >> 11) as f64 * (1.0 / (1u64 << 53) as f64) }
    #[inline(always)]
    fn below(&mut self, n: usize) -> usize { ((self.next() >> 32) * n as u64 >> 32) as usize }
}

// ---------- weights ----------
const LM: usize = 70;
struct Harm { n: usize, t: Vec<f64>, w: Vec<f64>, p: Vec<Vec<f64>>, d: Vec<f64> }
fn pvals(n: usize, t: f64) -> Vec<f64> {
    // normalized Gegenbauer, p_l(1)=1: (l+n-2) p_{l+1} = (2l+n-2) t p_l - l p_{l-1}
    let mut p = vec![1.0, t];
    for l in 1..LM {
        let (a, b) = (l as f64, (n - 2) as f64);
        let x = ((2.0 * a + b) * t * p[l] - a * p[l - 1]) / (a + b);
        p.push(x);
    }
    p
}
impl Harm {
    fn new(n: usize) -> Harm {
        let m = 160;
        let (mut t, mut w) = (vec![], vec![]);
        if n == 3 {
            for i in 0..m {
                let mut x = (PI * (i as f64 + 0.75) / (m as f64 + 0.5)).cos();
                let mut dp = 0.0;
                for _ in 0..100 {
                    let (mut a, mut b) = (1.0, x);
                    for l in 1..m { let c = ((2 * l + 1) as f64 * x * b - l as f64 * a) / (l + 1) as f64; a = b; b = c; }
                    dp = m as f64 * (x * b - a) / (x * x - 1.0);
                    let dx = b / dp; x -= dx;
                    if dx.abs() < 1e-15 { break }
                }
                t.push(x); w.push(1.0 / ((1.0 - x * x) * dp * dp));
            }
        } else {
            for i in 0..m { let th = (i as f64 + 0.5) * PI / m as f64; t.push(th.cos()); w.push(th.sin().powi(n as i32 - 2)); }
        }
        let s: f64 = w.iter().sum();
        for x in w.iter_mut() { *x /= s }
        let p = t.iter().map(|&x| pvals(n, x)).collect();
        let d = (0..=LM).map(|l| { let l = l as f64; match n { 2 => if l == 0.0 { 1.0 } else { 2.0 }, 3 => 2.0 * l + 1.0, _ => (l + 1.0) * (l + 1.0) } }).collect();
        Harm { n, t, w, p, d }
    }
    fn lam(&self, f: &[f64]) -> Vec<f64> {
        let mut r = vec![0.0; LM + 1];
        for i in 0..f.len() { let g = f[i] * self.w[i]; for l in 0..=LM { r[l] += g * self.p[i][l] } }
        r
    }
    fn synth(&self, la: &[f64], p: &[f64]) -> f64 { (0..=LM).map(|l| self.d[l] * la[l] * p[l]).sum() }
    // normalized so f(1)=1; returns eigenvalues
    fn norm(&self, la: &mut Vec<f64>) { let s: f64 = (0..=LM).map(|l| self.d[l] * la[l]).sum(); for x in la.iter_mut() { *x /= s } }
    fn width(&self, la: &[f64]) -> f64 {
        (0..=LM).map(|l| { let x = l as f64; self.d[l] * la[l] * x * (x + self.n as f64 - 2.0) / (self.n as f64 - 1.0) }).sum()
    }
    fn wilson(&self, b: f64) -> Vec<f64> {
        let f: Vec<f64> = self.t.iter().map(|t| (b * (t - 1.0)).exp()).collect();
        let mut l = self.lam(&f); self.norm(&mut l); l
    }
    fn step(&self, la: &[f64], z: f64, b: i32) -> Vec<f64> {
        let f: Vec<f64> = self.p.iter().map(|p| self.synth(la, p).max(1e-300).powf(z)).collect();
        let mut l = self.lam(&f);
        let l0 = l[0];
        for x in l.iter_mut() { *x = (*x / l0).max(0.0).powi(b) }
        self.norm(&mut l); l
    }
    fn base(&self, k: f64) -> Vec<f64> {
        let steps = match self.n { 2 => 8, 3 => 16, _ => 12 };
        let run = |b: f64| { let mut l = self.wilson(b); for _ in 0..steps { l = self.step(&l, 2.0, 2) } l };
        let (mut a, mut b) = (0.3, 7.0);
        for _ in 0..60 { let c = 0.5 * (a + b); if self.width(&run(c)) < k { a = c } else { b = c } }
        run(0.5 * (a + b))
    }
    fn pot(&self, k: f64, m: f64) -> f64 {
        let nn = if self.n == 2 { 3 } else { self.n }; // O(2) control uses the O(3) schedule
        let e = 1.0 / (nn as f64 - 2.0);
        e * (2.0 * PI * k - (1.0 + k).ln()) + m * ((k / (1.0 + k)).ln() - 1.0 / (3.0 + k).ln())
    }
    fn target(&self, k: f64, m: f64, bb: f64) -> f64 {
        let g = self.pot(k, m) - bb.ln();
        let (mut a, mut b) = (1e-12, k);
        for _ in 0..200 { let c = 0.5 * (a + b); if self.pot(c, m) < g { a = c } else { b = c } }
        a
    }
    fn tuned(&self, la: &[f64], m: f64, bb: i32) -> (Vec<f64>, f64) {
        let kt = self.target(self.width(la), m, bb as f64);
        let (mut a, mut b) = (0.0, 2.0 * bb as f64);
        for _ in 0..50 { let c = 0.5 * (a + b); if self.width(&self.step(la, c, bb)) <= kt { a = c } else { b = c } }
        (self.step(la, a, bb), a)
    }
    fn kind(&self, k: f64, kind: &str) -> Vec<f64> {
        if kind == "w" { return self.wilson(k) }
        let f = self.base(k);
        match &kind[..1] {
            "b" => f,
            "p" => { let b: i32 = kind[1..].parse().unwrap(); self.step(&f, b as f64, b) }
            "t" => self.tuned(&f, kind[1..].parse().unwrap(), 2).0,
            "u" => self.tuned(&f, kind[1..].parse().unwrap(), 3).0,
            _ => panic!("kind"),
        }
    }
}
const NT: usize = 8192;
struct Tab { v: Vec<(f64, f64)> }
impl Tab {
    fn new(h: &Harm, la: &[f64]) -> Tab {
        let f: Vec<f64> = (0..=NT).map(|i| h.synth(la, &pvals(h.n, -1.0 + 2.0 * i as f64 / NT as f64)).max(1e-300)).collect();
        for i in 0..NT { assert!(f[i + 1] >= f[i] * (1.0 - 1e-9), "weight not monotone at {}", i) }
        Tab { v: (0..=NT).map(|i| (f[i], if i < NT { f[i + 1] - f[i] } else { 0.0 })).collect() }
    }
    #[inline(always)]
    fn f(&self, t: f64) -> f64 {
        let x = ((t + 1.0) * (NT as f64 / 2.0)).clamp(0.0, NT as f64);
        let i = x as usize;
        let (a, d) = self.v[i];
        a + d * (x - i as f64)
    }
}

// ---------- lattice ----------
type S<const N: usize> = [f64; N];
#[inline(always)]
fn dot<const N: usize>(a: &S<N>, b: &S<N>) -> f64 { let mut s = 0.0; for i in 0..N { s += a[i] * b[i] } s }
fn unit<const N: usize>(r: &mut Rng) -> S<N> { let (b, q) = ball(r); let z = 1.0 / q.sqrt(); b.map(|x: f64| x * z) }
#[inline(always)]
fn ball<const N: usize>(r: &mut Rng) -> (S<N>, f64) {
    loop {
        let mut v = [0.0; N];
        for x in v.iter_mut() { *x = 2.0 * r.u() - 1.0 }
        let q = dot(&v, &v);
        if q <= 1.0 && q > 1e-6 { return (v, q) }
    }
}
struct Lat<'a, const N: usize> {
    s: Vec<S<N>>, nb: Vec<[u32; 4]>, f: &'a Tab, r: Rng, del: f64,
    mark: Vec<u32>, stamp: u32, stack: Vec<u32>,
}
impl<'a, const N: usize> Lat<'a, N> {
    // nb = [left, right, down, up]; `per` = temporal period of the sheets, rows = total rows
    fn new(w: usize, rows: usize, per: usize, f: &'a Tab, k: f64, seed: u64) -> Self {
        let mut r = Rng::new(seed);
        let v = w * rows;
        let c: S<N> = unit(&mut r);
        let nb = (0..v).map(|i| {
            let (y, x) = (i / w, i % w);
            let y0 = y / per * per;
            let up = y0 + (y - y0 + 1) % per; let dn = y0 + (y - y0 + per - 1) % per;
            [(y * w + (x + w - 1) % w) as u32, (y * w + (x + 1) % w) as u32, (dn * w + x) as u32, (up * w + x) as u32]
        }).collect();
        Lat { s: vec![c; v], nb, f, r, del: (1.6 / (0.5 + k).sqrt()).min(3.0), mark: vec![0; v], stamp: 0, stack: vec![] }
    }
    #[inline(always)]
    fn site(&mut self, i: usize) {
        let mut q = [[0.0; N]; 4];
        let mut c = 0;
        let mut h = [0.0; N];
        for &j in &self.nb[i] { if j as usize != i { q[c] = self.s[j as usize]; for a in 0..N { h[a] += q[c][a] } c += 1 } }
        let mut s = self.s[i];
        let w = |t: &Tab, x: &S<N>| { let mut p = 1.0; for k in 0..c { p *= t.f(dot(x, &q[k])) } p };
        let mut w0 = w(self.f, &s);
        let h2 = dot(&h, &h);
        if h2 > 1e-9 {
            let g = 2.0 * dot(&h, &s) / h2;
            let mut t = [0.0; N];
            for a in 0..N { t[a] = g * h[a] - s[a] }
            let z = 1.0 / dot(&t, &t).sqrt();
            for a in 0..N { t[a] *= z }
            let w1 = w(self.f, &t);
            if w1 >= w0 || self.r.u() * w0 < w1 { s = t; w0 = w1 }
        }
        let (b, _) = ball::<N>(&mut self.r);
        let mut t = [0.0; N];
        for a in 0..N { t[a] = s[a] + self.del * b[a] }
        let z = 1.0 / dot(&t, &t).sqrt();
        for a in 0..N { t[a] *= z }
        let w1 = w(self.f, &t);
        if w1 >= w0 || self.r.u() * w0 < w1 { s = t }
        self.s[i] = s;
    }
    fn wolff(&mut self, seed: usize) -> S<N> {
        let e: S<N> = unit(&mut self.r);
        self.stamp += 1;
        self.stack.clear();
        self.stack.push(seed as u32);
        self.mark[seed] = self.stamp;
        let mut k = 0;
        while k < self.stack.len() {
            let i = self.stack[k] as usize; k += 1;
            let si = self.s[i];
            let ei = dot(&e, &si);
            for c in 0..4 {
                let j = self.nb[i][c] as usize;
                if self.mark[j] == self.stamp { continue }
                let sj = self.s[j];
                let t = dot(&si, &sj);
                let t2 = t - 2.0 * ei * dot(&e, &sj);
                if t2 < t && self.r.u() * self.f.f(t) > self.f.f(t2) { self.mark[j] = self.stamp; self.stack.push(j as u32) }
            }
        }
        e
    }
    fn flip(&mut self, e: &S<N>) {
        for k in 0..self.stack.len() {
            let i = self.stack[k] as usize;
            let g = 2.0 * dot(e, &self.s[i]);
            for a in 0..N { self.s[i][a] -= g * e[a] }
            if self.stamp % 64 == 0 { let z = 1.0 / dot(&self.s[i], &self.s[i]).sqrt(); for a in 0..N { self.s[i][a] *= z } }
        }
    }
}

// one replica of D(f; L, W) = 2 log Z(L x W) - log Z(2L x W), columns glued one at a time
fn defect<const N: usize>(f: &Tab, k: f64, l: usize, w: usize, ns: usize, seed: u64) -> f64 {
    let mut a: Lat<N> = Lat::new(w, 2 * l, l, f, k, seed);
    let v = 2 * l * w;
    let set = |a: &mut Lat<N>, x: usize, sw: bool| {
        let (t0, b0, t1, b1) = ((l - 1) * w + x, x, (2 * l - 1) * w + x, l * w + x);
        let (u0, u1) = if sw { (b1, b0) } else { (b0, b1) };
        a.nb[t0][3] = u0 as u32; a.nb[u0][2] = t0 as u32;
        a.nb[t1][3] = u1 as u32; a.nb[u1][2] = t1 as u32;
    };
    for _ in 0..60 {
        for i in 0..v { a.site(i) }
        for _ in 0..4 { let i = a.r.below(v); let e = a.wolff(i); a.flip(&e) }
    }
    let hmax = w.max(l);
    let mut hs = vec![];
    let mut h = 1; while h <= hmax { hs.push(h); h *= 2 }
    // P(h) ~ 1/h : more small patches than large ones
    let tot: f64 = hs.iter().map(|&h| 1.0 / (h as f64).powf(1.5)).sum();
    let mut sum = 0.0;
    for p in 0..w {
        let mut acc = 0.0;
        let nth = ns / 8 + 50;
        for it in 0..ns + nth {
            let mut u = a.r.u() * tot;
            let mut h = hs[0];
            for &g in &hs { h = g; u -= 1.0 / (g as f64).powf(1.5); if u < 0.0 { break } }
            let (c0, cn) = if 2 * h + 1 >= w { (0, w) } else { (p + w - h, 2 * h + 1) };
            for sh in 0..2 {
                let (r0, rn) = if 2 * h >= l { (0, l) } else { (l - h, 2 * h) };
                for y in 0..rn { for x in 0..cn { a.site((sh * l + (r0 + y) % l) * w + (c0 + x) % w) } }
            }
            // FIXED schedule. The first version compared past cluster sizes with past patch sizes (clc <= pac): a history-dependent
            // choice of the move, not stationary, defect too low by up to 0.2 (void_defects.txt).
            if it % 4 == 0 {
                let x = (p + w + a.r.below(5) - 2 + w) % w;
                let y = a.r.below(2 * l);
                let e = a.wolff(y * w + x); a.flip(&e);
            }
            let (t0, b0, t1, b1) = (a.s[(l - 1) * w + p], a.s[p], a.s[(2 * l - 1) * w + p], a.s[l * w + p]);
            let w1 = if l == 1 { 1.0 } else { f.f(dot(&t0, &b0)) * f.f(dot(&t1, &b1)) };
            let w2 = f.f(dot(&t0, &b1)) * f.f(dot(&t1, &b0));
            let q = w2 / (w1 + w2);
            if it >= nth { acc += q }
            let sw = a.r.u() < q;
            set(&mut a, p, sw);
        }
        set(&mut a, p, true);
        let q = acc / ns as f64;
        sum += (q / (1.0 - q)).ln();
    }
    -sum
}

// one replica: (chi, F) on an N x N torus, single-cluster improved estimators
fn length<const N: usize>(f: &Tab, k: f64, l: usize, sweeps: usize, seed: u64) -> (f64, f64) {
    let mut a: Lat<N> = Lat::new(l, l, l, f, k, seed);
    let v = l * l;
    for i in 0..v { a.s[i] = if k < 0.8 { unit(&mut a.r) } else { a.s[i] } }
    let mut nf = 0;
    let mut nc = 0;
    let th = sweeps / 10 + 40;
    let mut last = 0; let mut lastc = 0;
    while nf < th * v {
        let i = a.r.below(v); let e = a.wolff(i); nf += a.stack.len(); nc += 1; a.flip(&e);
        if nf > th * v / 2 && last == 0 { last = nf; lastc = nc }
        if nc % (1 + v / 64) == 0 { for i in 0..v { a.site(i) } }
    }
    let ncl = ((nc - lastc) as f64 / (nf - last) as f64 * (sweeps * v) as f64) as usize + 10;
    let (cs, sn): (Vec<f64>, Vec<f64>) = (0..l).map(|x| { let p = 2.0 * PI * x as f64 / l as f64; (p.cos(), p.sin()) }).unzip();
    let (mut c0, mut c1) = (0.0, 0.0);
    for _ in 0..ncl {
        let i = a.r.below(v);
        let e = a.wolff(i);
        let (mut m, mut x1, mut x2, mut y1, mut y2) = (0.0, 0.0, 0.0, 0.0, 0.0);
        for &j in &a.stack {
            let j = j as usize; let q = dot(&e, &a.s[j]);
            m += q; let (y, x) = (j / l, j % l);
            x1 += q * cs[x]; x2 += q * sn[x]; y1 += q * cs[y]; y2 += q * sn[y];
        }
        let z = N as f64 / a.stack.len() as f64;
        c0 += z * m * m; c1 += z * 0.5 * (x1 * x1 + x2 * x2 + y1 * y1 + y2 * y2);
        a.flip(&e);
    }
    (c0 / ncl as f64, c1 / ncl as f64)
}

fn stat(v: &[f64]) -> (f64, f64) {
    let n = v.len() as f64; let m = v.iter().sum::<f64>() / n;
    (m, (v.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (n * (n - 1.0).max(1.0))).sqrt())
}
fn dcall(n: usize, f: &Tab, k: f64, l: usize, w: usize, ns: usize, seed: u64) -> f64 {
    match n { 2 => defect::<2>(f, k, l, w, ns, seed), 3 => defect::<3>(f, k, l, w, ns, seed), _ => defect::<4>(f, k, l, w, ns, seed) }
}
fn lcall(n: usize, f: &Tab, k: f64, l: usize, ns: usize, seed: u64) -> (f64, f64) {
    match n { 2 => length::<2>(f, k, l, ns, seed), 3 => length::<3>(f, k, l, ns, seed), _ => length::<4>(f, k, l, ns, seed) }
}
fn par<T: Send + Clone + Default, F: Fn(usize) -> T + Sync>(n: usize, th: usize, g: F) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let out = Mutex::new(vec![T::default(); n]);
    std::thread::scope(|s| for _ in 0..th { s.spawn(|| loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n { break }
        let r = g(i); out.lock().unwrap()[i] = r;
    }); });
    out.into_inner().unwrap()
}

fn ring(h: &Harm, la: &[f64], l: i32) -> f64 {
    let z = |m: i32| (0..=LM).map(|i| h.d[i] * la[i].powi(m)).sum::<f64>();
    2.0 * z(l).ln() - z(2 * l).ln()
}
// O(2), width w, spins on g angles, dense transfer matrix
fn o2strip(h: &Harm, la: &[f64], w: usize, g: usize, l: usize) -> f64 {
    let f: Vec<f64> = (0..g).map(|i| h.synth(la, &pvals(2, (2.0 * PI * i as f64 / g as f64).cos()))).collect();
    let m = g.pow(w as u32);
    let dg = |i: usize| -> Vec<usize> { let mut i = i; (0..w).map(|_| { let d = i % g; i /= g; d }).collect() };
    let ds: Vec<_> = (0..m).map(dg).collect();
    let hz: Vec<f64> = ds.iter().map(|d| (0..w).map(|x| f[(d[x] + g - d[(x + 1) % w]) % g]).product::<f64>().sqrt()).collect();
    let mut t = vec![0.0; m * m];
    for i in 0..m { for j in 0..m { t[i * m + j] = hz[i] * hz[j] * (0..w).map(|x| f[(ds[i][x] + g - ds[j][x]) % g]).product::<f64>() / (g as f64).powi(w as i32) } }
    let mul = |a: &[f64], b: &[f64]| { let mut c = vec![0.0; m * m]; for i in 0..m { for k in 0..m { let x = a[i * m + k]; for j in 0..m { c[i * m + j] += x * b[k * m + j] } } } c };
    let tl = if l == 1 { t.clone() } else { let mut x = t.clone(); for _ in 1..l { x = mul(&x, &t) } x };
    let tr: f64 = (0..m).map(|i| tl[i * m + i]).sum();
    let tr2: f64 = tl.iter().map(|x| x * x).sum(); // symmetric matrix
    2.0 * tr.ln() - tr2.ln()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "orbit" => {
            let n: usize = a[2].parse().unwrap(); let h = Harm::new(n);
            println!("# O({}) margins in log length: log b - (Psi k - Psi k')", n);
            for k in [4.0, 3.0, 2.5, 2.0, 1.75, 1.5, 1.35, 1.2, 1.1, 1.0, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4] {
                let f = h.base(k);
                let k2 = h.width(&h.step(&f, 2.0, 2)); let k3 = h.width(&h.step(&f, 3.0, 3));
                let mg = |x: f64, b: f64| b.ln() - h.pot(k, 0.0) + h.pot(x, 0.0);
                print!("{:.2} plain2 {:.4} m={:+.3} plain3 {:.4} m={:+.3} |", k, k2, mg(k2, 2.0), k3, mg(k3, 3.0));
                for m in [0.0, 1.0, 2.0, 5.0] { let (g, z) = h.tuned(&f, m, 2); let kk = h.width(&g); print!(" M{} z{:.3} k{:.4} m{:+.3}", m, z, kk, mg(kk, 2.0)); }
                println!();
            }
            // shape: plain orbit against fully tuned orbit (M=0 and 5) at equal width
            for k in [2.0, 1.4, 1.0] { for m in [0.0, 5.0] {
                let run = |b: f64| { let mut l = h.wilson(b); for _ in 0..12 { l = h.tuned(&l, m, 2).0 } l };
                let (mut x, mut y) = (0.3, 7.0);
                for _ in 0..40 { let c = 0.5 * (x + y); if h.width(&run(c)) < k { x = c } else { y = c } }
                let (p, q) = (h.base(k), run(x));
                let d: f64 = h.p.iter().zip(&h.w).map(|(e, w)| { let g = h.synth(&p, e); (g / h.synth(&q, e)).ln().powi(2) * g * w }).sum::<f64>() / p[0];
                println!("shape k={} M={} rms dlog f = {:.2e} (start beta {:.3})", k, m, d.sqrt(), x);
            } }
        }
        "exact" => {
            let th = 4;
            let go = |n: usize, k: f64, kind: &str, l: usize, w: usize, ex: f64, note: &str| {
                let h = Harm::new(n); let f = Tab::new(&h, &h.kind(k, kind));
                let r = par(16, th, |i| dcall(n, &f, k, l, w, 60000, 77 + i as u64 * 1013));
                let (m, e) = stat(&r);
                println!("O({}) k={} {} L={} W={} exact {:.5} mc {:.5}({:.5}) pull {:+.2} {}", n, k, kind, l, w, ex, m, e, (m - ex) / e, note);
            };
            for n in [2, 3, 4] {
                let h = Harm::new(n);
                for (k, kind, l) in [(1.5, "w", 3), (2.0, "base", 6)] { let la = h.kind(k, kind); go(n, k, kind, l, 1, ring(&h, &la, l as i32), "ring") }
                // L=1, W=2: pairs of sites joined by doubled bonds, g = f^2 on a ring of 4 (2 for each half)
                let la = h.kind(1.2, "base");
                let g: Vec<f64> = h.p.iter().map(|p| h.synth(&la, p).powi(2)).collect();
                let lg = h.lam(&g);
                // Z(1x2)=int f^2 (vertical bonds are self-bonds), Z(2x2)=sum d lg^4
                let ex = 2.0 * lg[0].ln() - (0..=LM).map(|i| h.d[i] * lg[i].powi(4)).sum::<f64>().ln();
                go(n, 1.2, "base", 1, 2, ex, "4-ring of doubled bonds");
            }
            let h = Harm::new(2);
            for (k, kind, l, w, g) in [(1.0, "w", 2, 2, 24), (1.0, "base", 4, 2, 24), (0.8, "base", 2, 3, 12)] {
                let la = h.kind(k, kind);
                let ex = o2strip(&h, &la, w, g, l);
                let ex2 = o2strip(&h, &la, w, g - 2, l);
                go(2, k, kind, l, w, ex, &format!("transfer matrix, grid change {:.1e}", ex - ex2));
            }
        }
        "run" => {
            let jobs = std::fs::read_to_string(&a[2]).unwrap();
            let done = std::fs::read_to_string(&a[3]).unwrap_or_default();
            let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).unwrap();
            let th: usize = a[4].parse().unwrap();
            for j in jobs.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
                if done.lines().any(|l| l.starts_with(&format!("{} |", j))) { continue }
                let c: Vec<&str> = j.split_whitespace().collect();
                let p = |i: usize| c[i].parse::<usize>().unwrap();
                let (n, k) = (p(1), c[2].parse::<f64>().unwrap());
                let h = Harm::new(n); let la = h.kind(k, c[3]); let kk = h.width(&la); let f = Tab::new(&h, &la);
                let t0 = std::time::Instant::now();
                if c[0] == "D" {
                    let r = par(p(7), th, |i| dcall(n, &f, kk, p(4), p(5), p(6), p(8) as u64 * 100003 + i as u64));
                    let (m, e) = stat(&r);
                    writeln!(out, "{} | {:.5} {:.5} {:.5} {:.0}s", j, kk, m, e, t0.elapsed().as_secs_f64()).unwrap();
                } else {
                    let l = p(4);
                    let r = par(p(6), th, |i| lcall(n, &f, kk, l, p(5), p(7) as u64 * 100003 + i as u64));
                    let (c0, _) = stat(&r.iter().map(|x| x.0).collect::<Vec<_>>());
                    let (c1, _) = stat(&r.iter().map(|x| x.1).collect::<Vec<_>>());
                    let g = |a: f64, b: f64| (a / b - 1.0).max(1e-9).sqrt() / (2.0 * (PI / l as f64).sin()) / l as f64;
                    let m = r.len() as f64;
                    // jackknife over replicas
                    let jk: Vec<f64> = r.iter().map(|x| g((c0 * m - x.0) / (m - 1.0), (c1 * m - x.1) / (m - 1.0))).collect();
                    let jm = jk.iter().sum::<f64>() / m;
                    let e = (jk.iter().map(|x| (x - jm).powi(2)).sum::<f64>() * (m - 1.0) / m).sqrt();
                    writeln!(out, "{} | {:.5} {:.6} {:.6} {:.4} {:.0}s", j, kk, g(c0, c1), e, c0, t0.elapsed().as_secs_f64()).unwrap();
                }
            }
        }
        // independent check of D for the O(3) cosine weight: integral over beta of 2<S>(L x 2L) - <S>(2L x 2L), no gluing
        "ti" => {
            let (bmax, l, ns): (f64, usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
            let h = Harm::new(3);
            let gx = [-0.9739065285171717, -0.8650633666889845, -0.6794095682990244, -0.4333953941292472, -0.1488743389816312f64];
            let gw = [0.0666713443086881, 0.1494513491505806, 0.2190863625159820, 0.2692667193099963, 0.2955242247147529f64];
            let (mut d, mut v) = (0.0, 0.0);
            for i in 0..10 {
                let (x, w) = if i < 5 { (gx[i], gw[i]) } else { (-gx[9 - i], gw[9 - i]) };
                let b = bmax * 0.5 * (1.0 + x);
                let f = Tab::new(&h, &h.wilson(b));
                let r = par(24, 3, |j| {
                    let e = |rows: usize, seed: u64| {
                        let mut a: Lat<3> = Lat::new(2 * l, rows, rows, &f, b, seed);
                        let n = 2 * l * rows; let mut s = 0.0;
                        for it in 0..ns + 500 {
                            for i in 0..n { a.site(i) }
                            for _ in 0..3 { let i = a.r.below(n); let e = a.wolff(i); a.flip(&e) }
                            if it >= 500 { for i in 0..n { s += dot(&a.s[i], &a.s[a.nb[i][1] as usize]) + dot(&a.s[i], &a.s[a.nb[i][3] as usize]) - 2.0 } }
                        }
                        s / ns as f64
                    };
                    2.0 * e(l, 900 + 77 * j as u64 + 10007 * i as u64) - e(2 * l, 5000011 + 77 * j as u64 + 10007 * i as u64)
                });
                let (m, e) = stat(&r);
                d += 0.5 * bmax * w * m; v += (0.5 * bmax * w * e).powi(2);
            }
            println!("TI O(3) cosine beta={} L={}: D = {:.4}({:.4})", bmax, l, d, v.sqrt());
        }
        _ => panic!("orbit | exact | run | ti"),
    }
}
