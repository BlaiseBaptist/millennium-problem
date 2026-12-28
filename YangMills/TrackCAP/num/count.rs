// Track CAP. Exact number of gauge invariant spin network states on a slice, by electric energy E = sum of n = 2j over the links,
// and the cut needed so that the states above it carry less than 0.5% of sum_s prod_l u_n(b)^t (t = 2; magnetic term ignored, so an ESTIMATE of the cost,
// not a bound). u_n = I_{n+1}(b)/I_1(b).
// Slices of side 2: neighbours are joined by two links. A pair (a,b) is fused to c at one end and c' at the other: W[c][c'].
// 2x2 (3D theory): ring of 4 sites, count = sum tr W^4. 2x2x2 (4D theory): cube with 12 double links, trivalent vertices.
// Generating functions in q are evaluated at roots of unity and inverted: exactly in a prime field for the counts, in f64 for the weighted sums.
// M exceeds the largest E with the labels allowed, so there is no aliasing.
// Build: rustc -O -C target-cpu=native count.rs   Run: nice ./count
use std::ops::{Add, Mul};
#[derive(Clone, Copy)] struct C(f64, f64);
impl Add for C { type Output = C; fn add(self, o: C) -> C { C(self.0 + o.0, self.1 + o.1) } }
impl Mul for C { type Output = C; fn mul(self, o: C) -> C { C(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0) } }
// exact counts: field with p = 2^64 - 2^32 + 1 (counts below p, so no wrap)
const P: u128 = 0xFFFF_FFFF_0000_0001;
#[derive(Clone, Copy)] struct G(u64);
impl Add for G { type Output = G; fn add(self, o: G) -> G { G(((self.0 as u128 + o.0 as u128) % P) as u64) } }
impl Mul for G { type Output = G; fn mul(self, o: G) -> G { let x = self.0 as u128 * o.0 as u128; // 2^64 = 2^32 - 1, 2^96 = -1
    let (lo, hi) = (x as u64, (x >> 64) as u64); let (hh, hl) = (hi >> 32, hi & 0xFFFF_FFFF);
    G(((lo as u128 + P - hh as u128 + hl as u128 * 0xFFFF_FFFF) % P) as u64) } }
trait N: Copy + Add<Output = Self> + Mul<Output = Self> + Send + Sync { fn of(x: f64) -> Self; fn nz(&self) -> bool; }
impl N for C { fn of(x: f64) -> C { C(x, 0.0) } fn nz(&self) -> bool { self.0 != 0.0 || self.1 != 0.0 } }
impl N for G { fn of(x: f64) -> G { if x < 0.0 { G((P - (-x) as u128) as u64) } else { G(x as u64) } } fn nz(&self) -> bool { self.0 != 0 } }
fn gpow(mut a: G, mut e: u128) -> G { let mut r = G(1); while e > 0 { if e & 1 == 1 { r = r * a; } a = a * a; e >>= 1; } r }
fn counts(m: usize, f: impl Fn(G) -> G + Sync) -> Vec<f64> { // m a power of two
    let w = gpow(G(7), (P - 1) / m as u128); let v = std::sync::Mutex::new(vec![G(0); m]); let nx = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| { for _ in 0..3 { s.spawn(|| loop { let k = nx.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if k >= m { break; }
        let y = f(gpow(w, k as u128)); v.lock().unwrap()[k] = y; }); } });
    let v = v.into_inner().unwrap(); let mi = gpow(G(m as u64), P - 2);
    (0..m).map(|e| { let r = gpow(w, ((m - e) % m) as u128); let mut p = G(1); let mut s = G(0); for x in &v { s = s + *x * p; p = p * r; } (s * mi).0 as f64 }).collect() }
fn bessel(nu: i32, x: f64) -> f64 { let mut t = 1.0; for k in 1..=nu { t *= x / 2.0 / k as f64; } let mut s = 0.0; let mut k = 0.0;
    while t > s * 1e-18 { s += t; k += 1.0; t *= x * x / 4.0 / (k * (k + nu as f64)); } s }
fn ok(a: usize, b: usize, c: usize) -> bool { a + b >= c && a + c >= b && b + c >= a && (a + b + c) % 2 == 0 }
fn wmat<T: N>(w: &[f64], q: T, tw: bool, cm: usize) -> Vec<T> { // cm labels
    let nl = w.len(); let mut p = vec![T::of(1.0)]; for _ in 1..2 * nl { p.push(*p.last().unwrap() * q); }
    let mut m = vec![T::of(0.0); cm * cm];
    for a in 0..nl { for b in 0..nl { let v = w[a] * w[b] * if tw && a % 2 == 1 { -1.0 } else { 1.0 }; let v = T::of(v) * p[a + b];
        for c in (a.abs_diff(b)..=a + b).step_by(2) { for d in (a.abs_diff(b)..=a + b).step_by(2) { if c < cm && d < cm { m[c * cm + d] = m[c * cm + d] + v; } } } } }
    m
}
fn mm<T: N>(a: &[T], b: &[T], n: usize) -> Vec<T> { let mut o = vec![T::of(0.0); n * n];
    for i in 0..n { for k in 0..n { let v = a[i * n + k]; if v.nz() { for j in 0..n { o[i * n + j] = o[i * n + j] + v * b[k * n + j]; } } } } o }
fn square(w: &[f64], q: C, cm: usize, neutral: bool) -> C { // 2x2 slice; ring v00 -x- v10 -y- v11 -x- v01 -y-
    let mut s = C(0.0, 0.0); let tws: &[(bool, bool)] = if neutral { &[(false, false), (true, false), (false, true), (true, true)] } else { &[(false, false)] };
    for &(tx, ty) in tws { let x = wmat(w, q, tx, cm); let y = wmat(w, q, ty, cm); let a = mm(&x, &y, cm); let b = mm(&a, &a, cm);
        for i in 0..cm { s = s + b[i * cm + i]; } }
    C(s.0 / tws.len() as f64, s.1 / tws.len() as f64)
}
fn cube<T: N>(w: &[f64], q: T, cm: usize) -> T {
    let wm = wmat(w, q, false, cm);
    let mut md = vec![]; // vertex with vertical leg d, then the horizontal double link
    for d in 0..cm { let mut t = vec![T::of(0.0); cm * cm]; for a in 0..cm { for b in 0..cm { if ok(a, b, d) { t[a * cm + b] = T::of(1.0); } } } md.push(mm(&t, &wm, cm)); }
    let mut pr = vec![]; for a in 0..cm { for b in 0..cm { pr.push(mm(&md[a], &md[b], cm)); } }
    let n2 = cm * cm; let mut top = vec![T::of(0.0); n2 * n2];
    for i in 0..n2 { for j in 0..n2 { let mut s = T::of(0.0); for a in 0..cm { for b in 0..cm { s = s + pr[i][a * cm + b] * pr[j][b * cm + a]; } } top[i * n2 + j] = s; } }
    // apply W on the four vertical legs, contract with the bottom ring
    let mut t = top.clone();
    for leg in 0..4 { let st = cm.pow(3 - leg as u32); let mut o = vec![T::of(0.0); t.len()];
        for i in 0..t.len() { let c = i / st % cm; let b = i - c * st; for e in 0..cm { o[b + e * st] = o[b + e * st] + t[i] * wm[c * cm + e]; } } t = o; }
    t.iter().zip(&top).fold(T::of(0.0), |s, (a, b)| s + *a * *b)
}
fn coeffs(m: usize, f: impl Fn(C) -> C + Sync) -> Vec<f64> { // real coefficients, f even or odd in q handled by conjugation symmetry
    let h = m / 2 + 1; let v: Vec<C> = { let r = std::sync::Mutex::new(vec![C(0.0, 0.0); h]); let nx = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|s| { for _ in 0..3 { s.spawn(|| loop { let k = nx.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if k >= h { break; }
            let a = 2.0 * std::f64::consts::PI * k as f64 / m as f64; let y = f(C(a.cos(), a.sin())); r.lock().unwrap()[k] = y; }); } }); r.into_inner().unwrap() };
    (0..m).map(|e| (0..m).map(|k| { let y = if k < h { v[k] } else { C(v[m - k].0, -v[m - k].1) }; let a = -2.0 * std::f64::consts::PI * ((k * e) % m) as f64 / m as f64;
        y.0 * a.cos() - y.1 * a.sin() }).sum::<f64>() / m as f64).collect()
}
fn report(name: &str, links: f64, dims: f64, cnt: &[f64], wt: &dyn Fn(&[f64]) -> Vec<f64>, nl: usize) {
    println!("## {name}: links {links}, gauge invariant dimensions {dims}");
    println!("# E  states with energy <= E"); let mut c = 0.0; for (e, x) in cnt.iter().enumerate() { c += x; if e % 2 == 0 && e <= 24 { println!("{e} {c:.0}"); } }
    println!("# beta  cut  states  states^(1/dims)   (t = 2, 0.5%)");
    for b in [0.5, 1.0, 1.5, 1.8, 2.0, 2.3, 2.6, 3.0] {
        let w: Vec<f64> = (0..nl).map(|n| (bessel(n as i32 + 1, b) / bessel(1, b)).powi(2)).collect();
        let s = wt(&w); let tot: f64 = s.iter().sum(); let (mut a, mut n) = (0.0, 0.0);
        for e in 0..s.len() { a += s[e]; if e >= cnt.len() { println!("{b} cut above {}", cnt.len() - 1); break; } n += cnt[e]; if tot - a <= 0.005 * tot { println!("{b} {e} {n:.3e} {:.3}", n.powf(1.0 / dims)); break; } }
    }
}
fn main() {
    let one = |n: usize| vec![1.0; n];
    { let (nl, cm) = (13, 25); let m = 8 * (nl - 1) + 2; // no aliasing at all
        let nt = coeffs(m, |q| square(&one(nl), q, cm, true)); println!("# check: 2x2 slice, neutral states with E <= 10: {:.0} (505 in the preprint 2612.00919)", nt[..=10].iter().sum::<f64>());
        let c = coeffs(m, |q| square(&one(nl), q, cm, false));
        report("2x2 slice (3D theory)", 8.0, 12.0, &c, &|w| coeffs(m, |q| square(w, q, cm, false)), nl); }
    { let (nl, cm) = (11, 21); // exact for E <= 21: a link with n >= 11 needs E >= 22
        println!("# 2x2x2: labels n <= {} on each link, counts exact for E <= 21", nl - 1);
        let mut c = counts(256, |q| cube(&vec![1.0; nl], q, cm)); c.truncate(22);
        report("2x2x2 slice (4D theory)", 24.0, 48.0, &c, &|w| coeffs(200, |q| cube(&w[..6], q, 11)), nl); }
}
