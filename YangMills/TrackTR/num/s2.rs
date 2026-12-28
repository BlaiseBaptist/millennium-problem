// Track TR, task 4: Renyi-2 entropy of half a time slice, 4D SU(2) Wilson action, two replicas. Monte Carlo, not certified.
// rustc -O -C target-cpu=native s2.rs ; s2 beta T X Y Z sweeps threads
// Region A: all spatial links that start in the slab x < X/2 (area 2 Y Z). The temporal plaquettes between t = T-1 and t = 0 over a link of A end on the
// other replica with weight lambda and on their own replica with weight 1 - lambda. d ln Z / d lambda = beta sum (P_other - P_own).
use std::f64::consts::PI;
type Q = [f64; 4];
fn mul(a: &Q, b: &Q) -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]] }
fn dag(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
struct R([u64; 4]);
impl R {
    fn new(s: u64) -> R { let mut z = s.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x1234567; let mut a = [0; 4]; for x in a.iter_mut() { z = z.wrapping_add(0x9E3779B97F4A7C15); let mut y = z; y = (y ^ (y >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); y = (y ^ (y >> 27)).wrapping_mul(0x94D049BB133111EB); *x = y ^ (y >> 31) } R(a) }
    fn u(&mut self) -> f64 { let s = &mut self.0; let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]); let t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = s[3].rotate_left(45); ((r >> 11) as f64 + 0.5) / (1u64 << 53) as f64 }
}
struct L { d: [usize; 4], v: usize, u: Vec<Q>, nb: Vec<[usize; 8]>, ina: Vec<bool>, lam: f64, beta: f64, r: R }
impl L {
    fn new(d: [usize; 4], lam: f64, beta: f64, seed: u64) -> L {
        let v = d.iter().product::<usize>();
        let co = |i: usize| { let mut c = [0; 4]; let mut i = i; for m in (0..4).rev() { c[m] = i % d[m]; i /= d[m] } c };
        let ix = |c: [usize; 4]| c.iter().zip(&d).fold(0, |a, (x, n)| a * n + x);
        let nb = (0..v).map(|i| { let mut o = [0; 8]; for m in 0..4 { let mut c = co(i); c[m] = (c[m] + 1) % d[m]; o[m] = ix(c); let mut c = co(i); c[m] = (c[m] + d[m] - 1) % d[m]; o[m + 4] = ix(c) } o }).collect();
        let ina = (0..v).map(|i| co(i)[1] < d[1] / 2).collect();
        L { d, v, u: vec![[1.0, 0.0, 0.0, 0.0]; 8 * v], nb, ina, lam, beta, r: R::new(seed) }
    }
    #[inline] fn g(&self, r: usize, s: usize, m: usize) -> &Q { &self.u[(r * self.v + s) * 4 + m] }
    fn t(&self, s: usize) -> usize { s / (self.v / self.d[0]) }
    fn staple(&self, r: usize, s: usize, m: usize) -> Q { // sum of w * (rest of plaquette), so that action = beta * Re(U * staple)
        let mut o = [0.0; 4]; let mut add = |q: Q, w: f64| for i in 0..4 { o[i] += w * q[i] };
        let tl = self.d[0] - 1;
        for n in 0..4 { if n == m { continue }
            let (sm, sn, bn) = (self.nb[s][m], self.nb[s][n], self.nb[s][n + 4]); let bnm = self.nb[bn][m];
            // up: U_m(s) U_n(s+m) U_m(s+n)^+ U_n(s)^+ ; down: U_m(s) U_n(s+m-n)^+ U_m(s-n)^+ U_n(s-n)
            let up = |a: &Q, b: &Q, c: &Q| mul(&mul(a, &dag(b)), &dag(c)); let dn = |a: &Q, b: &Q, c: &Q| mul(&mul(&dag(a), &dag(b)), c);
            if n == 0 && self.ina[s] { // m spatial link of A
                if self.t(s) == tl { for (q, w) in [(r, 1.0 - self.lam), (1 - r, self.lam)] { if w > 0.0 { add(up(self.g(r, sm, 0), self.g(q, sn, m), self.g(r, s, 0)), w) } } } else { add(up(self.g(r, sm, 0), self.g(r, sn, m), self.g(r, s, 0)), 1.0) }
                if self.t(s) == 0 { for (q, w) in [(r, 1.0 - self.lam), (1 - r, self.lam)] { if w > 0.0 { add(dn(self.g(q, bnm, 0), self.g(q, bn, m), self.g(q, bn, 0)), w) } } } else { add(dn(self.g(r, bnm, 0), self.g(r, bn, m), self.g(r, bn, 0)), 1.0) }
            } else if m == 0 && self.t(s) == tl { // temporal link in the last layer: plaquettes over links of A end on both replicas
                for (q, w) in [(r, 1.0 - self.lam), (1 - r, self.lam)] {
                    let wu = if self.ina[s] { w } else if q == r { 1.0 } else { 0.0 }; if wu > 0.0 { add(up(self.g(q, sm, n), self.g(r, sn, 0), self.g(r, s, n)), wu) }
                    let wd = if self.ina[bn] { w } else if q == r { 1.0 } else { 0.0 }; if wd > 0.0 { add(dn(self.g(q, bnm, n), self.g(r, bn, 0), self.g(r, bn, n)), wd) }
                }
            } else { add(up(self.g(r, sm, n), self.g(r, sn, m), self.g(r, s, n)), 1.0); add(dn(self.g(r, bnm, n), self.g(r, bn, m), self.g(r, bn, n)), 1.0) }
        }
        o
    }
    fn sweep(&mut self, or: bool) {
        for r in 0..2 { for s in 0..self.v { for m in 0..4 {
            let a = self.staple(r, s, m); let k = a.iter().map(|x| x * x).sum::<f64>().sqrt(); let w = [a[0] / k, a[1] / k, a[2] / k, a[3] / k];
            let i = (r * self.v + s) * 4 + m;
            if or { let x = mul(&w, &mul(&self.u[i], &w)); self.u[i] = dag(&x) } else {
                let b = self.beta * k; let x0 = loop { let (r1, r2, r3, r4) = (self.r.u(), self.r.u(), self.r.u(), self.r.u()); let c = (2.0 * PI * r2).cos(); let d = -(r1.ln() + c * c * r3.ln()) / b; if r4 * r4 <= 1.0 - 0.5 * d { break 1.0 - d } };
                let z = 2.0 * self.r.u() - 1.0; let f = 2.0 * PI * self.r.u(); let q = (1.0 - x0 * x0).max(0.0).sqrt(); let p = q * (1.0 - z * z).sqrt();
                let mut n = mul(&[x0, p * f.cos(), p * f.sin(), q * z], &dag(&w)); let l = n.iter().map(|x| x * x).sum::<f64>().sqrt(); for y in n.iter_mut() { *y /= l } self.u[i] = n }
        } } }
    }
    /// (sum over A and both replicas of P_other, of P_own, mean plaquette outside the seam)
    fn meas(&self) -> (f64, f64, f64) {
        let (mut o, mut w, mut p, mut np) = (0.0, 0.0, 0.0, 0.0); let tl = self.d[0] - 1;
        for r in 0..2 { for s in 0..self.v { for m in 0..4 { for n in 0..m { let (sm, sn) = (self.nb[s][m], self.nb[s][n]);
            let f = |q: usize| { let a = mul(self.g(r, s, m), self.g(r, sm, n)); let b = mul(self.g(r, s, n), self.g(q, sn, m)); a.iter().zip(&b).map(|(x, y)| x * y).sum::<f64>() };
            if n == 0 && self.t(s) == tl { if self.ina[s] { w += f(r); o += f(1 - r) } } else { p += f(r); np += 1.0 } } } } }
        (o, w, p / np)
    }
}
fn main() {
    let a: Vec<f64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let d = [a[1] as usize, a[2] as usize, a[3] as usize, a[4] as usize]; let ns = a[5] as usize; let th = a[6] as usize;
    let x = [0.0198550717512319, 0.1016667612931866, 0.2372337950418355, 0.4082826787521751]; let w = [0.0506142681451881, 0.1111905172266872, 0.1568533229389436, 0.1813418916891810];
    let pts: Vec<(f64, f64)> = (0..8).map(|i| if i < 4 { (x[i], w[i]) } else { (1.0 - x[7 - i], w[7 - i]) }).collect();
    let next = std::sync::atomic::AtomicUsize::new(0); let out = std::sync::Mutex::new(vec![(0.0, 0.0, 0.0); 8]);
    std::thread::scope(|sc| for _ in 0..th { sc.spawn(|| loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= 8 { break }
        let mut l = L::new(d, pts[i].0, a[0], 77 + i as u64 * 1001 + (a[0] * 1000.0) as u64);
        for k in 0..ns / 5 { l.sweep(k % 2 == 1) }
        let mut b = vec![0.0; 20]; let mut pl = 0.0; for k in 0..ns { l.sweep(false); l.sweep(true); let (o, w, p) = l.meas(); b[k * 20 / ns] += a[0] * (o - w); pl += p }
        let n = ns as f64 / 20.0; let m = b.iter().sum::<f64>() / 20.0 / n; let e = (b.iter().map(|y| (y / n - m).powi(2)).sum::<f64>() / 380.0).sqrt();
        out.lock().unwrap()[i] = (m, e, pl / ns as f64) }); });
    let o = out.into_inner().unwrap(); let (mut s, mut e) = (0.0, 0.0);
    for i in 0..8 { println!("  lambda {:.4}: dlnZ/dlambda = {:.3}({:.3})  plaquette {:.5}", pts[i].0, o[i].0, o[i].1, o[i].2); s -= pts[i].1 * o[i].0; e += (pts[i].1 * o[i].1).powi(2) }
    let ar = (2 * d[2] * d[3]) as f64;
    println!("beta={} T={} slice {}x{}x{} area {}: S2 = {:.3}({:.3})  per area {:.4}({:.4})", a[0], d[0], d[1], d[2], d[3], ar, s, e.sqrt(), s / ar, e.sqrt() / ar);
}
