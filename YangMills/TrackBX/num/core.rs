// Track BX. Rigorous plaquette action on spin network vectors. Included after net.rs.
// Every amplitude is a ball (a, r): the exact number is within r of a. Everything dropped goes into an l2 error.
pub const EPS: f64 = 2.3e-16; const UP: f64 = 1.0 + 1e-13;
#[derive(Clone, Copy)] pub struct Ent { pub k: Key, pub a: f64, pub r: f64 }
pub type Vecb = Vec<Ent>;
pub const J: usize = 14; pub const DM: usize = 64; pub const NTH: usize = 24;
pub fn theta(i: usize) -> f64 { 0.125 * i as f64 }
// coefficients c_j = (j+1) u_j of one plaquette weight, enclosed: value and radius; the terms j > J are bounded by tail()
#[derive(Clone)] pub struct Wt { pub c: Vec<f64>, pub r: Vec<f64> }
// weight exp(b chi/2) / c0(b): u_j = I_{j+1}(b) / I_1(b)
pub fn wilson(b: f64) -> Wt { let i1 = bessel(1, b); let c: Vec<f64> = (0..=J).map(|j| (j + 1) as f64 * bessel(j as i32 + 1, b) / i1).collect(); let r = c.iter().map(|x| x * 1e-13).collect(); Wt { c, r } }
impl Wt { pub fn up(&self, j: usize) -> f64 { self.c[j].abs() + self.r[j] }
    // sum_{j >= i} c_j (j-i+1) e^{t (j-i)} with the terms beyond J bounded by a geometric series (c_{j+1}/c_j decreases: ratio below 1/16 at J for b <= 2.2)
    pub fn part(&self, i: usize, t: f64) -> f64 { let mut s = 0.0; for j in i..=J { s += self.up(j) * (j - i + 1) as f64 * (t * (j - i) as f64).exp(); } let q = t.exp() / 14.0; if q < 0.9 { let l = self.up(J) * (J + 1) as f64 * (t * J as f64).exp(); s += 4.0 * l * q / (1.0 - q).powi(2); } else { return f64::INFINITY; } s * UP }
    // sum_{j >= i} c_j (j+1) e^{t j}
    pub fn whole(&self, i: usize, t: f64) -> f64 { let mut s = 0.0; for j in i..=J { s += self.up(j) * (j + 1) as f64 * (t * j as f64).exp(); } let q = t.exp() / 14.0; if q < 0.9 { let l = self.up(J) * (J + 1) as f64 * (t * J as f64).exp(); s += 4.0 * l * q / (1.0 - q).powi(2); } else { return f64::INFINITY; } s * UP } }
// merge equal keys, keeping balls; no dropping
fn sort_merge(v: &mut Vecb) { v.sort_unstable_by_key(|x| x.k); let mut w = 0; let mut i = 0; while i < v.len() { let k = v[i].k; let (mut a, mut r) = (v[i].a, v[i].r); i += 1; while i < v.len() && v[i].k == k { a += v[i].a; r = (r + v[i].r + a.abs() * EPS) * UP; i += 1; } v[w] = Ent { k, a, r }; w += 1; } v.truncate(w); }
pub struct Tab { pub lev: Vec<Vec<f64>>, pub whole: Vec<Vec<f64>>, pub end: Vec<f64> } // weights W[level][D]
// kap: how much of |label - target| one unit of flux of this plaquette can repair; rest: product over later plaquettes for each theta
pub fn tab(w: &Wt, kap: f64, rest: &[f64]) -> Tab {
    let mn = |f: &dyn Fn(f64) -> f64, d: usize| -> f64 { let mut b = f64::INFINITY; for i in 0..NTH { if rest[i].is_infinite() { continue; } let t = theta(i); let x = (-t * d as f64).exp() * f(kap * t) * rest[i]; if x < b { b = x; } } b * UP };
    Tab { lev: (0..=J + 1).map(|i| (0..DM).map(|d| if i <= J { mn(&|t| w.part(i, t), d) } else { f64::INFINITY }).collect()).collect(), whole: (0..=J).map(|i| (0..DM).map(|d| mn(&|t| w.whole(i, t), d)).collect()).collect(), end: (0..DM).map(|d| mn(&|_| 1.0, d)).collect() }
}
#[inline] pub fn dist(g: &Graph, k: Key, open: &[(usize, i32)]) -> usize { let mut d = 0; for &(l, n) in open { d += (g.get(k, l) - n).unsigned_abs() as usize; } d.min(DM - 1) }
// weighted norm of what is dropped: sum over D of W(D) * |part with distance D|
struct Drop { d: [f64; DM] } impl Drop { fn new() -> Drop { Drop { d: [0.0; DM] } } fn sum(&self, w: &[f64]) -> f64 { let mut s = 0.0; for i in 0..DM { if self.d[i] > 0.0 { s += w[i] * self.d[i].sqrt(); } } s * UP } }
fn filter(g: &Graph, v: &mut Vecb, open: &[(usize, i32)], w: &[f64], thr: f64) -> f64 { let mut dr = Drop::new(); v.retain(|x| { let d = dist(g, x.k, open); let q = x.a.abs() + x.r; if q * w[d] < thr { dr.d[d] += q * q * UP; false } else { true } }); dr.sum(w) }
// y = sum_j c_j chi_j(plaquette p) x. open: links still to be finished (after all plaquettes) with their target labels. tag is xored on odd j. Returns y and the weighted error.
pub fn act(g: &Graph, fc: &Fac, p: usize, x: Vecb, w: &Wt, t: &Tab, open: &[(usize, i32)], tag: Key, thr: f64) -> (Vecb, f64) {
    let mut xd = [0.0f64; DM]; for e in &x { let q = e.a.abs() + e.r; xd[dist(g, e.k, open)] += q * q * UP; }
    let mut acc: Vecb = x.iter().map(|e| { let a = e.a * w.c[0]; Ent { k: e.k, a, r: (e.r * w.up(0) + e.a.abs() * w.r[0] + a.abs() * EPS) * UP } }).collect(); let mut err = 0.0; let mut a = x; let mut b: Option<Vecb> = None;
    for j in 1..=J + 1 {
        let rest: f64 = if j > J { let mut s = 0.0; for d in 0..DM { if xd[d] > 0.0 { let l = t.whole[J][d]; s += l * xd[d].sqrt(); } } s } else { let mut s = 0.0; for d in 0..DM { if xd[d] > 0.0 { s += t.whole[j][d] * xd[d].sqrt(); } } s };
        if rest < thr || j > J { err += rest; break; }
        let mut y: Vecb = Vec::with_capacity(a.len() * 8); let mut ov = Drop::new();
        for e in &a { let o = chi(g, fc, p, e.k, &mut |l, f| { let z = e.a * f; y.push(Ent { k: l ^ tag, a: z, r: (e.r * f.abs() + z.abs() * 100.0 * EPS) * UP }); }); if o { let q = 2.0 * (e.a.abs() + e.r); ov.d[dist(g, e.k, open).saturating_sub(2)] += q * q * UP; } }
        if let Some(z) = &b { y.extend(z.iter().map(|e| Ent { k: e.k, a: -e.a, r: e.r })); }
        sort_merge(&mut y); err += ov.sum(&t.lev[j]); err += filter(g, &mut y, open, &t.lev[j], 0.5 * thr);
        for e in &y { let z = e.a * w.c[j]; acc.push(Ent { k: e.k, a: z, r: (e.r * w.up(j) + e.a.abs() * w.r[j] + z.abs() * EPS) * UP }); }
        b = Some(a); a = y;
    }
    sort_merge(&mut acc); err += filter(g, &mut acc, open, &t.end, thr); (acc, err * UP)
}
pub fn norm(v: &Vecb) -> f64 { (v.iter().map(|x| { let q = x.a.abs() + x.r; q * q }).sum::<f64>() * (1.0 + 1e-10)).sqrt() * UP }
pub fn radn(v: &Vecb) -> f64 { (v.iter().map(|x| x.r * x.r).sum::<f64>() * (1.0 + 1e-10)).sqrt() * UP }
pub fn pari<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> { let nx = std::sync::atomic::AtomicUsize::new(0); let r = std::sync::Mutex::new(Vec::with_capacity(n));
    std::thread::scope(|s| { for _ in 0..3 { s.spawn(|| loop { let i = nx.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break; } let y = f(i); r.lock().unwrap().push((i, y)); }); } });
    let mut v = r.into_inner().unwrap(); v.sort_by_key(|x| x.0); v.into_iter().map(|x| x.1).collect() }
