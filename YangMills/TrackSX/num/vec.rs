// Sharded sparse vectors and the action of one plaquette weight. Included after net.rs.
pub const NT: usize = 4; pub const NS: usize = 512;
#[inline] fn shard(k: Key) -> usize { let x = (k as u64) ^ ((k >> 64) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15); (x.wrapping_mul(0xD6E8_FEB8_6659_FD93) >> 55) as usize }
pub type Sh = Vec<(Key, f64)>;
#[derive(Clone)] pub struct SV { pub s: Vec<Sh> }
impl SV { pub fn unit(k: Key) -> SV { let mut s = vec![vec![]; NS]; s[shard(k)].push((k, 1.0)); SV { s } } pub fn len(&self) -> usize { self.s.iter().map(|x| x.len()).sum() }
    pub fn norm2(&self) -> f64 { self.s.iter().map(|x| x.iter().map(|y| y.1 * y.1).sum::<f64>()).sum() } }
fn par<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> { let nx = std::sync::atomic::AtomicUsize::new(0); let r = std::sync::Mutex::new(Vec::with_capacity(n));
    std::thread::scope(|s| { for _ in 0..NT { s.spawn(|| loop { let i = nx.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break; } let y = f(i); r.lock().unwrap().push((i, y)); }); } });
    let mut v = r.into_inner().unwrap(); v.sort_by_key(|x| x.0); v.into_iter().map(|x| x.1).collect() }
fn sortmerge(v: &mut Sh) { v.sort_unstable_by_key(|x| x.0); let mut w = 0; let mut i = 0; while i < v.len() { let k = v[i].0; let mut a = 0.0; while i < v.len() && v[i].0 == k { a += v[i].1; i += 1; } v[w] = (k, a); w += 1; } v.truncate(w); }
// y = chi x - z ; entries below thr are dropped, returns norm^2 dropped. tagbit is flipped by chi when tag != 0.
pub fn chi_vec(g: &Graph, fc: &Fac, p: usize, x: &SV, z: Option<&SV>, tag: Key, thr: f64, wt: &(dyn Fn(Key) -> f64 + Sync)) -> (SV, f64) {
    // a loop label that would pass 7 is dropped; the dropped part has norm at most 2 |x restricted to such states|
    let parts: Vec<(Vec<Sh>, f64)> = par(64, |c| { let mut ovn = 0.0; let mut o: Vec<Sh> = vec![vec![]; NS]; for s in (c * NS / 64)..((c + 1) * NS / 64) { for &(k, a) in &x.s[s] { let ov = chi(g, fc, p, k, &mut |l, f| { let l = l ^ tag; o[shard(l)].push((l, a * f)); }); if ov { ovn += a * a; } } } (o, ovn) });
    let r = par(NS, |s| { let mut v: Sh = Vec::with_capacity(parts.iter().map(|q| q.0[s].len()).sum()); for q in &parts { v.extend_from_slice(&q.0[s]); } if let Some(z) = z { v.extend(z.s[s].iter().map(|&(k, a)| (k, -a))); } sortmerge(&mut v);
        let mut d = 0.0; v.retain(|&(k, a)| { let q = a.abs(); if q < thr { d += q * q; return false; } let q = q * wt(k); if q < thr { d += q * q; false } else { true } }); v.shrink_to_fit(); (v, d) });
    let d: f64 = r.iter().map(|x| x.1).sum(); let ov: f64 = parts.iter().map(|q| q.1).sum(); let d = (d.sqrt() + 2.0 * ov.sqrt()).powi(2); (SV { s: r.into_iter().map(|x| x.0).collect() }, d)
}
// y = sum_J c_J chi_J x with c_J = (J+1) u_J. Returns y and a bound of the l2 norm of everything dropped.
pub fn weight_vec(g: &Graph, fc: &Fac, p: usize, x: SV, c: &[f64], tag: Key, thr: f64, wt: &(dyn Fn(Key) -> f64 + Sync)) -> (SV, f64) {
    let xn = x.norm2().sqrt(); let mut acc = SV { s: x.s.iter().map(|v| v.iter().map(|&(k, a)| (k, a * c[0])).collect()).collect() }; let mut e = 0.0;
    let (mut a, mut ea) = (x, 0.0f64); let mut b: Option<(SV, f64)> = None; // a = chi_{J-1} x, b = chi_{J-2} x
    for j in 1..c.len() {
        // skip the remaining terms when their norm is negligible: |chi_J x| <= (J+1)|x|
        let rest: f64 = (j..c.len()).map(|i| c[i] * (i + 1) as f64).sum::<f64>() * xn; if rest < thr { e += rest; break; }
        let (y, d) = chi_vec(g, fc, p, &a, b.as_ref().map(|q| &q.0), tag, thr / c[j] * 0.3, wt); let ey = 2.0 * ea + b.as_ref().map_or(0.0, |q| q.1) + d.sqrt();
        acc = SV { s: par(NS, |s| { let (u, w) = (&acc.s[s], &y.s[s]); let mut o = Vec::with_capacity(u.len() + w.len()); let (mut i, mut k) = (0, 0);
            while i < u.len() || k < w.len() { if k == w.len() || (i < u.len() && u[i].0 < w[k].0) { o.push(u[i]); i += 1; } else if i == u.len() || w[k].0 < u[i].0 { o.push((w[k].0, w[k].1 * c[j])); k += 1; } else { o.push((u[i].0, u[i].1 + c[j] * w[k].1)); i += 1; k += 1; } } o }) };
        e += c[j] * ey; b = Some((a, ea)); a = y; ea = ey;
    }
    (acc, e)
}
