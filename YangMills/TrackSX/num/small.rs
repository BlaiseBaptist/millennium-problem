// Serial engine for small slices: columns in parallel. Included after net.rs.
pub fn par<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> { let nx = std::sync::atomic::AtomicUsize::new(0); let r = std::sync::Mutex::new(Vec::with_capacity(n));
    std::thread::scope(|s| { for _ in 0..4 { s.spawn(|| loop { let i = nx.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break; } let y = f(i); r.lock().unwrap().push((i, y)); }); } });
    let mut v = r.into_inner().unwrap(); v.sort_by_key(|x| x.0); v.into_iter().map(|x| x.1).collect() }
pub type Sh = Vec<(Key, f64)>;
fn merge(v: &mut Sh, thr: f64) -> f64 { v.sort_unstable_by_key(|x| x.0); let mut w = 0; let mut i = 0; let mut d = 0.0; while i < v.len() { let k = v[i].0; let mut a = 0.0; while i < v.len() && v[i].0 == k { a += v[i].1; i += 1; } if a.abs() < thr { d += a * a; } else { v[w] = (k, a); w += 1; } } v.truncate(w); d }
pub fn n2(v: &Sh) -> f64 { v.iter().map(|x| x.1 * x.1).sum() }
// sum_J c_J chi_J on plaquette p; second value bounds the l2 norm of all that was dropped
pub fn weight(g: &Graph, fc: &Fac, p: usize, x: Sh, c: &[f64], thr: f64) -> (Sh, f64) {
    let xn = n2(&x).sqrt(); let mut acc: Sh = x.iter().map(|&(k, a)| (k, a * c[0])).collect(); let mut e = 0.0; let (mut a, mut ea) = (x, 0.0f64); let mut b: Option<(Sh, f64)> = None;
    for j in 1..c.len() { let rest: f64 = (j..c.len()).map(|i| c[i].abs() * (i + 1) as f64).sum::<f64>() * xn; if rest < thr { e += rest; break; } if c[j] == 0.0 && c[j..].iter().all(|x| *x == 0.0) { break; }
        let mut y: Sh = vec![]; let mut ov = 0.0; for &(k, z) in &a { if chi(g, fc, p, k, &mut |l, f| y.push((l, z * f))) { ov += z * z; } }
        let eb = if let Some((z, eb)) = &b { y.extend(z.iter().map(|&(k, q)| (k, -q))); *eb } else { 0.0 }; let d = merge(&mut y, 0.3 * thr / c[j].abs().max(1e-9));
        let ey = 2.0 * ea + eb + d.sqrt() + 2.0 * ov.sqrt(); e += c[j].abs() * ey; acc.extend(y.iter().map(|&(k, q)| (k, q * c[j]))); b = Some((a, ea)); a = y; ea = ey; }
    let d = merge(&mut acc, thr); (acc, e + d.sqrt())
}
fn merge_w(v: &mut Sh, wt: &dyn Fn(Key) -> f64, thr: f64) -> f64 { v.sort_unstable_by_key(|x| x.0); let mut w = 0; let mut i = 0; let mut d = 0.0; while i < v.len() { let k = v[i].0; let mut a = 0.0; while i < v.len() && v[i].0 == k { a += v[i].1; i += 1; } let q = a.abs() * wt(k); if q < thr { d += q * q; } else { v[w] = (k, a); w += 1; } } v.truncate(w); d }
// the same with a weight in the drop rule; the error is then the weighted norm |W r|: sum_J c_J chi_J on plaquette p; second value bounds the l2 norm of all that was dropped
pub fn weight_w(g: &Graph, fc: &Fac, p: usize, x: Sh, c: &[f64], thr: f64, wt: &dyn Fn(Key) -> f64) -> (Sh, f64) {
    let xn = n2(&x).sqrt(); let mut acc: Sh = x.iter().map(|&(k, a)| (k, a * c[0])).collect(); let mut e = 0.0; let (mut a, mut ea) = (x, 0.0f64); let mut b: Option<(Sh, f64)> = None;
    for j in 1..c.len() { let rest: f64 = (j..c.len()).map(|i| c[i].abs() * (i + 1) as f64).sum::<f64>() * xn; if rest < thr { e += rest; break; } if c[j] == 0.0 && c[j..].iter().all(|x| *x == 0.0) { break; }
        let mut y: Sh = vec![]; let mut ov = 0.0; for &(k, z) in &a { if chi(g, fc, p, k, &mut |l, f| y.push((l, z * f))) { ov += z * z; } }
        let eb = if let Some((z, eb)) = &b { y.extend(z.iter().map(|&(k, q)| (k, -q))); *eb } else { 0.0 }; let d = merge_w(&mut y, wt, 0.3 * thr / c[j].abs().max(1e-9));
        let ey = 2.0 * ea + eb + d.sqrt() + 2.0 * ov.sqrt(); e += c[j].abs() * ey; acc.extend(y.iter().map(|&(k, q)| (k, q * c[j]))); b = Some((a, ea)); a = y; ea = ey; }
    let d = merge_w(&mut acc, wt, thr); (acc, e + d.sqrt())
}
pub fn enumerate(g: &Graph, cost: &[f64], cut: f64) -> Vec<(Key, f64)> {
    let mut out = vec![]; let mut l = vec![0i32; g.ne]; let mut ta: Vec<Vec<[usize; 3]>> = vec![vec![]; g.ne]; for t in &g.tri { ta[*t.iter().max().unwrap()].push(*t); }
    // two-valent vertices: labels equal (only for graphs whose vertices have two legs)
    fn rec(g: &Graph, e: usize, l: &mut Vec<i32>, c: f64, cost: &[f64], cut: f64, ta: &Vec<Vec<[usize; 3]>>, out: &mut Vec<(Key, f64)>) {
        if e == g.ne { out.push((g.pack(l), c)); return; }
        for x in 0..=7i32 { let c2 = if e < g.nl { c + cost[x as usize] } else { c }; if c2 > cut { break; } if e >= g.nl { let (p, q) = g.vpair[e - g.nl]; if (l[p] + l[q] + x) % 2 != 0 { continue; } }
            l[e] = x; if ta[e].iter().all(|t| { let (a, b, d) = (l[t[0]], l[t[1]], l[t[2]]); (a + b + d) % 2 == 0 && a + b >= d && a + d >= b && b + d >= a }) { rec(g, e + 1, l, c2, cost, cut, ta, out); } } l[e] = 0; }
    rec(g, 0, &mut l, 0.0, cost, cut, &ta, &mut out); out
}
pub fn sector(g: &Graph, k: Key) -> usize { let mut e = 0; for q in 0..g.dims.len() { if !g.per[q] { continue; } let par: i32 = (0..g.nl).filter(|&l| g.ldir[l] == q && coords(g.lpos[l], &g.dims)[q] == 0).map(|l| g.get(k, l)).sum(); if par % 2 != 0 { e |= 1 << q; } } e }
pub fn twisted(g: &Graph, p: usize, pl: (usize, usize)) -> bool { let c = coords(g.ppos[p], &g.dims); g.ptype[p] == pl && c[pl.0] == 0 && c[pl.1] == 0 }
pub fn mul(x: &Vec<f64>, y: &Vec<f64>, d: usize) -> Vec<f64> { par(d, |i| { let mut o = vec![0.0; d]; for k in 0..d { let v = x[i * d + k]; if v != 0.0 { for j in 0..d { o[j] += v * y[k * d + j]; } } } o }).concat() }
// per sector: tr T^2, tr T^4 of the matrix cut to cost <= cut (floating point, lower estimates of the true traces up to drops)
pub struct Tr { pub t2: Vec<f64>, pub t4: Vec<f64>, pub dim: usize, pub drop: f64, pub m00: f64 }
pub fn traces(g: &Graph, fc: &Fac, w: &dyn Fn(usize) -> Vec<f64>, u: &[f64], cut: f64, thr: f64) -> Tr {
    let cost: Vec<f64> = u.iter().map(|x| -x.ln()).collect(); let st = enumerate(g, &cost, cut); let d = st.len(); let ix: HashMap<Key, usize> = st.iter().enumerate().map(|(i, s)| (s.0, i)).collect(); let ws: Vec<Vec<f64>> = (0..g.plaq.len()).map(|p| w(p)).collect();
    // links finished after plaquette p get their factor K^1/2 at once; states whose finished links already cost more than the cut cannot come back
    let np = g.plaq.len(); let mut last = vec![0; g.nl]; for p in 0..np { for &l in &g.plinks[p] { last[l] = p; } }
    let fin: Vec<Vec<usize>> = (0..np).map(|p| (0..g.nl).filter(|&l| last[l] == p).collect()).collect(); let done: Vec<Vec<usize>> = (0..np).map(|p| (0..g.nl).filter(|&l| last[l] <= p).collect()).collect(); let uh: Vec<f64> = u.iter().map(|x| x.sqrt()).collect();
    let rows = par(d, |i| { let mut v = vec![(st[i].0, (-st[i].1 / 2.0).exp())]; let mut e = 0.0; for p in 0..np { let r = weight(g, fc, p, v, &ws[p], thr); v = r.0; e += r.1;
            v.retain(|x| done[p].iter().map(|&l| cost[g.get(x.0, l) as usize]).sum::<f64>() <= cut + 1e-9); let mut dd = 0.0; for x in v.iter_mut() { for &l in &fin[p] { x.1 *= uh[g.get(x.0, l) as usize]; } } v.retain(|x| if x.1.abs() < thr { dd += x.1 * x.1; false } else { true }); e += dd.sqrt(); }
        let mut o = vec![0.0; d]; for (k, x) in &v { if let Some(&j) = ix.get(k) { o[j] = *x; } } (o, e) });
    let drop = rows.iter().map(|r| r.1).fold(0.0, f64::max); let m: Vec<f64> = rows.into_iter().flat_map(|r| r.0).collect(); let m2 = mul(&m, &m, d); let mut t = Tr { t2: vec![0.0; 1 << g.dims.len()], t4: vec![0.0; 1 << g.dims.len()], dim: d, drop, m00: m[ix[&0] * d + ix[&0]] };
    for i in 0..d { let s = sector(g, st[i].0); for j in 0..d { t.t2[s] += m[i * d + j].powi(2); t.t4[s] += m2[i * d + j].powi(2); } } t
}
