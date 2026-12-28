// Track WG calibration: best witness and a one-parameter trial witness on rings of N rotors, O(2) and O(3).
//   H = (g2/2) sum C_i - (1/g2) sum n_i.n_{i+1},   box test shape: time T = N/2, cross-section N.
//   Z(T) = tr exp(-T(H-E0)),  D = 2 log Z(T) - log Z(2T),  q_best = 1/Z(T) (vacuum weight).
//   Trial vacuum psi_a = exp(a sum n.n')|const>,  q_trial = max_a <psi|exp(-T(H-E0))|psi>/(Z <psi|psi>).
//   u = 2 N E1/(n-1): running coupling (equals g2 for a rigid rotor).
//
// CRITERIA, fixed before the first run.
//  C0 (check)  -log q_best <= D <= -2 log q_best, and q_trial <= q_best, at every point; results stable in the cutoff.
//  C1 (the lens has content) at matched u the ratio q_trial/q_best differs between O(2) and O(3) by more than 0.05.
//     Otherwise the witness has the same form in both and only the change of u with N tells them apart.
//  C2 (known physics) u grows with N for O(3), and is flat within lattice errors for O(2) at small g2.
// Build: rustc -O ring.rs
type V = Vec<f64>;
struct Loc { d: usize, m: Vec<i64>, cas: V, ops: Vec<(f64, Vec<V>, Vec<V>)> }
fn tr(a: &Vec<V>) -> Vec<V> { let n = a.len(); (0..n).map(|i| (0..n).map(|j| a[j][i]).collect()).collect() }
fn o2(k: i64) -> Loc {
    let d = (2 * k + 1) as usize; let mut r = vec![vec![0.0; d]; d];
    for i in 0..d - 1 { r[i + 1][i] = 1.0 }
    let t = tr(&r);
    Loc { d, m: (-k..=k).collect(), cas: (-k..=k).map(|m| (m * m) as f64).collect(), ops: vec![(0.5, r.clone(), t.clone()), (0.5, t, r)] }
}
fn o3(k: i64) -> Loc {
    let mut s = vec![]; for l in 0..=k { for m in -l..=l { s.push((l, m)) } }
    let d = s.len(); let ix = |l: i64, m: i64| s.iter().position(|&x| x == (l, m));
    let a = |l: i64, m: i64| (((l * l - m * m) as f64) / ((4 * l * l - 1) as f64)).max(0.0).sqrt();
    let b = |l: i64, m: i64| ((((l + m) * (l + m - 1)) as f64) / ((4 * l * l - 1) as f64)).max(0.0).sqrt();
    let mut z = vec![vec![0.0; d]; d]; let mut p = z.clone();
    for (j, &(l, m)) in s.iter().enumerate() {
        if let Some(i) = ix(l + 1, m) { z[i][j] = a(l + 1, m); z[j][i] = z[i][j] }
        if let Some(i) = ix(l + 1, m + 1) { p[i][j] = -b(l + 1, m + 1) }
        if l > 0 { if let Some(i) = ix(l - 1, m + 1) { p[i][j] = b(l, -m) } }
    }
    let t = tr(&p);
    // check x^2+y^2+z^2 = 1 on the constant and on l = 1
    if k >= 2 { for j in 0..4 { let mut v = 0.0; for i in 0..d { v += z[i][j] * z[i][j] + 0.5 * (p[i][j] * p[i][j] + p[j][i] * p[j][i]) } assert!((v - 1.0).abs() < 1e-12, "norm {}", v) } }
    Loc { d, m: s.iter().map(|x| x.1).collect(), cas: s.iter().map(|x| (x.0 * (x.0 + 1)) as f64).collect(), ops: vec![(1.0, z.clone(), z), (0.5, p.clone(), t.clone()), (0.5, t, p)] }
}
// sparse rows for the sector: diag = sum C, off = sum n.n'
struct Sec { n: usize, cas: V, st: Vec<usize>, col: Vec<u32>, val: V, zero: Option<usize> }
fn sector(l: &Loc, n: usize, mt: i64) -> Sec {
    let tot = l.d.pow(n as u32); let mut map = vec![u32::MAX; tot]; let mut list = vec![];
    for s in 0..tot { let (mut x, mut m) = (s, 0); for _ in 0..n { m += l.m[x % l.d]; x /= l.d } if m == mt { map[s] = list.len() as u32; list.push(s) } }
    let d = l.d; let mut bond: Vec<Vec<(usize, usize, f64)>> = vec![vec![]; d * d];
    for i in 0..d { for j in 0..d { for a in 0..d { for b in 0..d { let v: f64 = l.ops.iter().map(|(c, p, q)| c * p[a][i] * q[b][j]).sum(); if v.abs() > 1e-14 { bond[i * d + j].push((a, b, v)) } } } } }
    let (mut st, mut col, mut val, mut cas) = (vec![0], vec![], vec![], vec![]);
    for &s in &list {
        let dg: Vec<usize> = (0..n).map(|k| s / d.pow(k as u32) % d).collect(); cas.push(dg.iter().map(|&x| l.cas[x]).sum());
        for k in 0..n { let k2 = (k + 1) % n; let (p, p2) = (d.pow(k as u32), d.pow(k2 as u32));
            for &(a, b, v) in &bond[dg[k] * d + dg[k2]] { let t = s - dg[k] * p - dg[k2] * p2 + a * p + b * p2; col.push(map[t]); val.push(v) } }
        st.push(col.len());
    }
    Sec { n: list.len(), cas, st, col, val, zero: if mt == 0 { list.iter().position(|&s| { let mut x = s; (0..n).all(|_| { let y = x % d; x /= d; l.cas[y] == 0.0 }) }) } else { None } }
}
impl Sec {
    fn hop(&self, x: &V) -> V { (0..self.n).map(|i| { let mut s = 0.0; for k in self.st[i]..self.st[i + 1] { s += self.val[k] * x[self.col[k] as usize] } s }).collect() }
    fn h(&self, x: &V, g: f64) -> V { let mut y = self.hop(x); for i in 0..self.n { y[i] = 0.5 * g * self.cas[i] * x[i] - y[i] / g } y }
}
fn dot(a: &V, b: &V) -> f64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }
fn orth(b: &mut Vec<V>) { for i in 0..b.len() { for _ in 0..2 { for j in 0..i { let c = dot(&b[i], &b[j]); let (p, q) = b.split_at_mut(i); for (x, y) in q[0].iter_mut().zip(&p[j]) { *x -= c * y } } } let c = dot(&b[i], &b[i]).sqrt(); for x in b[i].iter_mut() { *x /= c } } }
fn jacobi(a: &mut Vec<V>) -> (V, Vec<V>) { // columns of v are eigenvectors
    let n = a.len(); let mut v = vec![vec![0.0; n]; n]; for i in 0..n { v[i][i] = 1.0 }
    for _ in 0..30 { let mut off = 0.0; for p in 0..n { for q in p + 1..n { let x = a[p][q]; off += x * x; if x.abs() < 1e-15 { continue }
        let t = { let h = (a[q][q] - a[p][p]) / (2.0 * x); h.signum() / (h.abs() + (h * h + 1.0).sqrt()) }; let t = if a[q][q] == a[p][p] { 1.0 } else { t }; let c = 1.0 / (t * t + 1.0).sqrt(); let s = t * c;
        for k in 0..n { let (y, z) = (a[k][p], a[k][q]); a[k][p] = c * y - s * z; a[k][q] = s * y + c * z }
        for k in 0..n { let (y, z) = (a[p][k], a[q][k]); a[p][k] = c * y - s * z; a[q][k] = s * y + c * z }
        for k in 0..n { let (y, z) = (v[k][p], v[k][q]); v[k][p] = c * y - s * z; v[k][q] = s * y + c * z } } } if off < 1e-20 { break } }
    ((0..n).map(|i| a[i][i]).collect(), v)
}
fn eig(s: &Sec, g: f64, n: usize, want: usize, cmax: f64) -> (V, Vec<V>) {
    let nb = want.min(s.n); let mut r = 88172645463325252u64; let mut rnd = || { r ^= r << 13; r ^= r >> 7; r ^= r << 17; (r as f64) / (u64::MAX as f64) - 0.5 };
    let mut b: Vec<V> = (0..nb).map(|_| (0..s.n).map(|_| rnd()).collect()).collect(); orth(&mut b);
    let top = n as f64 * (0.5 * g * cmax + 1.0 / g) + 0.1; let mut ev: V = vec![]; let its = if nb == s.n { 1 } else { 9 };
    for it in 0..its {
        if it > 0 { let lo = ev[nb - 1]; let (c, e) = ((top + lo) / 2.0, (top - lo) / 2.0);
            for x in b.iter_mut() { let mut p = x.clone(); let mut y = s.h(&p, g); for i in 0..s.n { y[i] = (y[i] - c * p[i]) / e }
                for _ in 0..14 { let hy = s.h(&y, g); for i in 0..s.n { let z = 2.0 * (hy[i] - c * y[i]) / e - p[i]; p[i] = y[i]; y[i] = z } } *x = y }
            orth(&mut b) }
        let hb: Vec<V> = b.iter().map(|x| s.h(x, g)).collect(); let mut a: Vec<V> = (0..nb).map(|i| (0..nb).map(|j| 0.5 * (dot(&b[i], &hb[j]) + dot(&b[j], &hb[i]))).collect()).collect();
        let (w, v) = jacobi(&mut a); let mut o: Vec<usize> = (0..nb).collect(); o.sort_by(|&i, &j| w[i].partial_cmp(&w[j]).unwrap());
        b = o.iter().map(|&k| { let mut x = vec![0.0; s.n]; for i in 0..nb { for t in 0..s.n { x[t] += v[i][k] * b[i][t] } } x }).collect(); ev = o.iter().map(|&k| w[k]).collect();
    }
    (ev, b)
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (on, k, n, g): (i64, i64, usize, f64) = (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
    let want: usize = a[5].parse().unwrap(); let l = if on == 2 { o2(k) } else { o3(k) }; let cm = l.cas.iter().cloned().fold(0.0, f64::max); let t = n as f64 / 2.0;
    let (mut z1, mut z2, mut tail, mut e0, mut e1) = (0.0, 0.0, 0.0f64, 0.0, 0.0); let mut tr = (0.0, 0.0, 0.0);
    for m in 0..=7i64 {
        let s = sector(&l, n, m); if s.n == 0 { break } let (e, b) = eig(&s, g, n, want, cm); if m == 0 { e0 = e[0] } if m == 1 { e1 = e[0] }
        let mu = if m == 0 { 1.0 } else { 2.0 }; for x in &e { z1 += mu * (-t * (x - e0)).exp(); z2 += mu * (-2.0 * t * (x - e0)).exp() }
        if s.n > e.len() { tail = tail.max((-t * (e[e.len() - 1] - e0)).exp()) }
        if m == 0 { let mut p = vec![0.0; s.n]; p[s.zero.unwrap()] = 1.0; let da = 0.05;
            for i in 0..80 { let q: f64 = b.iter().zip(&e).map(|(v, x)| (-t * (x - e0)).exp() * dot(v, &p).powi(2)).sum::<f64>() / dot(&p, &p); let o = dot(&b[0], &p).powi(2) / dot(&p, &p); if q > tr.0 { tr = (q, i as f64 * da, o) }
                let mut term = p.clone(); for j in 1..12 { term = s.hop(&term); for x in term.iter_mut() { *x *= da / j as f64 } for i in 0..s.n { p[i] += term[i] } } } }
    }
    let d = 2.0 * z1.ln() - z2.ln(); let qb = 1.0 / z1; let qt = tr.0 / z1;
    println!("O({}) cut {} N {} g2 {:.2} | u {:.4} D {:.4} q_best {:.4} -log {:.4} | a {:.2} q_trial {:.4} ratio {:.4} overlap {:.4} | last weight {:.0e} C0 {}", on, k, n, g, 2.0 * n as f64 * (e1 - e0) / (on - 1) as f64, d, qb, -qb.ln(), tr.1, qt, qt / qb, tr.2, tail, -qb.ln() <= d + 1e-9 && d <= -2.0 * qb.ln() + 1e-9 && qt <= qb + 1e-9);
}
