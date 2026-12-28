// Track TR: exact values by methods that share no code with tr.rs. rustc -O check.rs
// Ising: Kaufman's formula, D(L) = 2 ln Z(L x 2L) - ln Z(2L x 2L).
// O(N) with f = 1 + c N s.s' (one representation kept): explicit components, transfer matrix on a ring of 4 sites,
// output 2 ln Z(4x4) - ln Z(4x8), which is what `tr run oN t c 2 ...` computes.
use std::f64::consts::PI;
fn ising(k: f64, l: usize) -> f64 {
    let n = 2 * l;
    let g = |r: usize| if r == 0 { 2.0 * k + k.tanh().ln() } else { ((2.0 * k).cosh().powi(2) / (2.0 * k).sinh() - (PI * r as f64 / n as f64).cos()).acosh() };
    let lz = |m: usize| { // without the prefactor (2 sinh 2K)^(nm/2)/2, which contributes ln(1/2) to D
        let mut t = vec![];
        for (par, sg) in [(1, 1.0), (1, -1.0), (0, 1.0), (0, -1.0)] {
            let (mut s, mut sign) = (0.0, 1.0);
            for j in 0..n { let x = m as f64 * g(2 * j + par) / 2.0; let v = x.exp() + sg * (-x).exp(); s += v.abs().ln(); sign *= v.signum() }
            t.push((s, sign)) }
        let mx = t.iter().map(|x| x.0).fold(f64::MIN, f64::max);
        mx + t.iter().map(|x| x.1 * (x.0 - mx).exp()).sum::<f64>().ln() };
    2.0 * lz(l) - lz(2 * l) + 0.5f64.ln()
}
fn on(nn: usize, c: f64) -> f64 {
    let q = nn + 1; // K_1 = N s.s' // bond states: 0 = trivial, a = component
    let mom = |v: &[usize]| -> f64 { let w: Vec<usize> = v.iter().cloned().filter(|&x| x > 0).collect(); let n = nn as f64; let d = |a: usize, b: usize| if w[a] == w[b] { 1.0 } else { 0.0 };
        n.powf(w.len() as f64 / 2.0) * c.powf(w.len() as f64 / 2.0) * match w.len() { 0 => 1.0, 2 => d(0, 1) / n, 4 => (d(0, 1) * d(2, 3) + d(0, 2) * d(1, 3) + d(0, 3) * d(1, 2)) / (n * (n + 2.0)), _ => 0.0 } };
    let mut t = vec![0.0; q * q * q * q]; for l in 0..q { for u in 0..q { for r in 0..q { for d in 0..q { t[((l * q + u) * q + r) * q + d] = mom(&[l, u, r, d]) } } } }
    let dm = q.pow(4);
    let mut m = vec![0.0; dm * dm];
    for u in 0..dm { for l0 in 0..q { // open the ring at bond l0
        let mut st: Vec<(usize, usize, f64)> = vec![(l0, 0, 1.0)]; // (current bond, d so far)
        let us = [u / q / q / q, u / q / q % q, u / q % q, u % q];
        for s in 0..4 { let mut nx = std::collections::HashMap::new();
            for &(l, dd, v) in &st { for r in 0..q { for d in 0..q { let w = t[((l * q + us[s]) * q + r) * q + d]; if w != 0.0 { *nx.entry((r, dd * q + d)).or_insert(0.0) += v * w } } } }
            st = nx.into_iter().map(|((a, b), v)| (a, b, v)).collect() }
        for (l, d, v) in st { if l == l0 { m[u * dm + d] += v } } } }
    let sq = |a: &Vec<f64>| { let mut o = vec![0.0; dm * dm]; for i in 0..dm { for k in 0..dm { let x = a[i * dm + k]; if x != 0.0 { for j in 0..dm { o[i * dm + j] += x * a[k * dm + j] } } } } o };
    let m2 = sq(&m); let m4 = sq(&m2); let f = |a: &Vec<f64>| a.iter().map(|x| x * x).sum::<f64>().ln(); // symmetric matrices
    2.0 * f(&m2) - f(&m4)
}
fn main() {
    for k in [0.3, 0.36, 0.4, 0.42, 0.440687, 0.46, 0.5, 0.6] { println!("ising K={} {}", k, [4, 8, 16, 32].iter().map(|&l| format!("D({})={:.7}", l, ising(k, l))).collect::<Vec<_>>().join(" ")) }
    for (n, c) in [(2, 0.4), (3, 0.3), (3, 0.5), (4, 0.25), (4, 0.45)] { println!("O({}) c={} D={:.9}", n, c, on(n, c)) }
}
