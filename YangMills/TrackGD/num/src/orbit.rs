// Track GD: the tuned orbit and its polynomial fits. Functions copied unchanged from Track NM's nm.rs (from Track TN), except orbit (quiet, returns the next width).
use std::f64::consts::PI;
pub const K: usize = 12;
#[derive(Clone, Copy, PartialEq)]
#[allow(dead_code)] pub enum Grp { Su2, U1, Z2 }
pub const NT: usize = 4096;
pub fn th(i: usize) -> f64 { (i as f64 + 0.5) * PI / NT as f64 }
// r_j = (c_j/c_1)^4 of f^z
pub fn coefs(g: Grp, lf: &[f64], z: f64) -> Vec<f64> {
    let w: Vec<f64> = lf.iter().map(|x| (z*x).exp()).collect(); let mut r = vec![]; let mut c0 = 1.0;
    // Chebyshev recursion for sin(j t), cos((j-1) t)
    let ct: Vec<f64> = (0..NT).map(|i| 2.0*th(i).cos()).collect();
    let (mut a, mut b): (Vec<f64>, Vec<f64>) = match g { Grp::Su2 => ((0..NT).map(|_| 0.0).collect(), (0..NT).map(|i| th(i).sin()).collect()), _ => ((0..NT).map(|i| th(i).cos()).collect(), vec![1.0; NT]) };
    let m: Vec<f64> = (0..NT).map(|i| if g == Grp::Su2 { w[i]*th(i).sin() } else { w[i] }).collect();
    for j in 1..=500 { let q = j as f64; let mut c: f64 = m.iter().zip(&b).map(|(x, y)| x*y).sum(); if g == Grp::Su2 { c /= q; }
        if j == 1 { c0 = c; } let y = (c/c0).powi(4); r.push(y); if j > 3 && y*q*q*q*q < 1e-17 { break; }
        for i in 0..NT { let n = ct[i]*b[i]-a[i]; a[i] = b[i]; b[i] = n; } } r }
pub fn curv(g: Grp, r: &[f64]) -> f64 { let (mut a, mut b) = (0.0, 0.0); for (i, y) in r.iter().enumerate() {
    if g == Grp::Su2 { let j2 = ((i+1)*(i+1)) as f64; a += y*j2*(j2-1.0)/3.0; b += y*j2; } else { let j = i as f64; let m = if i == 0 { 1.0 } else { 2.0 }; a += m*y*j*j; b += m*y; } } a/b }
pub fn logf(g: Grp, r: &[f64]) -> Vec<f64> { let f = |t: f64| r.iter().enumerate().map(|(i, y)| if g == Grp::Su2 { let j = (i+1) as f64; y*j*(j*t).sin()/t.sin() } else { (if i == 0 { 1.0 } else { 2.0 })*y*(i as f64*t).cos() }).sum::<f64>();
    let m = f(1e-5); (0..NT).map(|i| (f(th(i))/m).max(1e-15).ln()).collect() }
const P: f64 = 51.0/121.0;
pub fn c0() -> f64 { 3.0*PI*PI/11.0 }
pub fn psi(k: f64) -> f64 { c0()*k - P*(1.0+k).ln() }
pub fn pot(k: f64, m: f64) -> f64 { psi(k) + m*((k/(1.0+k)).ln() - 1.0/(3.0+k).ln()) } // beta -> infinity
pub fn solve(y: f64, m: f64) -> f64 { let (mut a, mut c) = (1e-9, 1e3); for _ in 0..200 { let x = 0.5*(a+c); if pot(x, m) > y { c = x } else { a = x } } 0.5*(a+c) }
// orbit from a Wilson start: n steps so that the width after n steps is kt; returns f_n and f_(n+1), and prints
pub fn orbit(g: Grp, m: f64, kt: f64, start: f64) -> (Vec<f64>, Vec<f64>, f64) {
    let n = ((pot(start, m)-pot(kt, m))/2f64.ln()).round() as usize; let b = solve(pot(kt, m)+n as f64*2f64.ln(), m);
    let mut lf: Vec<f64> = (0..NT).map(|i| b*(th(i).cos()-1.0)).collect(); let mut k = b; let mut o = vec![];
    for i in 0..=n { let t = solve(pot(k, m)-2f64.ln(), m); let (mut lo, mut hi) = (0.0, 8.0); for _ in 0..45 { let z = 0.5*(lo+hi); if curv(g, &coefs(g, &lf, z)) > t { hi = z } else { lo = z } }
        let r = coefs(g, &lf, lo); if i == n { o = lf.clone(); }
        lf = logf(g, &r); if i == n && std::env::var("V").is_ok() { println!("  {} M {m} start {b:.3} n {n} kappa {k:.4} -> {t:.4} (reached {:.4}) zeta {lo:.5} margin {:.4}", if g == Grp::Su2 { "su2" } else { "u1" }, curv(g, &r), 2f64.ln()-psi(k)+psi(t)); } k = t; }
    (o, lf, k) }
// weighted least squares in Chebyshev polynomials of x = cos th (nodes uniform in th: nearly orthogonal)
pub fn fit(y: &[f64], w: &[f64]) -> [f64; K] {
    let mut a = [[0.0f64; K + 1]; K];
    for i in 0..NT { let t: Vec<f64> = (0..K).map(|k| (k as f64 * th(i)).cos()).collect();
        for k in 0..K { for l in 0..K { a[k][l] += w[i] * t[k] * t[l]; } a[k][K] += w[i] * t[k] * y[i]; } }
    for k in 0..K { let p = (k..K).max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs())).unwrap(); a.swap(k, p);
        for i in 0..K { if i != k { let q = a[i][k] / a[k][k]; for l in k..=K { a[i][l] -= q * a[k][l]; } } } }
    let mut c = [0.0; K]; for k in 0..K { c[k] = a[k][K] / a[k][k]; } c
}
pub fn cheb(c: &[f64; K], x: f64) -> f64 { let (mut p, mut q) = (0.0, 0.0); for k in (1..K).rev() { let t = 2.0 * x * p - q + c[k]; q = p; p = t; } x * p - q + c[0] }
pub fn deriv(c: &[f64; K]) -> [f64; K] { let mut e = [0.0; K + 2]; for k in (1..K).rev() { e[k - 1] = e[k + 1] + 2.0 * k as f64 * c[k]; } let mut o = [0.0; K]; o.copy_from_slice(&e[..K]); o[0] *= 0.5; o }