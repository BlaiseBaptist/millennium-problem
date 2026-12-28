// Track IS. Step inequality in the 2D nearest neighbour Ising model, exact finite tori (Kaufman).
// D(K,L) = 2 log Z(L x 2L) - log Z(2L x 2L).  Step: D(K,2L) <= D(K',L), tanh K' = tanh(2K)^2.
//
// CRITERIA, fixed before the first run.
//  check : Kaufman against a brute transfer matrix on circumference 2,4,8: relative error of log Z < 1e-11.
//          If this fails nothing below counts.
//  PASS  : at a point (K,L): D(K,2L) - D(K',L) <= 1e-12.
//  FAIL  : D(K,2L) - D(K',L) >= 1e-9. Anything between is "undecided".
//  range : the step "holds up to K1" if every grid point K <= K1, step 0.0025 (the run uses the finer step 0.00025), L = 1..32 and 48,64,128 passes.
//  delta : also report the largest excess, i.e. the delta that would repair the step.
//  Prediction (scaling): for K near Kc and L large the step fails, because D(Kc,inf) = 0.785 > log 2.
// rustc -O step.rs && ./step
use std::f64::consts::{LN_2, PI};
const KC: f64 = 0.44068679350977147;
fn mk(k: f64) -> f64 { let t = (2.0 * k).tanh(); (t * t).atanh() }
fn gam(k: f64, q: f64) -> f64 { // positive one-particle energy
    let s = (2.0 * k).sinh(); let x = s + 1.0 / s - 2.0 + 2.0 * (q / 2.0).sin().powi(2); // cosh g - 1
    (x + (x * (x + 2.0)).sqrt()).ln_1p()
}
// (E, eps): log Z / prefactor = E*m + log(1+eps); circumference n, time m
fn sect(k: f64, n: usize) -> (Vec<f64>, Vec<f64>, f64, bool) {
    let a: Vec<f64> = (0..n).map(|j| gam(k, PI * (2 * j + 1) as f64 / n as f64)).collect();
    let mut p: Vec<f64> = (0..n).map(|j| gam(k, 2.0 * PI * j as f64 / n as f64)).collect();
    p[0] = (-(k.tanh().ln()) - 2.0 * k).abs();
    let ord = k > KC;
    let d = 0.5 * (a.iter().sum::<f64>() - p.iter().sum::<f64>()); // energy of the P vacuum above the A vacuum (sign fixed after the check failed in the first run)
    (a, p, d, ord)
}
fn eps(s: &(Vec<f64>, Vec<f64>, f64, bool), m: usize) -> f64 {
    let m = m as f64;
    let sum = |v: &Vec<f64>, sg: f64| v.iter().map(|g| (sg * (-m * g).exp()).ln_1p()).sum::<f64>();
    let (ap, am) = (sum(&s.0, 1.0).exp_m1(), sum(&s.0, -1.0).exp_m1());
    let (pp, pm) = (sum(&s.1, 1.0).exp_m1(), sum(&s.1, -1.0).exp_m1());
    let ev = 0.5 * (ap + am);
    // P sector: even number of particles if ordered, odd if disordered
    let od = if s.3 { 0.5 * (2.0 + pp + pm) } else { 0.5 * (pp - pm) };
    ev + (-m * s.2).exp() * od
}
fn d(k: f64, l: usize) -> f64 { let s = sect(k, 2 * l); 2.0 * eps(&s, l).ln_1p() - eps(&s, 2 * l).ln_1p() }
fn logz(k: f64, n: usize, m: usize) -> f64 {
    let s = sect(k, n);
    0.5 * (n * m) as f64 * (2.0 * (2.0 * k).sinh()).ln() + 0.5 * m as f64 * s.0.iter().sum::<f64>() + eps(&s, m).ln_1p()
}
fn brute(k: f64, n: usize, m: usize) -> f64 {
    let z = 1usize << n;
    let sp = |a: usize, b: usize| n as f64 - 2.0 * ((a ^ b).count_ones() as f64);
    let rot = |a: usize| ((a << 1) | (a >> (n - 1))) & (z - 1);
    let mut tr = 0.0; let mut sc = 0.0;
    let t: Vec<f64> = (0..z * z).map(|i| (k * (sp(i / z, i % z) + sp(i / z, rot(i / z))) - 2.0 * k * n as f64).exp()).collect();
    let mut p = t.clone();
    for _ in 1..m { let mut q = vec![0.0; z * z];
        for i in 0..z { for l in 0..z { let c = p[i * z + l]; for j in 0..z { q[i * z + j] += c * t[l * z + j]; } } }
        let mx = q.iter().cloned().fold(0.0, f64::max); for x in q.iter_mut() { *x /= mx; } sc += mx.ln(); p = q; }
    for i in 0..z { tr += p[i * z + i]; }
    tr.ln() + sc + 2.0 * k * (n * m) as f64
}
fn main() {
    let mut worst: f64 = 0.0;
    for &k in &[0.05, 0.2, 0.3, 0.44, 0.45, 0.7, 1.2] { for &(n, m) in &[(2, 2), (4, 2), (4, 4), (4, 7), (8, 4)] {
        worst = worst.max((logz(k, n, m) / brute(k, n, m) - 1.0).abs()); } }
    println!("check: worst relative error {:.1e}  {}", worst, if worst < 1e-11 { "PASS" } else { "FAIL" });
    let mut a = 0.2; let mut b = 0.4; for _ in 0..80 { let c = 0.5 * (a + b); if mk(c) < c { a = c } else { b = c } }
    println!("fixed point K* = {:.12}, tanh = {:.6}, exp(-4K*) = {:.6}, mass(K*) = {:.4}; K'(Kc) = {:.4}", a, a.tanh(), (-4.0 * a).exp(), -(a.tanh().ln()) - 2.0 * a, mk(KC));
    let ls: Vec<usize> = (1..=32).chain([48, 64, 128]).collect();
    println!("\nper L: first failing K, failing range of K on the grid 0.00025..1.5, largest excess and where");
    let mut kmin: f64 = 9.0; let mut und = 0;
    for &l in &ls { let (mut lo, mut hi, mut mx, mut at) = (9.0f64, 0.0f64, -9.0f64, 0.0);
        for i in 1..=6000 { let k = i as f64 * 0.00025; let e = d(k, 2 * l) - d(mk(k), l);
            if e >= 1e-9 { lo = lo.min(k); hi = hi.max(k); } else if e > 1e-12 { und += 1; }
            if e > mx { mx = e; at = k; } }
        kmin = kmin.min(lo);
        if l <= 8 || l % 8 == 0 { println!("L={:4}  fails for K in [{:.5}, {:.5}]  max excess {:+.5} at K={:.5}", l, lo, hi, mx, at); } }
    println!("smallest failing K over all L: {:.5}; undecided points {}", kmin, und);
    println!("\nD(Kc,L) and max over K of D(K,L); log 2 = {:.6}", LN_2);
    for &l in &[1usize, 2, 4, 8, 16, 32, 64, 128] { let mut m = (0.0, 0.0); for i in 1..20000 { let k = 0.3 + i as f64 * 2e-5; let x = d(k, l); if x > m.0 { m = (x, k); } }
        println!("L={:4} D(Kc)={:.6} max={:.6} at K={:.5} (K-Kc)*L={:+.4}", l, d(KC - 1e-13, l), m.0, m.1, (m.1 - KC) * l as f64); }
    println!("\nmargin below the fixed point: max over K<=K* of log[D(K,2L)/D(K',L)]");
    for &l in &[1usize, 2, 3, 4, 6, 8, 12, 16, 24] { let mut m = (-1e9, 0.0); for i in 20..=((a / 0.0005) as usize) { let k = i as f64 * 0.0005; let y = d(k, 2 * l); if y < 1e-13 { continue; }
        let r = (y / d(mk(k), l)).ln(); if r > m.0 { m = (r, k); } }
        println!("L={:3}  {:+.4} at K={:.4}", l, m.0, m.1); }
    // tuned flow: K'' < Kc with mass(K'') = w * 2 mass(K). Which w pass for every L?
    println!("\ntuned step: largest w such that D(K,2L) <= D(K'',L), mass(K'') = w*2*mass(K), over L=1..64 / L=4..64");
    let mass = |k: f64| -(k.tanh().ln()) - 2.0 * k;
    let inv = |m: f64| { let (mut a, mut b) = (1e-9, KC); for _ in 0..100 { let c = 0.5 * (a + b); if mass(c) > m { a = c } else { b = c } } a };
    for &xi in &[0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0] { let k = inv(1.0 / xi);
        let mut r = [(9.0f64, 0usize); 3];
        for l in 1..=64usize { let y = d(k, 2 * l); if y < 1e-11 { break; }
            let (mut a, mut b) = (0.02, 5.0); for _ in 0..60 { let c = 0.5 * (a + b); if d(inv(c * 2.0 / xi), l) >= y { a = c } else { b = c } }
            for (j, l0) in [1usize, 4, 8].iter().enumerate() { if l >= *l0 && a < r[j].0 { r[j] = (a, l); } } }
        println!("xi={:5} K={:.5}: w_max {:.4} (L={}), L>=4: {:.4} (L={}), L>=8: {:.4} (L={});  plain MK has w={:.4}", xi, k, r[0].0, r[0].1, r[1].0, r[1].1, r[2].0, r[2].1, mass(mk(k)) / (2.0 * mass(k))); }
}
