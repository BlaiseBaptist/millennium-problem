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
