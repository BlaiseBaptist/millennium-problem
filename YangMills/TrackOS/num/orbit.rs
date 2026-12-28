// Track OS. Decimation orbit f -> (f^p)^{*4}, p = 2^(d-2), for SU(2) and U(1). Evidence only.
//   orbit su2 <beta> <d>   n, kappa_n (from the fundamental coefficient, heat-kernel units), drop, (drop - 1/4) * kappa
//   orbit u1  <beta> <d>
// SU(2): theta = distance on S^3, heat kernel K_T = e^{T Lap/2}, coefficient of dimension j is exp(-T (j^2-1)/2),
// near 0: -log K_T = theta^2 (1/T - 1/3)/2 + ..., so kappa = 1/T - 1/3. U(1): coefficient exp(-T k^2/2), kappa = 1/T.
// Build: rustc -O orbit.rs
use std::f64::consts::PI;
const N: usize = 4096;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let su2 = a[1] == "su2"; let b: f64 = a[2].parse().unwrap(); let d: u32 = a[3].parse().unwrap();
    let p = 2f64.powi(d as i32 - 2); let th: Vec<f64> = (0..N).map(|i| (i as f64+0.5)*PI/N as f64).collect();
    let mut f: Vec<f64> = th.iter().map(|t| b*(t.cos()-1.0)).collect(); let mut old = f64::NAN;
    for n in 0..100000 {
        let coef = |lf: &[f64], q: f64, j: usize| -> f64 { (0..N).map(|i| (q*lf[i]).exp()*if su2 {(j as f64*th[i]).sin()*th[i].sin()/j as f64} else {(j as f64*th[i]).cos()}).sum() };
        let j0 = if su2 {1} else {0}; let lam = coef(&f,1.0,j0+1)/coef(&f,1.0,j0);
        let t = -2.0*lam.ln()/if su2 {3.0} else {1.0}; let k = if su2 {1.0/t-1.0/3.0} else {1.0/t};
        println!("n {n:4} kappa {k:10.5} drop {:+.6} (drop-1/4)*kappa {:+.5} ratio {:.5} lam {lam:.6}", old-k, (old-k-0.25)*k, k/old); old = k;
        if lam < 0.02 || (n > 60 && !su2) || k > 5000.0 { break; }
        let c0 = coef(&f,p,j0); let mut h = vec![if su2 {0.0} else {1.0}; N];
        for j in 1..700 { if !su2 || j>=1 { let r = (coef(&f,p,j)/c0).powi(4); let jj = j as f64;
            for i in 0..N { h[i] += if su2 { r*jj*(jj*th[i]).sin()/th[i].sin() } else { 2.0*r*(jj*th[i]).cos() }; }
            if r*jj*jj < 1e-16 && j>3 { break; } } }
        let m = h[0]; f = h.iter().map(|x| (x/m).max(1e-15).ln()).collect();
    }
}
