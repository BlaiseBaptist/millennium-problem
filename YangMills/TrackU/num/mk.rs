//! Track U numerics (guidance only, never proof).
//! Hierarchical (Migdal-Kadanoff) step  f -> ((f^p)/∫f^p)^{*q},  p = b^(d-2), q = b^2, b = 2,
//! on class functions of SU(2) and U(1); norm N(f) = sup|f-1| for ∫f = 1.
//! Prints the one-step ratio N(Φf)/N(f) on Wilson weights, the worst ratio along the orbit,
//! and the number of steps to reach N <= 1/20.
//! Build and run: rustc -O mk.rs -o /tmp/tracku-mk && /tmp/tracku-mk
use std::f64::consts::PI;
const M: usize = 6001;
const NMAX: usize = 240;
struct Sys { tw: Vec<f64>, chi: Vec<Vec<f64>>, dim: Vec<f64>, th: Vec<f64> }
fn setup(su2: bool) -> Sys {
    let th: Vec<f64> = (0..M).map(|i| PI * i as f64 / (M - 1) as f64).collect();
    let dth = PI / (M - 1) as f64;
    let tw: Vec<f64> = (0..M).map(|i| {
        let e = if i == 0 || i == M - 1 { 0.5 } else { 1.0 };
        let w = if su2 { 2.0 / PI * th[i].sin().powi(2) } else { 1.0 / PI };
        e * dth * w }).collect();
    let mut chi = Vec::new(); let mut dim = Vec::new();
    for k in 0..NMAX {
        if su2 {
            let n = (k + 1) as f64;
            chi.push((0..M).map(|i| if i == 0 { n } else if i == M - 1 { if k % 2 == 0 { n } else { -n } }
                else { (n * th[i]).sin() / th[i].sin() }).collect());
            dim.push(n);
        } else {
            let c = if k == 0 { 1.0 } else { 2f64.sqrt() };
            chi.push((0..M).map(|i| c * (k as f64 * th[i]).cos()).collect());
            dim.push(c);
        }
    }
    Sys { tw, chi, dim, th }
}
fn normalize(s: &Sys, f: &mut [f64]) { let z: f64 = f.iter().zip(&s.tw).map(|(a, b)| a * b).sum(); for x in f.iter_mut() { *x /= z; } }
fn step(s: &Sys, f: &[f64], p: i32, q: i32) -> Vec<f64> {
    let mut g: Vec<f64> = f.iter().map(|x| x.powi(p)).collect();
    normalize(s, &mut g);
    let mut out = vec![0.0; M];
    for k in 0..NMAX {
        let a: f64 = (0..M).map(|i| s.chi[k][i] * g[i] * s.tw[i]).sum();
        let a = s.dim[k] * (a / s.dim[k]).powi(q);
        if a.abs() < 1e-300 { continue; }
        for i in 0..M { out[i] += a * s.chi[k][i]; }
    }
    out
}
fn nrm(f: &[f64]) -> f64 { f.iter().map(|x| (x - 1.0).abs()).fold(0.0, f64::max) }
fn main() {
    for su2 in [true, false] {
        let s = setup(su2);
        for d in [2, 3, 4, 5] {
            let (p, q) = (1 << (d - 2), 4);
            println!("== {} d={} p={} q={}", if su2 { "SU(2)" } else { "U(1)" }, d, p, q);
            for b in [0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0] {
                let mut f: Vec<f64> = s.th.iter().map(|t| (b * (t.cos() - 1.0)).exp()).collect();
                normalize(&s, &mut f);
                let n0 = nrm(&f);
                let mut g = step(&s, &f, p, q);
                let r1 = nrm(&g) / n0;
                let (mut k, mut worst) = (1, r1);
                let mut later = [0.0f64; 3]; // ratios at steps 2, 10, 100
                while nrm(&g) > 0.05 && k < 150 {
                    let g2 = step(&s, &g, p, q);
                    let r = nrm(&g2) / nrm(&g);
                    worst = worst.max(r); g = g2; k += 1;
                    if k == 2 { later[0] = r } else if k == 10 { later[1] = r } else if k == 100 { later[2] = r }
                }
                println!(" beta={:5.1} N={:8.3} ratio@1={:7.4} @2={:9.6} @10={:9.6} @100={:11.8} worst={:7.4} steps-to-1/20={}{}",
                    b, n0, r1, later[0], later[1], later[2], worst, k, if nrm(&g) > 0.05 { "+ (not reached)" } else { "" });
            }
        }
    }
}
