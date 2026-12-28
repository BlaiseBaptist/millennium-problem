// Track CR, evidence only. Migdal-Kadanoff orbit of the SU(2) Wilson weight, d = 4, scale factor b.
// width = -(log f)''(0): the curvature constant, if it is attained at the identity.
// 1. the width at the stopping step, against the bound `orb` of Track SF at the same step.
// 2. are the weights at the stopping step one curve? Two orbits, beta tuned to equal width.
// Build and run: rustc -O limits.rs -o /tmp/limits && /tmp/limits
use std::f64::consts::PI;
const N: usize = 2048;
const JM: usize = 300;
struct G { th: Vec<f64>, s: Vec<Vec<f64>> }
fn step(g: &G, lf: &[f64], b: i32) -> (Vec<f64>, f64) {
    let z = (b * b) as f64; let m = lf.iter().cloned().fold(f64::MIN, f64::max);
    let w: Vec<f64> = (0..N).map(|i| (z * (lf[i] - m)).exp() * g.th[i].sin()).collect();
    let c: Vec<f64> = (1..JM).map(|j| (0..N).map(|i| w[i] * g.s[j][i]).sum::<f64>() / j as f64).collect();
    let r: Vec<f64> = c.iter().map(|x| (x / c[0]).max(0.0).powi(b * b)).collect();
    let mut f = vec![0.0; N]; let (mut f0, mut f2) = (0.0, 0.0);
    for j in 1..JM { let (rj, jj) = (r[j - 1], j as f64); if rj * jj * jj < 1e-18 { continue; }
        f0 += rj * jj * jj; f2 += rj * jj * jj * (jj * jj - 1.0) / 3.0;
        for i in 0..N { f[i] += rj * jj * g.s[j][i]; } }
    (0..N).for_each(|i| f[i] = (f[i] / g.th[i].sin() / f0).max(1e-15).ln());
    (f, f2 / f0)
}
fn orbit(g: &G, beta: f64, b: i32, n: usize) -> Vec<(f64, Vec<f64>)> {
    let mut o = vec![(beta, g.th.iter().map(|t| beta * (t.cos() - 1.0)).collect::<Vec<f64>>())];
    for i in 0..n { let (f, w) = step(g, &o[i].1, b); o.push((w, f)); } o
}
fn orb(beta: f64, b: i32, n: usize) -> f64 {
    let b2 = (b * b) as f64; let (c0, h0) = ((1.0 - 1.0 / b2) / 3.0, 1.0 / 3.0 + 8.0 / b2);
    (0..n).fold(beta, |k, _| k - c0 * k / (k + h0))
}
fn main() {
    let th: Vec<f64> = (0..N).map(|i| (i as f64 + 0.5) * PI / N as f64).collect();
    let s = (0..JM).map(|j| th.iter().map(|t| (j as f64 * t).sin()).collect()).collect(); let g = G { th, s };
    for b in [2, 3] { for beta in [8.0, 16.0, 32.0, 64.0] {
        let o = orbit(&g, beta, b, (5.0 * beta) as usize);
        for ks in [3.0, 2.0] {
            let n = (1..o.len()).find(|&i| o[i].0 <= ks).unwrap(); let mut m = n; while orb(beta, b, m) > ks { m += 1; }
            println!("b {b} kappa* {ks} beta {beta:3}: stop {n:3}, width there {:.4}, before {:.4}; orb there {:.3}; orb <= kappa* at {m}, true width there {:.1e}",
                o[n].0, o[n - 1].0, orb(beta, b, n), o[m.min(o.len() - 1)].0); } } }
    for b0 in [4.0, 8.0, 16.0] {
        let o = orbit(&g, b0, 2, (4.0 * b0) as usize); let n0 = (1..o.len()).find(|&i| o[i].0 <= 3.0).unwrap();
        let p = orbit(&g, 2.0 * b0, 2, (8.0 * b0) as usize);
        let n1 = (1..p.len()).min_by(|&i, &j| (p[i].0 - o[n0].0).abs().total_cmp(&(p[j].0 - o[n0].0).abs())).unwrap();
        let (mut lo, mut hi) = (2.0 * b0 - 0.3, 2.0 * b0 + 0.3);
        for _ in 0..40 { let mid = 0.5 * (lo + hi); if orbit(&g, mid, 2, n1)[n1].0 < o[n0].0 { lo = mid } else { hi = mid } }
        let q = orbit(&g, lo, 2, n1);
        let d = (0..N).filter(|&i| o[n0].1[i] > -18.0).map(|i| (o[n0].1[i] - q[n1].1[i]).abs()).fold(0.0, f64::max);
        println!("beta {b0} step {n0}, beta {lo:.5} step {n1}: widths {:.7} {:.7}, sup |log f - log g| {d:.1e}", o[n0].0, q[n1].0);
    }
}
