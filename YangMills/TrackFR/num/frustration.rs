//! Track FR. One SU(2) plaquette split into abelian angles at fixed amplitudes.
//! Link = [[c e^{i al}, s e^{i ch}], [-s e^{-i ch}, c e^{-i al}]]; half trace of U1 U2 U3* U4* = 8 cosines.
//! CRITERION, fixed before the run. P = E[t1]E[t4] conj(E[t0]E[t5]), t_i = exp(i T_i). T1+T4 = T0+T5,
//! so P does not change under any shift of the angles. A ferromagnet, after any shift, has P >= 0.
//! P < -1e-9: the signs cannot be removed. Otherwise: not refuted at that point.
//! Control: both minus signs made plus must give P >= 0.
//! Run: rustc -O frustration.rs -o /tmp/frustration && /tmp/frustration
use std::f64::consts::PI;
// columns al1..al4, ch1..ch4
const T: [[i32; 8]; 8] = [
    [1, 1, -1, -1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, -1], [0, 0, -1, -1, 1, -1, 0, 0], [0, 0, 0, 0, 1, -1, 1, -1],
    [1, 0, 0, -1, 0, 1, -1, 0], [1, 0, 1, 0, 0, 1, 0, -1], [0, -1, 0, -1, 1, 0, -1, 0], [0, -1, 1, 0, 1, 0, 0, -1]];
const SGN: [f64; 8] = [1., -1., -1., 1., 1., 1., 1., 1.];
type C = (f64, f64);
fn m(a: C, b: C) -> C { (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0) }
fn cj(a: C) -> C { (a.0, -a.1) }
fn mul(x: [C; 2], y: [C; 2]) -> [C; 2] { // (a,b) for [[a,b],[-b*,a*]]
    let (p, q) = (m(x[0], y[0]), m(x[1], cj(y[1])));
    let (r, s) = (m(x[0], y[1]), m(x[1], cj(y[0])));
    [(p.0 - q.0, p.1 - q.1), (r.0 + s.0, r.1 + s.1)]
}
fn inv(x: [C; 2]) -> [C; 2] { [cj(x[0]), (-x[1].0, -x[1].1)] }
fn coef(i: usize, c: [f64; 4], s: [f64; 4]) -> f64 { (0..4).map(|j| if T[i][j] != 0 { c[j] } else { s[j] }).product() }
fn rank(cols: &[usize]) -> usize {
    let mut a: Vec<Vec<f64>> = T.iter().map(|r| cols.iter().map(|&c| r[c] as f64).collect()).collect();
    let mut rk = 0;
    for c in 0..cols.len() {
        if let Some(p) = (rk..8).find(|&r| a[r][c].abs() > 1e-9) {
            a.swap(rk, p);
            for r in 0..8 { if r != rk { let f = a[r][c] / a[rk][c]; for k in 0..cols.len() { a[r][k] -= f * a[rk][k]; } } }
            rk += 1;
        }
    }
    rk
}
fn main() {
    for k in 0..8 { assert_eq!(T[1][k] + T[4][k], T[0][k] + T[5][k]); }
    let mut seed = 12345u64;
    let mut u = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed >> 11) as f64 / (1u64 << 53) as f64 };
    let mut worst = 0f64;
    for _ in 0..1000 {
        let th: Vec<f64> = (0..4).map(|_| u() * PI / 2.).collect();
        let an: Vec<f64> = (0..8).map(|_| u() * 2. * PI).collect();
        let l = |j: usize| [(th[j].cos() * an[j].cos(), th[j].cos() * an[j].sin()), (th[j].sin() * an[4 + j].cos(), th[j].sin() * an[4 + j].sin())];
        let h = mul(mul(l(0), l(1)), mul(inv(l(2)), inv(l(3))))[0].0;
        let c = [th[0].cos(), th[1].cos(), th[2].cos(), th[3].cos()];
        let s = [th[0].sin(), th[1].sin(), th[2].sin(), th[3].sin()];
        let e: f64 = (0..8).map(|i| SGN[i] * coef(i, c, s) * (0..8).map(|k| T[i][k] as f64 * an[k]).sum::<f64>().cos()).sum();
        worst = worst.max((h - e).abs());
    }
    println!("expansion against matrices, largest error {worst:.1e}");
    let rk = rank(&[0, 1, 2, 3, 4, 5, 6, 7]);
    let free: Vec<usize> = (0u32..256).filter(|b| b.count_ones() as usize == rk)
        .map(|b| (0..8).filter(|&k| b >> k & 1 == 1).collect::<Vec<usize>>()).find(|f| rank(f) == rk).unwrap();
    println!("rank {rk}, integrate over angles {free:?}");
    let n = 32usize;
    let cs: Vec<C> = (0..n).map(|k| ((2. * PI * k as f64 / n as f64).cos(), (2. * PI * k as f64 / n as f64).sin())).collect();
    for (name, plus) in [("SU(2)", false), ("control, all signs plus", true)] {
        println!("{name}\n c^2  beta      E0       E1       E4       E5         P   max half trace");
        for c2 in [0.5f64, 0.8, 0.95] {
            let co: Vec<f64> = (0..8).map(|i| (if plus { 1. } else { SGN[i] }) * coef(i, [c2.sqrt(); 4], [(1. - c2).sqrt(); 4])).collect();
            for be in [0.5, 1., 2., 4., 8., 16.] {
                let (mut z, mut e, mut mx) = (0f64, [(0f64, 0f64); 8], f64::MIN);
                for g in 0..n.pow(rk as u32) {
                    let mut idx = [0usize; 8]; let mut x = g;
                    for i in 0..rk { let k = x % n; x /= n; for t in 0..8 { idx[t] = (idx[t] as i64 + T[t][free[i]] as i64 * k as i64).rem_euclid(n as i64) as usize; } }
                    let h: f64 = (0..8).map(|t| co[t] * cs[idx[t]].0).sum();
                    mx = mx.max(h);
                    let w = (be * (h - 2.)).exp(); z += w;
                    for t in 0..8 { e[t].0 += w * cs[idx[t]].0; e[t].1 += w * cs[idx[t]].1; }
                }
                for t in 0..8 { e[t].0 /= z; e[t].1 /= z; }
                let p = m(m(e[1], e[4]), cj(m(e[0], e[5]))).0;
                println!("{c2:4.2} {be:5.1} {:8.4} {:8.4} {:8.4} {:8.4} {p:10.2e} {mx:7.3}", e[0].0, e[1].0, e[4].0, e[5].0);
            }
        }
    }
}
