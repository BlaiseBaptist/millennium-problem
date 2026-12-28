// Track IS, second set. CRITERIA fixed before running:
//  T (tuned step, exact doubling): K'' < Kc with mass(K'') = 2 mass(K). PASS if D(K,2L) <= D(K'',L) (tolerance 1e-12, relative 1e-6)
//    for all xi = 1/mass(K) in 0.5..200 and all L in the stated range. Report the first L from which it passes.
//  C (two-point bound): 1 - exp(-D(K,M)) <= sum over x,y of <s_x s_y>^2, x in slice 0, y in slice M/2 of the M x 2M torus.
//    Predicted by the switching lemma for every K. One violation above 1e-12 kills the argument.
//  G (two-point step): <s_0 s_2x>_K <= <s_0 s_x>_K' for all separations, fine K grid 0.01, torus time x ring = 8 x 8, 16 x 8.
include!("lib.rs");
fn mass(k: f64) -> f64 { -(k.tanh().ln()) - 2.0 * k }
fn inv(m: f64) -> f64 { let (mut a, mut b) = (1e-12, KC); for _ in 0..200 { let c = 0.5 * (a + b); if mass(c) > m { a = c } else { b = c } } 0.5 * (a + b) }
type M = Vec<f64>;
fn mul(a: &M, b: &M, z: usize) -> M { let mut q = vec![0.0; z * z];
    for i in 0..z { for l in 0..z { let c = a[i * z + l]; for j in 0..z { q[i * z + j] += c * b[l * z + j]; } } } q }
fn tm(k: f64, n: usize) -> M { let z = 1usize << n; let rot = |a: usize| ((a << 1) | (a >> (n - 1))) & (z - 1);
    let sp = |a: usize, b: usize| n as f64 - 2.0 * ((a ^ b).count_ones() as f64);
    (0..z * z).map(|i| { let (a, b) = (i / z, i % z); (k * (sp(a, b) - n as f64) + 0.5 * k * (sp(a, rot(a)) + sp(b, rot(b)) - 2.0 * n as f64)).exp() }).collect() }
fn corr(k: f64, n: usize, m: usize) -> Vec<Vec<f64>> { let z = 1usize << n; let t = tm(k, n);
    let mut p = vec![(0..z * z).map(|i| if i / z == i % z { 1.0 } else { 0.0 }).collect::<M>()]; for r in 0..m { let q = mul(&p[r], &t, z); p.push(q); }
    let s = |a: usize, x: usize| if a >> x & 1 == 1 { 1.0 } else { -1.0 };
    (0..=m / 2).map(|r| { let (a, b) = (&p[r], &p[m - r]); let mut w = 0.0; let mut g = vec![0.0; n];
        for i in 0..z { for j in 0..z { let q = a[i * z + j] * b[j * z + i]; w += q; for x in 0..n { g[x] += q * s(i, 0) * s(j, x); } } } g.iter().map(|v| v / w).collect() }).collect() }
fn main() {
    println!("T: exact mass doubling; per L the largest D(K,2L)-D(K'',L) and relative excess");
    for l in [1usize, 2, 3, 4, 5, 6, 8, 12, 16, 32, 64] { let (mut e, mut rr, mut at, mut nf) = (-9.0f64, -9.0f64, 0.0, 0);
        for i in 0..=400 { let xi = 0.5 * 400f64.powf(i as f64 / 400.0); let k = inv(1.0 / xi); let k2 = inv(2.0 / xi);
            let (a, b) = (d(k, 2 * l), d(k2, l)); if a < 1e-10 { continue; } if a > b + 1e-12 && a / b > 1.0 + 1e-6 { nf += 1; } if a - b > e { e = a - b; at = xi; } rr = rr.max(a / b - 1.0); }
        println!("  L={:3} worst diff {:+.3e} at xi={:.2}, worst ratio-1 {:+.2e}, failures {}/401", l, e, at, rr, nf); }
    println!("C: 1-exp(-D(K,M)) against the two-point sum");
    for m in [2usize, 4] { let mut w = -9.0f64; for i in 1..=30 { let k = i as f64 * 0.05; let p = -(-d(k, m)).exp_m1(); let g = corr(k, 2 * m, m); let s: f64 = 2.0 * m as f64 * g[m / 2].iter().map(|v| v * v).sum::<f64>();
            w = w.max(p - s); if i % 2 == 0 && i <= 10 { println!("  M={} K={:.2}: p={:.4e} sum={:.4e}", m, k, p, s); } } println!("  M={} worst p-sum {:+.2e}", m, w); }
    for m in [8usize, 16] { let (mut w, mut at, mut nf) = (-9.0f64, (0.0, 0, 0), 0);
        for i in 1..=100 { let k = i as f64 * 0.01; let g = corr(k, 8, m); let c = corr(mk(k), 4, m / 2);
            for r in 0..=m / 4 { for x in 0..4 { if (r, x) == (0, 0) { continue; } let e = g[2 * r][2 * x] / c[r][x] - 1.0; if g[2 * r][2 * x] - c[r][x] > 1e-9 { nf += 1; } if e > w { w = e; at = (k, r, x); } } } }
        println!("G: {}x8: worst ratio-1 {:+.3e} at (K,r,x)={:?}, failures {}", m, w, at, nf); }
}
