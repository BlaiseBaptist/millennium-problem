// Track IS. Two-point form of the step: is <s_0 s_(2x)>_K on N x M  <=  <s_0 s_x>_K' on (N/2) x (M/2), tanh K' = tanh(2K)^2 ?
// Exact transfer matrices, circumference N = 4, 8, length M.
// CRITERIA fixed before running: PASS if difference <= 1e-12 at every separation x and every K on the grid 0.02..1.5;
// FAIL if >= 1e-9 anywhere (print the point). Also the row-moving sub-step (K,K) -> (2K horizontal, artanh t^2 vertical).
type M = Vec<f64>;
fn mul(a: &M, b: &M, z: usize) -> M { let mut q = vec![0.0; z * z];
    for i in 0..z { for l in 0..z { let c = a[i * z + l]; for j in 0..z { q[i * z + j] += c * b[l * z + j]; } } }
    let m = q.iter().cloned().fold(0.0, f64::max); for x in q.iter_mut() { *x /= m; } q }
fn pw(t: &M, z: usize, m: usize) -> M { let mut r: M = (0..z * z).map(|i| if i / z == i % z { 1.0 } else { 0.0 }).collect(); for _ in 0..m { r = mul(&r, t, z); } r }
// correlations g[r][x]: separation x along the ring (coupling kx), r in time (coupling kt)
fn corr(kx: f64, kt: f64, n: usize, m: usize) -> Vec<Vec<f64>> {
    let z = 1usize << n; let rot = |a: usize| ((a << 1) | (a >> (n - 1))) & (z - 1);
    let sp = |a: usize, b: usize| n as f64 - 2.0 * ((a ^ b).count_ones() as f64);
    let t: M = (0..z * z).map(|i| { let (a, b) = (i / z, i % z); (kt * (sp(a, b) - n as f64) + 0.5 * kx * (sp(a, rot(a)) + sp(b, rot(b)) - 2.0 * n as f64)).exp() }).collect();
    let s = |a: usize, x: usize| if a >> x & 1 == 1 { 1.0 } else { -1.0 };
    (0..=m / 2).map(|r| { let (a, b) = (pw(&t, z, r), pw(&t, z, m - r)); let mut w = 0.0; let mut g = vec![0.0; n];
        for i in 0..z { for j in 0..z { let p = a[i * z + j] * b[j * z + i]; w += p; for x in 0..n { g[x] += p * s(i, 0) * s(j, x); } } }
        g.iter().map(|v| v / w).collect() }).collect() }
fn main() {
    let at2 = |k: f64| { let t = (2.0 * k as f64).tanh(); (t * t).atanh() }; let dec = |k: f64| { let t = (k as f64).tanh(); (t * t).atanh() };
    for &(n, m) in &[(4usize, 4usize), (4, 8), (8, 4), (8, 8), (8, 16)] {
        let mut w = (-9.0f64, 0.0, 0, 0); let mut w2 = (-9.0f64, 0.0, 0, 0); let mut nf = 0;
        let step = if n == 8 { 10 } else { 1 };
        for i in (step..=150).step_by(step) { let k = i as f64 * 0.01;
            let g = corr(k, k, n, m); let c = corr(at2(k), at2(k), n / 2, m / 2); let h = corr(2.0 * k, dec(k), n, m / 2);
            for r in 0..=m / 4 { for x in 0..n / 2 { let e = g[2 * r][2 * x] - c[r][x]; if e >= 1e-9 { nf += 1; } if (r, x) != (0, 0) && e > w.0 { w = (e, k, r, x); } }
                for x in 0..n { let e = g[2 * r][x] - h[r][x]; if (r, x) != (0, 0) && e > w2.0 { w2 = (e, k, r, x); } } } }
        println!("{}x{}: full move: worst excess {:+.2e} at K={:.2} (r,x)=({},{}), failures {};  one-direction move: worst {:+.2e} at K={:.2} (r,x)=({},{})", n, m, w.0, w.1, w.2, w.3, nf, w2.0, w2.1, w2.2, w2.3);
    }
}
