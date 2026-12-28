// One hierarchical SU(2) step, b = 2, d = 4: f -> f^4, then two glueings (4 cells).
// Glueing with a joint law of orientations: F(z) = int f(x) h(x^-1 z) J(c) dx, c = cos(n_x, n_y).
// J = 1 + a P1 + b P2 keeps both marginals. Independent cells: a = b = 0.
const N: usize = 500;
const PI: f64 = std::f64::consts::PI;
fn interp(t: &[f64], th: f64) -> f64 {
    let x = th / PI * N as f64; let i = (x as usize).min(N - 1); let w = x - i as f64;
    t[i] * (1.0 - w) + t[i + 1] * w
}
fn glue(l: &[f64], a: f64, b: f64) -> Vec<f64> {
    let (na, np) = (500, 160);
    let mut out = vec![0.0; N + 1];
    for k in 0..=N {
        let th = PI * k as f64 / N as f64; let (sz, cz) = th.sin_cos();
        let mut s = 0.0;
        for i in 0..na {
            let al = PI * (i as f64 + 0.5) / na as f64; let (sa, ca) = al.sin_cos();
            let fx = interp(l, al);
            if fx < -45.0 { continue }
            for j in 0..np {
                let q = -1.0 + 2.0 * (j as f64 + 0.5) / np as f64;
                let y0 = (ca * cz + sa * sz * q).clamp(-1.0, 1.0);
                let sy = (1.0 - y0 * y0).sqrt().max(1e-12);
                let c = ((ca * y0 - cz) / (sa * sy)).clamp(-1.0, 1.0);
                let w = 1.0 + a * c + b * (1.5 * c * c - 0.5);
                s += sa * sa * (fx + interp(l, y0.acos())).exp() * w;
            }
        }
        out[k] = s.max(1e-300).ln();
    }
    norm(out)
}
fn norm(mut l: Vec<f64>) -> Vec<f64> { let m = l.iter().cloned().fold(f64::MIN, f64::max); for x in &mut l { *x -= m } l }
fn half_trace(l: &[f64]) -> f64 {
    let (mut p, mut q) = (0.0, 0.0);
    for i in 0..8 * N { let t = PI * (i as f64 + 0.5) / (8 * N) as f64; let w = interp(l, t).exp() * t.sin().powi(2); p += w * t.cos(); q += w }
    p / q
}
fn wilson(b: f64) -> Vec<f64> { (0..=N).map(|k| b * ((PI * k as f64 / N as f64).cos() - 1.0)).collect() }
fn coupling(u: f64) -> f64 { let (mut lo, mut hi) = (0.0, 2000.0); for _ in 0..50 { let m = 0.5 * (lo + hi); if half_trace(&wilson(m)) < u { lo = m } else { hi = m } } 0.5 * (lo + hi) }
fn main() {
    println!("beta_u after steps 1,2,3, coupling matched by the mean half trace. 1-A = 2/3 - 2b/15.");
    println!("{:>6} {:>5} {:>5} {:>6} | {:>8} {:>8} {:>8}", "beta", "a", "b", "1-A", "step1", "step2", "step3");
    for beta in [5.0, 10.0, 20.0, 40.0] {
        for (a, b) in [(0.0, 0.0), (0.0, 0.5), (0.0, 2.0), (0.0, -1.0), (-0.3, 0.0), (-1.0, 0.0), (0.3, 0.0)] {
            let mut l = wilson(beta); let mut r = vec![];
            for _ in 0..3 {
                for x in &mut l { *x *= 4.0 }
                l = glue(&glue(&l, a, b), a, b);
                r.push(coupling(half_trace(&l)));
            }
            println!("{:>6} {:>5} {:>5} {:>6.3} | {:>8.3} {:>8.3} {:>8.3}", beta, a, b, 2.0 / 3.0 - 2.0 * b / 15.0, r[0], r[1], r[2]);
        }
    }
}
