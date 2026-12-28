include!("net.rs"); include!("small.rs");
fn main() { let fc = Fac::new(); for b in [0.7, 0.8, 0.94, 1.0, 1.05] { let u: Vec<f64> = (0..8).map(|k| uu(k, b)).collect(); let c: Vec<f64> = (0..8).map(|k| (k + 1) as f64 * u[k]).collect(); let g = Graph::new(&[2, 2], &[true, true]);
    let t = traces(&g, &fc, &|_| c.clone(), &u, 11.5, 1e-7); let z = t.t2.iter().sum::<f64>(); let h = |x: f64| (2.0 * bessel(1, x) / x).ln(); println!("beta {b} u {:.5} q {:.3e} <0|M|0> on 2^3 = {:.8}  ln (M^2)_00 free part {:.3}", u[1], u[1].powi(8), z, 24.0 * (h(2.0 * b) - 2.0 * h(b))); } }
