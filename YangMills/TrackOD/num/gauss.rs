// Free field on (4L)^d: correlation r of the fluxes through two neighbouring L x L squares (shared edge),
// raw and smeared (exp(-t p^2) on the field, sqrt(8t) = L/2). For three independent colours
// A = (1 + 4r^2)/(3 + 2r^2).
fn main() {
    println!("d L | r raw, 1-A | r smeared, 1-A");
    for (d, ls) in [(4usize, vec![1usize, 2, 4, 6, 8]), (5, vec![1, 2, 4, 6])] {
        for l in ls {
            let n = 4 * l; let w = 2.0 * std::f64::consts::PI / n as f64;
            let ph: Vec<f64> = (0..n).map(|k| 4.0 * (w * k as f64 / 2.0).sin().powi(2)).collect();
            let bl: Vec<f64> = (0..n).map(|k| if k == 0 { (l * l) as f64 } else { 4.0 * (w * (k * l) as f64 / 2.0).sin().powi(2) / ph[k] }).collect();
            let t = (l * l) as f64 / 32.0; let mut s = [0.0f64; 4];
            let tot = n.pow(d as u32 - 2);
            for m in 0..tot {
                let (mut q, mut r) = (0.0, m);
                for _ in 0..d - 2 { q += ph[r % n]; r /= n }
                for i in 0..n { for j in 0..n {
                    let nu = ph[i] + ph[j]; if nu == 0.0 { continue }
                    let g = nu / (nu + q) * bl[i] * bl[j]; let c = (w * (i * l) as f64).cos();
                    let e = (-2.0 * t * (nu + q)).exp();
                    s[0] += g; s[1] += g * c; s[2] += g * e; s[3] += g * e * c;
                } }
            }
            let a = |r: f64| 2.0 * (1.0 - r * r) / (3.0 + 2.0 * r * r);
            let (r1, r2) = (s[1] / s[0], s[3] / s[2]);
            println!("{} {} | {:.4} {:.4} | {:.4} {:.4}", d, l, r1, a(r1), r2, a(r2));
        }
    }
}
