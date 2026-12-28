// SU(2) Wilson theory on 4^d, heat bath (Kennedy-Pendleton) plus overrelaxation.
// 1-A for two neighbouring plaquettes in one plane, transported along the shared-corner link.
type Q = [f64; 4];
fn mul(a: Q, b: Q) -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]] }
fn inv(a: Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
struct R(u64);
impl R { fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; ((self.0 >> 11) as f64 + 0.5) / (1u64 << 53) as f64 } }
fn main() {
    println!("d beta | plaquette | 1-A (error)");
    for d in [4usize, 5] { for beta in [4.0, 8.0, 16.0, 32.0] {
        let n = 4usize; let v = n.pow(d as u32); let mut g = R(88172645463325252);
        let sh = |x: usize, m: usize, s: usize| { let p = n.pow(m as u32); let c = x / p % n; x - c * p + (c + s) % n * p };
        let up: Vec<Vec<usize>> = (0..d).map(|m| (0..v).map(|x| sh(x, m, 1)).collect()).collect();
        let dn: Vec<Vec<usize>> = (0..d).map(|m| (0..v).map(|x| sh(x, m, n - 1)).collect()).collect();
        let mut u: Vec<Vec<Q>> = vec![vec![[1.0, 0.0, 0.0, 0.0]; v]; d];
        let meas = 1500; let therm = 300; let nb = 15; let mut bins = vec![[0.0f64; 3]; nb]; let mut cnt = 0.0;
        for sw in 0..therm + meas {
            for hit in 0..3 { for m in 0..d { for x in 0..v {
                let mut s: Q = [0.0; 4];
                for k in 0..d { if k == m { continue }
                    let a = mul(mul(u[k][up[m][x]], inv(u[m][up[k][x]])), inv(u[k][x]));
                    let y = dn[k][x];
                    let b = mul(mul(inv(u[k][up[m][y]]), inv(u[m][y])), u[k][y]);
                    for i in 0..4 { s[i] += a[i] + b[i] }
                }
                let k = s.iter().map(|z| z * z).sum::<f64>().sqrt(); let vi = inv([s[0]/k, s[1]/k, s[2]/k, s[3]/k]);
                if hit > 0 { u[m][x] = mul(mul(vi, inv(u[m][x])), vi); continue }
                let bk = beta * k;
                let a0 = loop { let c = (2.0 * std::f64::consts::PI * g.f()).cos().powi(2); let l = -(g.f().ln() + c * g.f().ln()) / (2.0 * bk); let r = g.f(); if r * r <= 1.0 - l { break 1.0 - 2.0 * l } };
                let r = (1.0 - a0 * a0).max(0.0).sqrt(); let z = 2.0 * g.f() - 1.0; let p = 2.0 * std::f64::consts::PI * g.f(); let q = (1.0 - z * z).sqrt();
                u[m][x] = mul([a0, r * q * p.cos(), r * q * p.sin(), r * z], vi);
            } } }
            if sw < therm { continue }
            let b = &mut bins[(sw - therm) * nb / meas]; if sw == therm { cnt = 0.0 }
            for m in 0..d { for k in 0..d { if k == m { continue } for x in 0..v {
                let pl = |x: usize| mul(mul(u[m][x], u[k][up[m][x]]), mul(inv(u[m][up[k][x]]), inv(u[k][x])));
                let f = pl(x); let y = up[m][x]; let h = mul(mul(u[m][x], pl(y)), inv(u[m][x]));
                let dot = f[1]*h[1] + f[2]*h[2] + f[3]*h[3];
                b[0] += dot * dot; b[1] += (1.0 - f[0]*f[0]) * (1.0 - h[0]*h[0]); b[2] += f[0]; cnt += 1.0;
            } } }
        }
        let vals: Vec<f64> = bins.iter().map(|b| 1.0 - b[0] / b[1]).collect(); let m = vals.iter().sum::<f64>() / nb as f64;
        let e = (vals.iter().map(|x| (x - m).powi(2)).sum::<f64>() / (nb * (nb - 1)) as f64).sqrt();
        println!("{} {} | {:.4} | {:.4} ({:.4})", d, beta, bins.iter().map(|b| b[2]).sum::<f64>() / cnt, m, e);
    } }
}
