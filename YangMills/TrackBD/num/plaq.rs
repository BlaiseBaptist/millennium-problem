// Track BD numerics (evidence only). 4D SU(2) and U(1), Wilson weight exp(-beta sum_p (1 - Re tr U_p / d)).
// Heat bath + overrelaxation on the two boxes of defect(L): L x (2L)^3 and (2L)^4.
//   d/dbeta defect(L) = <A>_{(2L)^4} - 2 <A>_{L x (2L)^3} = 96 L^4 (P_big - P_small),
// P the mean of 1 - Re tr U_p / d over all plaquettes.
// Build: rustc -C opt-level=3 -C target-cpu=native plaq.rs -o /tmp/plaq
// Run:   plaq <su2|u1> <L> <beta,beta,...> <measurements> <threads> <out.csv>
// One line per (group, L, beta, box) is appended when it finishes; lines already there are skipped.
// Each measurement is 1 heat bath sweep + OR overrelaxation sweeps. Errors: binning, 32 bins.
use std::collections::HashSet;
use std::io::Write;
use std::sync::{Arc, Mutex};

const OR: usize = 3;
type Q = [f64; 4];
#[inline(always)]
fn mul(a: &Q, b: &Q) -> Q {
    [
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] + a[2] * b[0] + a[3] * b[1] - a[1] * b[3],
        a[0] * b[3] + a[3] * b[0] + a[1] * b[2] - a[2] * b[1],
    ]
}
#[inline(always)]
fn dag(a: &Q) -> Q {
    [a[0], -a[1], -a[2], -a[3]]
}
struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64) -> Rng {
        let mut z = seed;
        let mut s = [0u64; 4];
        for v in s.iter_mut() {
            z = z.wrapping_add(0x9E3779B97F4A7C15);
            let mut x = z;
            x = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94D049BB133111EB);
            *v = x ^ (x >> 31);
        }
        Rng(s)
    }
    #[inline(always)]
    fn u(&mut self) -> f64 {
        let s = &mut self.0;
        let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        ((r >> 11) as f64 + 0.5) / 9007199254740992.0
    }
}
struct Lat {
    v: usize,
    up: Vec<[u32; 4]>,
    dn: Vec<[u32; 4]>,
    u: Vec<[Q; 4]>,
}
impl Lat {
    fn new(n: [usize; 4]) -> Lat {
        let v = n.iter().product();
        let st = [1, n[0], n[0] * n[1], n[0] * n[1] * n[2]];
        let (mut up, mut dn) = (vec![[0u32; 4]; v], vec![[0u32; 4]; v]);
        for s in 0..v {
            for m in 0..4 {
                let c = (s / st[m]) % n[m];
                up[s][m] = (s - c * st[m] + ((c + 1) % n[m]) * st[m]) as u32;
                dn[s][m] = (s - c * st[m] + ((c + n[m] - 1) % n[m]) * st[m]) as u32;
            }
        }
        Lat { v, up, dn, u: vec![[[1.0, 0.0, 0.0, 0.0]; 4]; v] }
    }
    // R with sum over the six plaquettes of Re tr U_p/d = (U R)_0
    #[inline(always)]
    fn staple(&self, s: usize, m: usize) -> Q {
        let mut r = [0.0; 4];
        let sm = self.up[s][m] as usize;
        for k in 0..4 {
            if k == m {
                continue;
            }
            let sk = self.up[s][k] as usize;
            let d = self.dn[s][k] as usize;
            let dm = self.up[d][m] as usize;
            let a = mul(&self.u[sm][k], &dag(&mul(&self.u[s][k], &self.u[sk][m])));
            let b = mul(&dag(&mul(&self.u[d][m], &self.u[dm][k])), &self.u[d][k]);
            for i in 0..4 {
                r[i] += a[i] + b[i];
            }
        }
        r
    }
    fn plaq(&self) -> f64 {
        let mut t = 0.0;
        for s in 0..self.v {
            for m in 0..4 {
                for k in m + 1..4 {
                    let a = mul(&self.u[s][m], &self.u[self.up[s][m] as usize][k]);
                    let b = mul(&self.u[s][k], &self.u[self.up[s][k] as usize][m]);
                    t += 1.0 - (a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]);
                }
            }
        }
        t / (6 * self.v) as f64
    }
    fn sweep(&mut self, su2: bool, beta: f64, heat: bool, g: &mut Rng) {
        for m in 0..4 {
            for s in 0..self.v {
                let r = self.staple(s, m);
                let k = (r[0] * r[0] + r[1] * r[1] + r[2] * r[2] + r[3] * r[3]).sqrt();
                if k < 1e-12 {
                    continue;
                }
                let w = [r[0] / k, -r[1] / k, -r[2] / k, -r[3] / k]; // maximiser
                let x: Q = if !heat {
                    dag(&mul(&dag(&w), &self.u[s][m]))
                } else if su2 {
                    let a = beta * k;
                    // a0 with density sqrt(1-a0^2) exp(a a0)
                    let a0 = if a > 1.5 {
                        loop {
                            let c = (2.0 * std::f64::consts::PI * g.u()).cos();
                            let l = -(g.u().ln() + c * c * g.u().ln()) / a;
                            let y = g.u();
                            if y * y <= 1.0 - 0.5 * l {
                                break 1.0 - l;
                            }
                        }
                    } else {
                        loop {
                            let e = (-2.0 * a).exp();
                            let z = 1.0 + (e + (1.0 - e) * g.u()).ln() / a;
                            let y = g.u();
                            if y * y <= 1.0 - z * z {
                                break z;
                            }
                        }
                    };
                    let ct = 2.0 * g.u() - 1.0;
                    let ph = 2.0 * std::f64::consts::PI * g.u();
                    let rr = (1.0 - a0 * a0).max(0.0).sqrt();
                    let st = (1.0 - ct * ct).sqrt();
                    [a0, rr * st * ph.cos(), rr * st * ph.sin(), rr * ct]
                } else {
                    // von Mises, Best-Fisher
                    let a = beta * k;
                    let tau = 1.0 + (1.0 + 4.0 * a * a).sqrt();
                    let rho = (tau - (2.0 * tau).sqrt()) / (2.0 * a);
                    let rb = (1.0 + rho * rho) / (2.0 * rho);
                    loop {
                        let z = (std::f64::consts::PI * g.u()).cos();
                        let f = (1.0 + rb * z) / (rb + z);
                        let c = a * (rb - f);
                        let y = g.u();
                        if c * (2.0 - c) - y > 0.0 || (c / y).ln() + 1.0 - c >= 0.0 {
                            let sn = (1.0 - f * f).max(0.0).sqrt();
                            break [f, 0.0, 0.0, if g.u() < 0.5 { sn } else { -sn }];
                        }
                    }
                };
                let y = mul(&w, &x);
                let q = 1.0 / (y[0] * y[0] + y[1] * y[1] + y[2] * y[2] + y[3] * y[3]).sqrt();
                self.u[s][m] = [y[0] * q, y[1] * q, y[2] * q, y[3] * q];
            }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let su2 = a[1] == "su2";
    let l: usize = a[2].parse().unwrap();
    let betas: Vec<String> = a[3].split(',').map(|s| s.to_string()).collect();
    let nm: usize = a[4].parse().unwrap();
    let th: usize = a[5].parse::<usize>().unwrap().min(3);
    let done: HashSet<String> = std::fs::read_to_string(&a[6])
        .unwrap_or_default()
        .lines()
        .map(|x| x.split(',').take(4).collect::<Vec<_>>().join(","))
        .collect();
    let mut jobs = Vec::new();
    for b in &betas {
        for bx in ["small", "big"] {
            let key = format!("{},{},{},{}", a[1], l, b, bx);
            if !done.contains(&key) {
                jobs.push((key, b.parse::<f64>().unwrap(), bx == "big"));
            }
        }
    }
    let jobs = Arc::new(Mutex::new(jobs));
    let out = Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[6]).unwrap()));
    let hs: Vec<_> = (0..th)
        .map(|_| {
            let (jobs, out) = (jobs.clone(), out.clone());
            std::thread::spawn(move || loop {
                let j = jobs.lock().unwrap().pop();
                let (key, beta, big) = match j {
                    Some(x) => x,
                    None => break,
                };
                let mut h = 1469598103934665603u64;
                for c in key.bytes() {
                    h = (h ^ c as u64).wrapping_mul(1099511628211);
                }
                let mut g = Rng::new(h);
                let mut lat = Lat::new([if big { 2 * l } else { l }, 2 * l, 2 * l, 2 * l]);
                // the small box enters with weight 2: give it twice the statistics
                let n = if big { nm } else { 2 * nm };
                let mut bins = vec![0.0; 32];
                let per = (n / 32).max(1);
                for i in 0..(n / 8).max(100) + 32 * per {
                    lat.sweep(su2, beta, true, &mut g);
                    for _ in 0..OR {
                        lat.sweep(su2, beta, false, &mut g);
                    }
                    let t = (n / 8).max(100);
                    if i >= t {
                        bins[(i - t) / per] += lat.plaq() / per as f64;
                    }
                }
                let m = bins.iter().sum::<f64>() / 32.0;
                let e = (bins.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (32.0 * 31.0)).sqrt();
                let mut o = out.lock().unwrap();
                writeln!(o, "{},{:.8},{:.8},{}", key, m, e, 32 * per).unwrap();
                o.flush().unwrap();
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
}
