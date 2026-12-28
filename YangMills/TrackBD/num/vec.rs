// Track BD numerics (evidence only): vectorised version of plaq.rs, plus Z2.
// R = 8 independent replicas of the lattice are updated together (f32, SIMD over replicas).
//   dD_L/dbeta = 96 L^4 (P_{(2L)^4} - P_{L x (2L)^3}),  P = mean of 1 - Re tr U_p / d.
// Build: rustc -C opt-level=3 -C target-cpu=native vec.rs -o /tmp/ym_trackbd/vec
// Run:   vec <su2|u1|z2> <L> <beta,beta,...> <measurements> <threads> <out.csv> <rep>
// <measurements> is the total over replicas for the big box; the small box gets twice as many.
// Finished lines (group, L, beta, box, rep) are skipped, so a run can be stopped and restarted.
// One measurement: 1 heat bath sweep + 3 overrelaxation sweeps (Z2: 4 heat bath sweeps).
// Errors: 8 replicas x 8 bins. Last column: error from the 8 replica means only (a check).
use std::collections::HashSet;
use std::io::Write;
use std::sync::{Arc, Mutex};

const R: usize = 8;
type V = [f32; R];
type Q = [V; 4];
const Z: V = [0.0; R];

#[inline(always)]
fn mul(a: &Q, b: &Q) -> Q {
    let mut c = [Z; 4];
    for i in 0..R {
        c[0][i] = a[0][i] * b[0][i] - a[1][i] * b[1][i] - a[2][i] * b[2][i] - a[3][i] * b[3][i];
        c[1][i] = a[0][i] * b[1][i] + a[1][i] * b[0][i] + a[2][i] * b[3][i] - a[3][i] * b[2][i];
        c[2][i] = a[0][i] * b[2][i] + a[2][i] * b[0][i] + a[3][i] * b[1][i] - a[1][i] * b[3][i];
        c[3][i] = a[0][i] * b[3][i] + a[3][i] * b[0][i] + a[1][i] * b[2][i] - a[2][i] * b[1][i];
    }
    c
}
#[inline(always)]
fn dag(a: &Q) -> Q {
    let mut c = *a;
    for k in 1..4 {
        for i in 0..R {
            c[k][i] = -a[k][i];
        }
    }
    c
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
#[derive(Clone, Copy, PartialEq)]
enum Grp {
    Su2,
    U1,
    Z2,
}
const TAU: f64 = 2.0 * std::f64::consts::PI;
// a group element with density exp(a Re) relative to Haar
#[inline(always)]
fn heat(grp: Grp, a: f64, g: &mut Rng) -> [f64; 4] {
    match grp {
        Grp::Z2 => [if g.u() * (1.0 + (-2.0 * a).exp()) < 1.0 { 1.0 } else { -1.0 }, 0.0, 0.0, 0.0],
        Grp::Su2 => {
            let a0 = if a > 1.5 {
                loop {
                    let c = (TAU * g.u()).cos();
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
            let ph = TAU * g.u();
            let rr = (1.0 - a0 * a0).max(0.0).sqrt();
            let st = (1.0 - ct * ct).sqrt();
            [a0, rr * st * ph.cos(), rr * st * ph.sin(), rr * ct]
        }
        Grp::U1 => {
            if a < 1e-3 {
                loop {
                    let t = TAU * g.u();
                    if g.u() < (a * (t.cos() - 1.0)).exp() {
                        return [t.cos(), 0.0, 0.0, t.sin()];
                    }
                }
            }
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
                    return [f, 0.0, 0.0, if g.u() < 0.5 { sn } else { -sn }];
                }
            }
        }
    }
}
struct Lat {
    v: usize,
    up: Vec<[u32; 4]>,
    dn: Vec<[u32; 4]>,
    u: Vec<[Q; 4]>,
}
impl Lat {
    // half the replicas start ordered, half random (hot): slow modes show up in the replica error
    fn new(n: [usize; 4], grp: Grp, g: &mut Rng) -> Lat {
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
        let mut u = vec![[[[1.0; R], Z, Z, Z]; 4]; v];
        for s in 0..v {
            for m in 0..4 {
                for i in R / 2..R {
                    let h = heat(grp, 1e-6, g);
                    for k in 0..4 {
                        u[s][m][k][i] = h[k] as f32;
                    }
                }
            }
        }
        Lat { v, up, dn, u }
    }
    #[inline(always)]
    fn staple(&self, s: usize, m: usize) -> Q {
        let mut r = [Z; 4];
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
            for c in 0..4 {
                for i in 0..R {
                    r[c][i] += a[c][i] + b[c][i];
                }
            }
        }
        r
    }
    fn plaq(&self) -> [f64; R] {
        let mut t = [0.0f64; R];
        for s in 0..self.v {
            let mut q = Z;
            for m in 0..4 {
                for k in m + 1..4 {
                    let a = mul(&self.u[s][m], &self.u[self.up[s][m] as usize][k]);
                    let b = mul(&self.u[s][k], &self.u[self.up[s][k] as usize][m]);
                    for i in 0..R {
                        q[i] += 1.0 - (a[0][i] * b[0][i] + a[1][i] * b[1][i] + a[2][i] * b[2][i] + a[3][i] * b[3][i]);
                    }
                }
            }
            for i in 0..R {
                t[i] += q[i] as f64;
            }
        }
        t.map(|x| x / (6 * self.v) as f64)
    }
    fn sweep(&mut self, grp: Grp, beta: f64, hb: bool, g: &mut Rng) {
        for m in 0..4 {
            for s in 0..self.v {
                let r = self.staple(s, m);
                let mut k = Z;
                let mut w = [Z; 4];
                for i in 0..R {
                    k[i] = (r[0][i] * r[0][i] + r[1][i] * r[1][i] + r[2][i] * r[2][i] + r[3][i] * r[3][i]).sqrt();
                    let q = 1.0 / k[i].max(1e-20);
                    w[0][i] = r[0][i] * q;
                    w[1][i] = -r[1][i] * q;
                    w[2][i] = -r[2][i] * q;
                    w[3][i] = -r[3][i] * q;
                }
                for i in 0..R {
                    // vanishing staple: the update direction is irrelevant, take the identity
                    if k[i] < 1e-4 {
                        w[0][i] = 1.0;
                        w[1][i] = 0.0;
                        w[2][i] = 0.0;
                        w[3][i] = 0.0;
                    }
                }
                let x: Q = if hb {
                    let mut x = [Z; 4];
                    for i in 0..R {
                        let h = heat(grp, (beta * k[i] as f64).max(1e-6), g);
                        for c in 0..4 {
                            x[c][i] = h[c] as f32;
                        }
                    }
                    x
                } else {
                    dag(&mul(&dag(&w), &self.u[s][m]))
                };
                let mut y = mul(&w, &x);
                for i in 0..R {
                    let q = 1.0 / (y[0][i] * y[0][i] + y[1][i] * y[1][i] + y[2][i] * y[2][i] + y[3][i] * y[3][i]).sqrt();
                    for c in 0..4 {
                        y[c][i] *= q;
                    }
                }
                self.u[s][m] = y;
            }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let grp = match a[1].as_str() {
        "su2" => Grp::Su2,
        "u1" => Grp::U1,
        "z2" => Grp::Z2,
        _ => panic!("group"),
    };
    // "<n0>x<n1>x<n2>x<n3>" instead of <L> runs that single box (validation)
    let single: Option<Vec<usize>> = a[2].contains('x').then(|| a[2].split('x').map(|t| t.parse().unwrap()).collect());
    let l: usize = if single.is_some() { 2 } else { a[2].parse().unwrap() };
    assert!(l >= 2 && single.iter().flatten().all(|&n| n >= 2));
    let nm: usize = a[4].parse().unwrap();
    let th: usize = a[5].parse::<usize>().unwrap().min(3);
    let done: HashSet<String> = std::fs::read_to_string(&a[6])
        .unwrap_or_default()
        .lines()
        .map(|x| x.split(',').take(5).collect::<Vec<_>>().join(","))
        .collect();
    let mut jobs = Vec::new();
    for b in a[3].split(',') {
        for bx in ["small", "big"] {
            if single.is_some() && bx == "small" {
                continue;
            }
            let key = format!("{},{},{},{},{}", a[1], a[2], b, bx, a[7]);
            if !done.contains(&key) {
                jobs.push((key, b.parse::<f64>().unwrap(), bx == "big"));
            }
        }
    }
    let jobs = Arc::new(Mutex::new(jobs));
    let out = Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[6]).unwrap()));
    let hs: Vec<_> = (0..th)
        .map(|_| {
            let (jobs, out, single) = (jobs.clone(), out.clone(), single.clone());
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
                let dims = match &single {
                    Some(n) => [n[0], n[1], n[2], n[3]],
                    None => [if big { 2 * l } else { l }, 2 * l, 2 * l, 2 * l],
                };
                let mut lat = Lat::new(dims, grp, &mut g);
                let per = (if big { nm } else { 2 * nm } / (8 * R)).max(1);
                let t = (8 * per / 8).max(200);
                let mut bins = [[0.0f64; R]; 8];
                for i in 0..t + 8 * per {
                    for o in 0..4 {
                        lat.sweep(grp, beta, o == 0 || grp == Grp::Z2, &mut g);
                    }
                    if i >= t {
                        let p = lat.plaq();
                        for r in 0..R {
                            bins[(i - t) / per][r] += p[r] / per as f64;
                        }
                    }
                }
                let all: Vec<f64> = bins.iter().flatten().cloned().collect();
                let rm: Vec<f64> = (0..R).map(|r| bins.iter().map(|b| b[r]).sum::<f64>() / 8.0).collect();
                let stat = |x: &[f64]| {
                    let n = x.len() as f64;
                    let m = x.iter().sum::<f64>() / n;
                    (m, (x.iter().map(|y| (y - m) * (y - m)).sum::<f64>() / (n * (n - 1.0))).sqrt())
                };
                let (m, e) = stat(&all);
                let mut o = out.lock().unwrap();
                writeln!(o, "{},{:.9},{:.9},{},{:.9}", key, m, e, 8 * per * R, stat(&rm).1).unwrap();
                o.flush().unwrap();
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
}
