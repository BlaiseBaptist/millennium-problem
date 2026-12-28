// Track Z numerics (evidence only): Metropolis Monte Carlo test of the scale bound
//   d/dbeta D_{2L}(beta) <= C (D_L(beta) + D_{2L}(beta))
// on tiny 4D tori, for Z2, U(1) and SU(2) with the Wilson action sum_p (1 - Re tr U_p / d).
// D_L = 2 log Z(L x (2L)^3) - log Z((2L)^4), so dD_L/dbeta = <A>_{(2L)^4} - 2 <A>_{L x (2L)^3}.
// D_L itself comes from integrating that from beta = 0 (trapezoid rule).
// Build: rustc -O scale_mc.rs -o /tmp/scale_mc
// Run:   /tmp/scale_mc <z2|u1|su2> <L> <beta_max> <n_beta> <sweeps> <threads> [beta_min]
// With beta_min > 0 the printed D columns are integrals from beta_min, not the defects.
use std::env;
use std::sync::{Arc, Mutex};
use std::thread;

type Q = [f64; 4]; // a0 + i a.sigma ; Z2 = {+-1}, U(1) = (cos t, 0, 0, sin t)

fn mul(a: &Q, b: &Q) -> Q {
    [
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + b[0] * a[1] - (a[2] * b[3] - a[3] * b[2]),
        a[0] * b[2] + b[0] * a[2] - (a[3] * b[1] - a[1] * b[3]),
        a[0] * b[3] + b[0] * a[3] - (a[1] * b[2] - a[2] * b[1]),
    ]
}
fn dag(a: &Q) -> Q {
    [a[0], -a[1], -a[2], -a[3]]
}

struct Rng {
    s: [u64; 4],
}
impl Rng {
    fn new(seed: u64) -> Rng {
        let mut z = seed.wrapping_add(0x9E3779B97F4A7C15);
        let mut s = [0u64; 4];
        for v in s.iter_mut() {
            z = z.wrapping_add(0x9E3779B97F4A7C15);
            let mut x = z;
            x = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94D049BB133111EB);
            *v = x ^ (x >> 31);
        }
        Rng { s }
    }
    fn next(&mut self) -> u64 {
        let r = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        r
    }
    fn uni(&mut self) -> f64 {
        (self.next() >> 11) as f64 * (1.0 / 9007199254740992.0)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Grp {
    Z2,
    U1,
    SU2,
}

struct Lat {
    plaqs: Vec<[(usize, bool); 4]>,
    link_plaqs: Vec<Vec<(usize, usize)>>,
    linear: bool,
    u: Vec<Q>,
}

fn build(n: [usize; 4]) -> Lat {
    let ns = n[0] * n[1] * n[2] * n[3];
    let idx = |x: [usize; 4]| x[0] + n[0] * (x[1] + n[1] * (x[2] + n[2] * x[3]));
    let mut plaqs = Vec::new();
    for s in 0..ns {
        let x = [s % n[0], (s / n[0]) % n[1], (s / (n[0] * n[1])) % n[2], s / (n[0] * n[1] * n[2])];
        for mu in 0..4 {
            for nu in (mu + 1)..4 {
                let mut xm = x;
                xm[mu] = (xm[mu] + 1) % n[mu];
                let mut xn = x;
                xn[nu] = (xn[nu] + 1) % n[nu];
                plaqs.push([
                    (4 * idx(x) + mu, false),
                    (4 * idx(xm) + nu, false),
                    (4 * idx(xn) + mu, true),
                    (4 * idx(x) + nu, true),
                ]);
            }
        }
    }
    let mut link_plaqs = vec![Vec::new(); 4 * ns];
    for (p, pl) in plaqs.iter().enumerate() {
        for j in 0..4 {
            if !link_plaqs[pl[j].0].iter().any(|&(q, _)| q == p) {
                link_plaqs[pl[j].0].push((p, j));
            }
        }
    }
    let linear = n.iter().all(|&k| k >= 2);
    Lat { plaqs, link_plaqs, linear, u: vec![[1.0, 0.0, 0.0, 0.0]; 4 * ns] }
}

impl Lat {
    fn el(&self, e: (usize, bool)) -> Q {
        if e.1 { dag(&self.u[e.0]) } else { self.u[e.0] }
    }
    fn plaq(&self, p: usize) -> f64 {
        let pl = &self.plaqs[p];
        let a = mul(&self.el(pl[0]), &self.el(pl[1]));
        let b = mul(&self.el(pl[2]), &self.el(pl[3]));
        1.0 - mul(&a, &b)[0]
    }
    fn action(&self) -> f64 {
        (0..self.plaqs.len()).map(|p| self.plaq(p)).sum()
    }
    fn local(&self, l: usize) -> f64 {
        self.link_plaqs[l].iter().map(|&(p, _)| self.plaq(p)).sum()
    }
    fn staple(&self, l: usize) -> Q {
        let mut v = [0.0; 4];
        for &(p, j) in &self.link_plaqs[l] {
            let pl = &self.plaqs[p];
            let r = mul(
                &mul(&self.el(pl[(j + 1) % 4]), &self.el(pl[(j + 2) % 4])),
                &self.el(pl[(j + 3) % 4]),
            );
            let r = if pl[j].1 { dag(&r) } else { r };
            for k in 0..4 {
                v[k] += r[k];
            }
        }
        v
    }
}

fn propose(g: Grp, rng: &mut Rng, delta: f64) -> Q {
    match g {
        Grp::Z2 => [-1.0, 0.0, 0.0, 0.0],
        Grp::U1 => {
            let t = delta * (2.0 * rng.uni() - 1.0);
            [t.cos(), 0.0, 0.0, t.sin()]
        }
        Grp::SU2 => loop {
            let v = [
                delta * (2.0 * rng.uni() - 1.0),
                delta * (2.0 * rng.uni() - 1.0),
                delta * (2.0 * rng.uni() - 1.0),
            ];
            let s = v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
            if s < 1.0 {
                return [(1.0 - s).sqrt(), v[0], v[1], v[2]];
            }
        },
    }
}

fn sweep(lat: &mut Lat, g: Grp, beta: f64, rng: &mut Rng, hits: usize) {
    let delta = match g {
        Grp::Z2 => 0.0,
        Grp::U1 => (2.5 / beta.max(1e-9).sqrt()).min(std::f64::consts::PI),
        Grp::SU2 => (1.0 / beta.max(1e-9).sqrt()).min(0.55),
    };
    for l in 0..lat.u.len() {
        if lat.linear {
            let v = lat.staple(l);
            let mut cur = lat.u[l];
            let mut s = mul(&cur, &v)[0];
            for _ in 0..hits {
                let mut new = mul(&cur, &propose(g, rng, delta));
                let nrm = (new[0] * new[0] + new[1] * new[1] + new[2] * new[2] + new[3] * new[3]).sqrt();
                for k in 0..4 {
                    new[k] /= nrm;
                }
                let s2 = mul(&new, &v)[0];
                if rng.uni() < (beta * (s2 - s)).exp() {
                    cur = new;
                    s = s2;
                }
            }
            lat.u[l] = cur;
        } else {
            for _ in 0..hits {
                let old = lat.u[l];
                let s = lat.local(l);
                lat.u[l] = mul(&old, &propose(g, rng, delta));
                let s2 = lat.local(l);
                if !(rng.uni() < (-beta * (s2 - s)).exp()) {
                    lat.u[l] = old;
                }
            }
        }
    }
}

// mean and binned standard error of the total action
fn run(g: Grp, n: [usize; 4], beta: f64, sweeps: usize, seed: u64) -> (f64, f64) {
    let mut lat = build(n);
    let mut rng = Rng::new(seed);
    let hits = if g == Grp::Z2 { 1 } else { 6 };
    for _ in 0..sweeps / 5 {
        sweep(&mut lat, g, beta, &mut rng, hits);
    }
    let nb = 20;
    let per = (sweeps / nb).max(1);
    let mut means = Vec::new();
    for _ in 0..nb {
        let mut acc = 0.0;
        for _ in 0..per {
            sweep(&mut lat, g, beta, &mut rng, hits);
            acc += lat.action();
        }
        means.push(acc / per as f64);
    }
    let m = means.iter().sum::<f64>() / nb as f64;
    let var = means.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (nb * (nb - 1)) as f64;
    (m, var.sqrt())
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let g = match a[1].as_str() {
        "z2" => Grp::Z2,
        "u1" => Grp::U1,
        _ => Grp::SU2,
    };
    let l: usize = a[2].parse().unwrap();
    let bmax: f64 = a[3].parse().unwrap();
    let nbeta: usize = a[4].parse().unwrap();
    let sweeps: usize = a[5].parse().unwrap();
    let threads: usize = a[6].parse().unwrap();
    let bmin: f64 = if a.len() > 7 { a[7].parse().unwrap() } else { 0.0 };
    // boxes: L x (2L)^3, (2L)^4, 2L x (4L)^3, (4L)^4
    let boxes = [[l, 2 * l, 2 * l, 2 * l], [2 * l; 4], [2 * l, 4 * l, 4 * l, 4 * l], [4 * l; 4]];
    let vmax = (4 * l).pow(4);
    let mut tasks = Vec::new();
    for b in (0..4).rev() {
        for i in 0..=nbeta {
            tasks.push((i, b));
        }
    }
    let tasks = Arc::new(Mutex::new(tasks));
    let res = Arc::new(Mutex::new(vec![[(0.0f64, 0.0f64); 4]; nbeta + 1]));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let tasks = tasks.clone();
        let res = res.clone();
        hs.push(thread::spawn(move || loop {
            let t = tasks.lock().unwrap().pop();
            let (i, b) = match t {
                Some(x) => x,
                None => break,
            };
            let beta = bmin + (bmax - bmin) * i as f64 / nbeta as f64;
            let n = boxes[b];
            let vol: usize = n.iter().product();
            let sw = sweeps * (vmax / vol).min(16);
            let r = run(g, n, beta, sw, (1000 * i + b) as u64 + 12345);
            res.lock().unwrap()[i][b] = r;
        }));
    }
    for h in hs {
        h.join().unwrap();
    }
    let res = res.lock().unwrap();
    println!("# group {} L {}  columns: beta  dD_L +-  D_L +-  dD_2L +-  D_2L +-  dD_2L/(D_L+D_2L)", a[1], l);
    let (mut d1, mut d2, mut v1, mut v2) = (0.0, 0.0, 0.0, 0.0);
    let h = (bmax - bmin) / nbeta as f64;
    let mut prev = (0.0, 0.0, 0.0, 0.0);
    for i in 0..=nbeta {
        let r = res[i];
        let dd1 = r[1].0 - 2.0 * r[0].0;
        let e1 = (r[1].1.powi(2) + 4.0 * r[0].1.powi(2)).sqrt();
        let dd2 = r[3].0 - 2.0 * r[2].0;
        let e2 = (r[3].1.powi(2) + 4.0 * r[2].1.powi(2)).sqrt();
        if i > 0 {
            d1 += 0.5 * h * (prev.0 + dd1);
            d2 += 0.5 * h * (prev.2 + dd2);
            v1 += 0.25 * h * h * (prev.1 * prev.1 + e1 * e1);
            v2 += 0.25 * h * h * (prev.3 * prev.3 + e2 * e2);
        }
        prev = (dd1, e1, dd2, e2);
        let ratio = if d1 + d2 > 0.05 { format!("{:8.3}", dd2 / (d1 + d2)) } else { "       -".to_string() };
        println!(
            "{:6.3} {:9.3} {:6.3} {:8.3} {:6.3} {:9.3} {:6.3} {:8.3} {:6.3} {}",
            bmin + (bmax - bmin) * i as f64 / nbeta as f64, dd1, e1, d1, v1.sqrt(), dd2, e2, d2, v2.sqrt(), ratio
        );
    }
}
