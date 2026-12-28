// Track TN (evidence only): gradient-flow coupling and box free energies for weights on a fully TUNED orbit, SU(2) and U(1), d = 4.
// Lattice core (SIMD quaternions, heat bath + overrelaxation + Metropolis, flow, control variates) copied from Track NB's gf.rs/nb.rs; the weights,
// the job types and the f32-safe plaquette energy are new. Build: rustc -C opt-level=3 -C target-cpu=native tn.rs
//   tn prep <dir>                      writes weights (log f on 4096 angles) and prints widths, powers, margins
//   tn run <jobs> <out> <threads>      job: G <weight> <N> <cfgs> <seed>            flow coupling rows
//                                      job: D <wA> <wB> <s> <L> <meas> <seed>       <H>, H = log f_B - log f_A, at (1-s) log f_A + s log f_B, boxes L x (2L)^3 and (2L)^4
#![allow(dead_code)]
use std::io::Write;
use std::sync::Mutex;
use std::f64::consts::PI;
const R: usize = 8;
const K: usize = 12;
type V = [f32; R];
type Q = [V; 4];
const Z: V = [0.0; R];
#[derive(Clone, Copy, PartialEq)]
pub enum Grp { Su2, U1, Z2 }
const NT: usize = 4096;
fn th(i: usize) -> f64 { (i as f64 + 0.5) * PI / NT as f64 }
// r_j = (c_j/c_1)^4 of f^z
fn coefs(g: Grp, lf: &[f64], z: f64) -> Vec<f64> {
    let w: Vec<f64> = lf.iter().map(|x| (z*x).exp()).collect(); let mut r = vec![]; let mut c0 = 1.0;
    // Chebyshev recursion for sin(j t), cos((j-1) t)
    let ct: Vec<f64> = (0..NT).map(|i| 2.0*th(i).cos()).collect();
    let (mut a, mut b): (Vec<f64>, Vec<f64>) = match g { Grp::Su2 => ((0..NT).map(|_| 0.0).collect(), (0..NT).map(|i| th(i).sin()).collect()), _ => ((0..NT).map(|i| th(i).cos()).collect(), vec![1.0; NT]) };
    let m: Vec<f64> = (0..NT).map(|i| if g == Grp::Su2 { w[i]*th(i).sin() } else { w[i] }).collect();
    for j in 1..=500 { let q = j as f64; let mut c: f64 = m.iter().zip(&b).map(|(x, y)| x*y).sum(); if g == Grp::Su2 { c /= q; }
        if j == 1 { c0 = c; } let y = (c/c0).powi(4); r.push(y); if j > 3 && y*q*q*q*q < 1e-17 { break; }
        for i in 0..NT { let n = ct[i]*b[i]-a[i]; a[i] = b[i]; b[i] = n; } } r }
fn curv(g: Grp, r: &[f64]) -> f64 { let (mut a, mut b) = (0.0, 0.0); for (i, y) in r.iter().enumerate() {
    if g == Grp::Su2 { let j2 = ((i+1)*(i+1)) as f64; a += y*j2*(j2-1.0)/3.0; b += y*j2; } else { let j = i as f64; let m = if i == 0 { 1.0 } else { 2.0 }; a += m*y*j*j; b += m*y; } } a/b }
fn logf(g: Grp, r: &[f64]) -> Vec<f64> { let f = |t: f64| r.iter().enumerate().map(|(i, y)| if g == Grp::Su2 { let j = (i+1) as f64; y*j*(j*t).sin()/t.sin() } else { (if i == 0 { 1.0 } else { 2.0 })*y*(i as f64*t).cos() }).sum::<f64>();
    let m = f(1e-5); (0..NT).map(|i| (f(th(i))/m).max(1e-15).ln()).collect() }
const P: f64 = 51.0/121.0;
fn c0() -> f64 { 3.0*PI*PI/11.0 }
fn psi(k: f64) -> f64 { c0()*k - P*(1.0+k).ln() }
fn pot(k: f64, m: f64) -> f64 { psi(k) + m*((k/(1.0+k)).ln() - 1.0/(3.0+k).ln()) } // beta -> infinity
fn solve(y: f64, m: f64) -> f64 { let (mut a, mut c) = (1e-9, 1e3); for _ in 0..200 { let x = 0.5*(a+c); if pot(x, m) > y { c = x } else { a = x } } 0.5*(a+c) }
// orbit from a Wilson start: n steps so that the width after n steps is kt; returns f_n and f_(n+1), and prints
fn orbit(g: Grp, m: f64, kt: f64, start: f64) -> (Vec<f64>, Vec<f64>) {
    let n = ((pot(start, m)-pot(kt, m))/2f64.ln()).round() as usize; let b = solve(pot(kt, m)+n as f64*2f64.ln(), m);
    let mut lf: Vec<f64> = (0..NT).map(|i| b*(th(i).cos()-1.0)).collect(); let mut k = b; let mut o = vec![];
    for i in 0..=n { let t = solve(pot(k, m)-2f64.ln(), m); let (mut lo, mut hi) = (0.0, 8.0); for _ in 0..45 { let z = 0.5*(lo+hi); if curv(g, &coefs(g, &lf, z)) > t { hi = z } else { lo = z } }
        let r = coefs(g, &lf, lo); if i == n { o = lf.clone(); }
        lf = logf(g, &r); if i == n { println!("  {} M {m} start {b:.3} n {n} kappa {k:.4} -> {t:.4} (reached {:.4}) zeta {lo:.5} margin {:.4}", if g == Grp::Su2 { "su2" } else { "u1" }, curv(g, &r), 2f64.ln()-psi(k)+psi(t)); } k = t; }
    (o, lf) }
fn save(d: &str, n: &str, f: &[f64]) { let s: String = f.iter().map(|x| format!("{x:.12e}\n")).collect(); std::fs::write(format!("{d}/{n}"), s).unwrap(); }
fn load(n: &str) -> Vec<f64> { std::fs::read_to_string(format!("w/{n}")).unwrap().lines().map(|x| x.parse().unwrap()).collect() }
fn prep(d: &str) {
    for b in [2.3, 2.5] { let f: Vec<f64> = (0..NT).map(|i| b*(th(i).cos()-1.0)).collect(); save(d, &format!("wil{b}"), &f); }
    let mut f: Vec<f64> = (0..NT).map(|i| 8.0*(th(i).cos()-1.0)).collect(); for _ in 0..22 { f = logf(Grp::Su2, &coefs(Grp::Su2, &f, 4.0)); } save(d, "plain22", &f);
    let ks = [8.0, 6.0, 4.5, 3.5, 2.75, 2.25, 1.75, 1.35, 1.0];
    for k in ks { let mut keep: Vec<Vec<f64>> = vec![]; for m in [5.0, 10.0] { let (a, b) = orbit(Grp::Su2, m, k, 20.0); save(d, &format!("s{m}_{k}"), &a); save(d, &format!("s{m}_{k}n"), &b); keep.push(a); }
        // dependence of f_n on M and on the start, at equal width: rms over exp(f) sin^2 measure of the difference of log f
        let (c, _) = orbit(Grp::Su2, 5.0, k, 30.0); let rms = |a: &[f64], b: &[f64]| { let (mut s, mut w) = (0.0, 0.0); for i in 0..NT { let q = a[i].exp()*th(i).sin().powi(2); s += q*(a[i]-b[i]).powi(2); w += q; } (s/w).sqrt() };
        println!("  k {k}: rms log f difference: M 5 vs 10 {:.1e}; start 20 vs 30 {:.1e}", rms(&keep[0], &keep[1]), rms(&keep[0], &c)); let w = build(&keep[0]); let core = |f: &[f64]| { let u = |x: f64| { let (mut p, mut q) = (0.0f64, 0.0f64); let r = &w; for k in (1..K).rev() { let t = 2.0*x*p-q+r.r[k] as f64; q = p; p = t; } x*p-q+r.r[0] as f64+r.c*x }; let (mut s, mut n, mut m) = (0.0, 0.0, 0.0f64); for i in 0..NT { let e = (u(th(i).cos())-f[i]).abs(); let q = f[i].exp()*th(i).sin().powi(2); s += q*e*e; n += q; if f[i] > -6.0 { m = m.max(e); } } ((s/n).sqrt(), m) };
        let e = core(&keep[0]); println!("  fit error {:.1e} (f > -12), {:.1e} (f > -6), rms {:.1e}, fit max in the tail {:.2e}", w.err, e.1, e.0, w.max); }
    for k in [8.0, 4.5, 2.75, 1.75] { let (a, b) = orbit(Grp::U1, 5.0, k, 20.0); save(d, &format!("u5_{k}"), &a); save(d, &format!("u5_{k}n"), &b); }
    let f = load_in(d, "s5_1"); for t in [0.4, 0.7] { save(d, &format!("p{t}"), &f.iter().map(|x| t*x).collect::<Vec<_>>()); }
}
fn load_in(d: &str, n: &str) -> Vec<f64> { std::fs::read_to_string(format!("{d}/{n}")).unwrap().lines().map(|x| x.parse().unwrap()).collect() }
// weighted least squares in Chebyshev polynomials of x = cos th (nodes uniform in th: nearly orthogonal)
fn fit(y: &[f64], w: &[f64]) -> [f64; K] {
    let mut a = [[0.0f64; K + 1]; K];
    for i in 0..NT { let t: Vec<f64> = (0..K).map(|k| (k as f64 * th(i)).cos()).collect();
        for k in 0..K { for l in 0..K { a[k][l] += w[i] * t[k] * t[l]; } a[k][K] += w[i] * t[k] * y[i]; } }
    for k in 0..K { let p = (k..K).max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs())).unwrap(); a.swap(k, p);
        for i in 0..K { if i != k { let q = a[i][k] / a[k][k]; for l in k..=K { a[i][l] -= q * a[k][l]; } } } }
    let mut c = [0.0; K]; for k in 0..K { c[k] = a[k][K] / a[k][k]; } c
}
fn cheb(c: &[f64; K], x: f64) -> f64 { let (mut p, mut q) = (0.0, 0.0); for k in (1..K).rev() { let t = 2.0 * x * p - q + c[k]; q = p; p = t; } x * p - q + c[0] }
fn deriv(c: &[f64; K]) -> [f64; K] { let mut e = [0.0; K + 2]; for k in (1..K).rev() { e[k - 1] = e[k + 1] + 2.0 * k as f64 * c[k]; } let mut o = [0.0; K]; o.copy_from_slice(&e[..K]); o[0] *= 0.5; o }
struct Wt { c: f64, lin: bool, r: [f32; K], f1: [f32; K], h: [f32; K], err: f64, max: f64 }
fn build_h(f: &[f64], dh: &[f64], g: Grp) -> Wt {
    let w: Vec<f64> = f.iter().map(|x| x.exp() + 1e-5).collect(); let (cf, ch) = (fit(f, &w), fit(dh, &w));
    let err = (0..NT).filter(|&i| f[i] > -12.0).map(|i| (cheb(&cf, th(i).cos()) - f[i]).abs().max((cheb(&ch, th(i).cos()) - dh[i]).abs())).fold(0.0, f64::max);
    let max = (0..NT).filter(|&i| f[i] < -12.0).map(|i| cheb(&cf, th(i).cos())).fold(-99.0, f64::max);
    let (mut s0, mut s1, mut s2, mut y0, mut y1) = (0.0, 0.0, 0.0, 0.0, 0.0);
    for i in 0..NT { let x = th(i).cos(); let q = (1.4 * f[i]).exp() * if g == Grp::Su2 { th(i).sin().powi(2) } else { 1.0 }; s0 += q; s1 += q * x; s2 += q * x * x; y0 += q * f[i]; y1 += q * x * f[i]; }
    let c = (s0 * y1 - s1 * y0) / (s0 * s2 - s1 * s1); let mut r = cf; r[1] -= c;
    let s = |x: &[f64; K]| { let mut o = [0.0f32; K]; for k in 0..K { o[k] = x[k] as f32; } o };
    Wt { c, lin: false, r: s(&r), f1: s(&deriv(&cf)), h: s(&ch), err, max } }
fn build(f: &[f64]) -> Wt { build_h(f, f, Grp::Su2) }
// ---------- quaternions ----------
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
// the same eight-lane operations on ARM (two NEON registers)
#[cfg(target_arch = "aarch64")]
#[allow(non_camel_case_types)]
mod neon { use std::arch::aarch64::*;
    #[derive(Clone, Copy)] pub struct __m256(float32x4_t, float32x4_t);
    #[inline(always)] pub unsafe fn _mm256_loadu_ps(p: *const f32) -> __m256 { unsafe { __m256(vld1q_f32(p), vld1q_f32(p.add(4))) } }
    #[inline(always)] pub unsafe fn _mm256_storeu_ps(p: *mut f32, a: __m256) { unsafe { vst1q_f32(p, a.0); vst1q_f32(p.add(4), a.1) } }
    #[inline(always)] pub unsafe fn _mm256_set1_ps(x: f32) -> __m256 { unsafe { __m256(vdupq_n_f32(x), vdupq_n_f32(x)) } }
    #[inline(always)] pub unsafe fn _mm256_setzero_ps() -> __m256 { unsafe { _mm256_set1_ps(0.0) } }
    #[inline(always)] pub unsafe fn _mm256_add_ps(a: __m256, b: __m256) -> __m256 { unsafe { __m256(vaddq_f32(a.0, b.0), vaddq_f32(a.1, b.1)) } }
    #[inline(always)] pub unsafe fn _mm256_sub_ps(a: __m256, b: __m256) -> __m256 { unsafe { __m256(vsubq_f32(a.0, b.0), vsubq_f32(a.1, b.1)) } }
    #[inline(always)] pub unsafe fn _mm256_mul_ps(a: __m256, b: __m256) -> __m256 { unsafe { __m256(vmulq_f32(a.0, b.0), vmulq_f32(a.1, b.1)) } }
    #[inline(always)] pub unsafe fn _mm256_fmadd_ps(a: __m256, b: __m256, c: __m256) -> __m256 { unsafe { __m256(vfmaq_f32(c.0, a.0, b.0), vfmaq_f32(c.1, a.1, b.1)) } } // a b + c
    #[inline(always)] pub unsafe fn _mm256_fnmadd_ps(a: __m256, b: __m256, c: __m256) -> __m256 { unsafe { __m256(vfmsq_f32(c.0, a.0, b.0), vfmsq_f32(c.1, a.1, b.1)) } } // c - a b
}
#[cfg(target_arch = "aarch64")]
use neon::*;
#[inline(always)]
fn ld(a: &V) -> __m256 { unsafe { _mm256_loadu_ps(a.as_ptr()) } }
#[inline(always)]
fn sv(a: __m256) -> V { let mut o = Z; unsafe { _mm256_storeu_ps(o.as_mut_ptr(), a) }; o }
#[inline(always)]
fn mul(a: &Q, b: &Q) -> Q { unsafe {
    let (a0, a1, a2, a3, b0, b1, b2, b3) = (ld(&a[0]), ld(&a[1]), ld(&a[2]), ld(&a[3]), ld(&b[0]), ld(&b[1]), ld(&b[2]), ld(&b[3]));
    let c0 = _mm256_fnmadd_ps(a3, b3, _mm256_fnmadd_ps(a2, b2, _mm256_fnmadd_ps(a1, b1, _mm256_mul_ps(a0, b0))));
    let c1 = _mm256_fnmadd_ps(a3, b2, _mm256_fmadd_ps(a2, b3, _mm256_fmadd_ps(a1, b0, _mm256_mul_ps(a0, b1))));
    let c2 = _mm256_fnmadd_ps(a1, b3, _mm256_fmadd_ps(a3, b1, _mm256_fmadd_ps(a2, b0, _mm256_mul_ps(a0, b2))));
    let c3 = _mm256_fnmadd_ps(a2, b1, _mm256_fmadd_ps(a1, b2, _mm256_fmadd_ps(a3, b0, _mm256_mul_ps(a0, b3))));
    [sv(c0), sv(c1), sv(c2), sv(c3)] } }
#[inline(always)]
fn dag(a: &Q) -> Q { let mut c = *a; for k in 1..4 { for i in 0..R { c[k][i] = -a[k][i]; } } c }
#[inline(always)]
fn dot(a: &Q, b: &Q) -> V { unsafe { sv(_mm256_fmadd_ps(ld(&a[3]), ld(&b[3]), _mm256_fmadd_ps(ld(&a[2]), ld(&b[2]), _mm256_fmadd_ps(ld(&a[1]), ld(&b[1]), _mm256_mul_ps(ld(&a[0]), ld(&b[0])))))) } }
#[inline(always)]
fn poly(c: &[f32; K], x: &V) -> V { unsafe { let x = ld(x); let x2 = _mm256_add_ps(x, x); let (mut p, mut q) = (_mm256_setzero_ps(), _mm256_setzero_ps());
    for k in (1..K).rev() { let t = _mm256_fmadd_ps(x2, p, _mm256_sub_ps(_mm256_set1_ps(c[k]), q)); q = p; p = t; } sv(_mm256_fmadd_ps(x, p, _mm256_sub_ps(_mm256_set1_ps(c[0]), q))) } }
struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64) -> Rng { let mut z = seed; let mut s = [0u64; 4]; for v in s.iter_mut() { z = z.wrapping_add(0x9E3779B97F4A7C15); let mut x = z; x = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); x = (x ^ (x >> 27)).wrapping_mul(0x94D049BB133111EB); *v = x ^ (x >> 31); } Rng(s) }
    #[inline(always)]
    fn u(&mut self) -> f64 { let s = &mut self.0; let r = s[0].wrapping_add(s[3]).rotate_left(23).wrapping_add(s[0]); let t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = s[3].rotate_left(45); ((r >> 11) as f64 + 0.5) / 9007199254740992.0 }
}
const TAU: f64 = 2.0 * PI;
// density exp(a Re) relative to Haar; from TrackBD/num/vec.rs (validated there)
#[inline(always)]
fn heat(grp: Grp, a: f64, g: &mut Rng) -> [f64; 4] {
    match grp {
        Grp::Z2 => [if g.u() * (1.0 + (-2.0 * a).exp()) < 1.0 { 1.0 } else { -1.0 }, 0.0, 0.0, 0.0],
        Grp::Su2 => {
            let a0 = if a > 1.5 { loop { let c = (TAU * g.u()).cos(); let l = -(g.u().ln() + c * c * g.u().ln()) / a; let y = g.u(); if y * y <= 1.0 - 0.5 * l { break 1.0 - l; } } }
                else { loop { let e = (-2.0 * a).exp(); let z = 1.0 + (e + (1.0 - e) * g.u()).ln() / a; let y = g.u(); if y * y <= 1.0 - z * z { break z; } } };
            let ct = 2.0 * g.u() - 1.0; let ph = TAU * g.u(); let rr = (1.0 - a0 * a0).max(0.0).sqrt(); let st = (1.0 - ct * ct).sqrt(); let (s, c) = ph.sin_cos();
            [a0, rr * st * c, rr * st * s, rr * ct] }
        Grp::U1 => {
            if a < 1e-3 { loop { let t = TAU * g.u(); if g.u() < (a * (t.cos() - 1.0)).exp() { return [t.cos(), 0.0, 0.0, t.sin()]; } } }
            let tau = 1.0 + (1.0 + 4.0 * a * a).sqrt(); let rho = (tau - (2.0 * tau).sqrt()) / (2.0 * a); let rb = (1.0 + rho * rho) / (2.0 * rho);
            loop { let z = (PI * g.u()).cos(); let f = (1.0 + rb * z) / (rb + z); let c = a * (rb - f); let y = g.u();
                if c * (2.0 - c) - y > 0.0 || (c / y).ln() + 1.0 - c >= 0.0 { let sn = (1.0 - f * f).max(0.0).sqrt(); return [f, 0.0, 0.0, if g.u() < 0.5 { sn } else { -sn }]; } } }
    }
}
// SIMD generator (xoshiro128+ per lane) and Kennedy-Pendleton heat bath for su2
struct VRng([[u32; R]; 4]);
impl VRng {
    fn new(g: &mut Rng) -> VRng { let mut s = [[0; R]; 4]; for a in s.iter_mut() { for x in a.iter_mut() { *x = (g.u() * 4294967296.0) as u32 | 1; } } VRng(s) }
    #[inline(always)]
    fn u(&mut self) -> V { let s = &mut self.0; let mut o = Z; for i in 0..R { let r = s[0][i].wrapping_add(s[3][i]); let t = s[1][i] << 9; s[2][i] ^= s[0][i]; s[3][i] ^= s[1][i]; s[1][i] ^= s[2][i]; s[0][i] ^= s[3][i]; s[2][i] ^= t; s[3][i] = (s[3][i] << 11) | (s[3][i] >> 21); o[i] = ((r >> 9) as f32 + 0.5) * (1.0 / 8388608.0); } o }
}
#[inline(always)]
fn vln(x: &V) -> V { let mut o = Z; for i in 0..R { let b = x[i].to_bits(); let e = b.wrapping_sub(0x3f3504f3) & 0xff800000; let m = f32::from_bits(b.wrapping_sub(e)); let k = (e as i32 >> 23) as f32;
    let f = m - 1.0; let t = f / (2.0 + f); let z = t * t; o[i] = k * 0.6931472 + 2.0 * t * (1.0 + z * (0.33333333 + z * (0.2 + z * (0.14285714 + z * 0.1111111)))); } o }
#[inline(always)]
fn vcs(u: &V) -> (V, V) { // cos, sin of 2 pi u by quarter reduction
    let (mut c, mut s) = (Z, Z); for i in 0..R { let q = (u[i] * 4.0 + 0.5) as i32; let y = (u[i] - q as f32 * 0.25) * 6.2831853; let z = y * y;
        let a = 1.0 + z * (-0.5 + z * (0.041666667 + z * (-0.0013888889 + z * 2.4801587e-5))); let b = y * (1.0 + z * (-0.16666667 + z * (0.008333333 + z * (-0.0001984127 + z * 2.7557e-6))));
        let odd = q & 1 == 1; let (p, r) = if odd { (-b, a) } else { (a, b) }; let f = if q & 2 == 2 { -1.0f32 } else { 1.0 }; c[i] = p * f; s[i] = r * f; } (c, s) }
#[inline(always)]
fn vheat(a: &V, g: &mut VRng) -> Q {
    let mut x0 = Z; let mut ok = [false; R];
    loop { let (l1, l2) = (vln(&g.u()), vln(&g.u())); let c = vcs(&g.u()).0; let y = g.u(); let mut all = true;
        for i in 0..R { let l = -(l1[i] + c[i] * c[i] * l2[i]) / a[i]; let t = y[i] * y[i] <= 1.0 - 0.5 * l; if t && !ok[i] { x0[i] = 1.0 - l; } ok[i] |= t; }
        for i in 0..R { all &= ok[i]; } if all { break; } }
    let (u, p) = (g.u(), g.u()); let (c, s) = vcs(&p); let mut o = [Z; 4];
    for i in 0..R { let ct = 2.0 * u[i] - 1.0; let rr = (1.0 - x0[i] * x0[i]).max(0.0).sqrt(); let st = (1.0 - ct * ct).max(0.0).sqrt(); o[0][i] = x0[i]; o[1][i] = rr * st * c[i]; o[2][i] = rr * st * s[i]; o[3][i] = rr * ct; }
    o
}
struct Lat<const D: usize> { v: usize, up: Vec<[u32; D]>, dn: Vec<[u32; D]>, u: Vec<[Q; D]> }
impl<const D: usize> Lat<D> {
    fn new(n: [usize; D], grp: Grp, hot: bool, g: &mut Rng) -> Self {
        let v = n.iter().product(); let mut st = [1; D]; for m in 1..D { st[m] = st[m-1] * n[m-1]; }
        let (mut up, mut dn) = (vec![[0u32; D]; v], vec![[0u32; D]; v]);
        for s in 0..v { for m in 0..D { let c = (s / st[m]) % n[m]; up[s][m] = (s - c*st[m] + ((c+1)%n[m])*st[m]) as u32; dn[s][m] = (s - c*st[m] + ((c+n[m]-1)%n[m])*st[m]) as u32; } }
        let mut u = vec![[[[1.0; R], Z, Z, Z]; D]; v];
        if hot { for s in 0..v { for m in 0..D { for i in R/2..R { let h = heat(grp, 1e-6, g); for k in 0..4 { u[s][m][k][i] = h[k] as f32; } } } } }
        Lat { v, up, dn, u }
    }
    // vectors b_k with x . b_k = Re of plaquette k through link (s, m)
    #[inline(always)]
    fn staples(&self, s: usize, m: usize, o: &mut [Q; 8]) -> usize {
        let sm = self.up[s][m] as usize; let mut c = 0;
        for k in 0..D { if k == m { continue; }
            let sk = self.up[s][k] as usize; let d = self.dn[s][k] as usize; let dm = self.up[d][m] as usize;
            o[c] = dag(&mul(&self.u[sm][k], &dag(&mul(&self.u[s][k], &self.u[sk][m]))));
            o[c+1] = dag(&mul(&dag(&mul(&self.u[d][m], &self.u[dm][k])), &self.u[d][k])); c += 2; }
        c
    }
    fn sweep(&mut self, grp: Grp, w: &Wt, hb: bool, g: &mut Rng, vg: &mut VRng) -> f64 {
        let mut b = [[Z; 4]; 8]; let mut acc = 0u64;
        for m in 0..D { for s in 0..self.v {
            let nb = self.staples(s, m, &mut b); let mut r = [Z; 4];
            for q in &b[..nb] { for c in 0..4 { for i in 0..R { r[c][i] += q[c][i]; } } }
            let k = dot(&r, &r).map(|x| x.sqrt()); let mut e = r;
            for c in 0..4 { for i in 0..R { e[c][i] = r[c][i] / k[i].max(1e-20); } }
            for i in 0..R { if k[i] < 1e-4 { e[0][i] = 1.0; e[1][i] = 0.0; e[2][i] = 0.0; e[3][i] = 0.0; } }
            let old = self.u[s][m];
            let mut y = if hb && grp == Grp::Su2 { mul(&e, &vheat(&k.map(|x| (w.c as f32 * x).max(1e-2)), vg)) } else if hb { let mut x = [Z; 4]; for i in 0..R { let h = heat(grp, (w.c * k[i] as f64).max(1e-6), g); for c in 0..4 { x[c][i] = h[c] as f32; } } mul(&e, &x) }
                else { let t = dot(&e, &old); let mut y = old; for c in 0..4 { for i in 0..R { y[c][i] = 2.0 * t[i] * e[c][i] - old[c][i]; } } y };
            let q = dot(&y, &y); for c in 0..4 { for i in 0..R { y[c][i] /= q[i].sqrt(); } }
            if !w.lin { let mut ds = Z;
                for q in &b[..nb] { let (a, z) = (poly(&w.r, &dot(q, &y)), poly(&w.r, &dot(q, &old))); for i in 0..R { ds[i] += a[i] - z[i]; } }
                let lu = vln(&vg.u()); for i in 0..R { if lu[i] >= ds[i] { for c in 0..4 { y[c][i] = old[c][i]; } } else { acc += 1; } } }
            self.u[s][m] = y;
        } }
        if w.lin { 1.0 } else { acc as f64 / (self.v * D * R) as f64 }
    }
    // H and the three control variates
    fn measure(&self, grp: Grp, w: &Wt) -> [[f64; R]; 4] {
        let mut o = [[0.0; R]; 4]; let mut b = [[Z; 4]; 8]; let dim = if grp == Grp::U1 { 1.0f32 } else { 3.0 };
        for s in 0..self.v { let mut t = [Z; 4];
            for m in 0..D { let nb = self.staples(s, m, &mut b); let x = self.u[s][m];
                let mut gs = [Z; 4]; let mut gg = [[Z; 4]; 3];
                for (n, q) in b[..nb].iter().enumerate() { let p = dot(q, &x); let f1 = poly(&w.f1, &p);
                    if n % 2 == 0 { let h = poly(&w.h, &p); for i in 0..R { t[0][i] += h[i] * 0.5; } } // each plaquette is seen from two links as a forward staple
                    if grp == Grp::Z2 { continue; }
                    let (mut q1, mut q2) = (Z, Z); for i in 0..R { q1[i] = 2.0 * p[i]; q2[i] = 3.0 * p[i] * p[i]; let y = 1.0 - p[i]*p[i];
                        t[1][i] -= dim * p[i]; t[2][i] += 2.0 * y - dim * p[i] * q1[i]; t[3][i] += 6.0 * p[i] * y - dim * p[i] * q2[i]; }
                    for c in 0..4 { for i in 0..R { let a = q[c][i] - p[i] * x[c][i]; gs[c][i] += f1[i] * a; gg[0][c][i] += a; gg[1][c][i] += q1[i] * a; gg[2][c][i] += q2[i] * a; } } }
                for j in 0..3 { let z = dot(&gs, &gg[j]); for i in 0..R { t[j+1][i] += z[i]; } } }
            for j in 0..4 { for i in 0..R { o[j][i] += t[j][i] as f64; } } }
        o
    }
}
fn stat(x: &[f64]) -> (f64, f64) { let n = x.len() as f64; let m = x.iter().sum::<f64>() / n; (m, (x.iter().map(|y| (y-m)*(y-m)).sum::<f64>() / (n*(n-1.0))).sqrt()) }

impl Lat<4> {
    fn stage(&mut self, z: &mut Vec<[[V; 3]; 4]>, h: f32, a: f32, b: f32) {
        let mut st = [[Z; 4]; 8];
        for s in 0..self.v { for m in 0..4 { let n = self.staples(s, m, &mut st); let mut w = [Z; 4];
            for q in &st[..n] { for c in 0..4 { for i in 0..R { w[c][i] += q[c][i]; } } }
            let p = mul(&self.u[s][m], &dag(&w)); let y = &mut z[s][m];
            for c in 0..3 { for i in 0..R { y[c][i] = -h * a * p[c+1][i] + b * y[c][i]; } } } }
        for s in 0..self.v { for m in 0..4 { let y = &z[s][m]; let mut e = [Z; 4];
            for i in 0..R { let r2 = y[0][i]*y[0][i]+y[1][i]*y[1][i]+y[2][i]*y[2][i];
                let k = 1.0 - r2/6.0*(1.0 - r2/20.0*(1.0 - r2/42.0*(1.0 - r2/72.0*(1.0 - r2/110.0))));
                e[0][i] = 1.0 - r2/2.0*(1.0 - r2/12.0*(1.0 - r2/30.0*(1.0 - r2/56.0*(1.0 - r2/90.0))));
                for c in 0..3 { e[c+1][i] = k * y[c][i]; } }
            let mut x = mul(&e, &self.u[s][m]); let q = dot(&x, &x); for c in 0..4 { for i in 0..R { x[c][i] /= q[i].sqrt(); } } self.u[s][m] = x; } }
    }
    fn energies(&self, clover: bool) -> [[f64; R]; 2] {
        let u = &self.u; let mut o = [[0.0; R]; 2];
        for s in 0..self.v { let mut t = [Z; 2];
            for m in 0..4 { for k in m+1..4 {
                let (um, uk, xm, xk) = (self.up[s][m] as usize, self.up[s][k] as usize, self.dn[s][m] as usize, self.dn[s][k] as usize);
                let p1 = mul(&mul(&u[s][m], &u[um][k]), &dag(&mul(&u[s][k], &u[uk][m])));
                for i in 0..R { let x = p1[0][i]; let v = p1[1][i]*p1[1][i]+p1[2][i]*p1[2][i]+p1[3][i]*p1[3][i]; t[0][i] += 4.0 * if x > 0.0 { v/(1.0+x) } else { 1.0-x }; }
                if !clover { continue; }
                let xmk = self.dn[xm][k] as usize; let (a, b) = (self.up[xm][k] as usize, self.up[xk][m] as usize);
                let p2 = mul(&mul(&u[s][k], &dag(&u[a][m])), &mul(&dag(&u[xm][k]), &u[xm][m]));
                let p3 = mul(&mul(&dag(&u[xm][m]), &dag(&u[xmk][k])), &mul(&u[xmk][m], &u[xk][k]));
                let p4 = mul(&mul(&dag(&u[xk][k]), &u[xk][m]), &mul(&u[b][k], &dag(&u[s][m])));
                for c in 1..4 { for i in 0..R { let q = 0.25*(p1[c][i]+p2[c][i]+p3[c][i]+p4[c][i]); t[1][i] += 2.0*q*q; } } } }
            for j in 0..2 { for i in 0..R { o[j][i] += t[j][i] as f64 / self.v as f64; } } }
        o
    }
}
fn tree(n: usize, t: f64) -> (f64, f64) { let k: Vec<(f64, f64)> = (0..n).map(|j| { let x = PI*j as f64/n as f64; (4.0*x.sin().powi(2), x.cos().powi(2)) }).collect(); let mut s = (0.0, 0.0);
    for i in 1..n.pow(4) { let j = [i%n, i/n%n, i/n/n%n, i/n/n/n]; let q: f64 = j.iter().map(|&a| k[a].0).sum(); let w = (-2.0*t*q).exp(); let mut x = 0.0;
        for a in 0..4 { for b in a+1..4 { x += (k[j[a]].0+k[j[b]].0)*k[j[a]].1*k[j[b]].1; } } s.0 += 3.0*w; s.1 += w*x/q; } let v = n.pow(4) as f64; (s.0/v, s.1/v) }
fn cyc(l: &mut Lat<4>, grp: Grp, w: &Wt, k: usize, or: usize, g: &mut Rng, vg: &mut VRng) { for _ in 0..k { for o in 0..=or { l.sweep(grp, w, o == 0, g, vg); } } }
fn hash(key: &str) -> u64 { let mut h = 1469598103934665603u64; for c in key.bytes() { h = (h ^ c as u64).wrapping_mul(1099511628211); } h }
fn emit(out: &Mutex<std::fs::File>, s: String) { let mut o = out.lock().unwrap(); o.write_all(s.as_bytes()).unwrap(); o.flush().unwrap(); }
const CS: [f64; 3] = [0.2, 0.25, 0.3];
fn job_g(t: &[String], out: &Mutex<std::fs::File>) { // row: G,weight,N,seed,replica,cfgs, means of plaq, then gP,gC for each c, over one block of cfgs
    let grp = if t[1].starts_with('u') { Grp::U1 } else { Grp::Su2 }; let (nn, cf): (usize, usize) = (t[2].parse().unwrap(), t[3].parse().unwrap()); let key = format!("G,{},{},{}", t[1], nn, t[4]);
    let lf = load(&t[1]); let w = build_h(&lf, &lf, grp); let mut g = Rng::new(hash(&key)); let mut vg = VRng::new(&mut g); let t0 = std::time::Instant::now();
    let mut l = if nn >= 12 { let m = nn/2; let mut a = Lat::<4>::new([m; 4], grp, grp == Grp::Su2, &mut g); cyc(&mut a, grp, &w, 150, 4, &mut g, &mut vg);
        let mut b = Lat::<4>::new([nn; 4], grp, false, &mut g); for s in 0..b.v { let c = [s%nn%m, s/nn%nn%m, s/nn/nn%nn%m, s/nn/nn/nn%m]; b.u[s] = a.u[c[0]+m*(c[1]+m*(c[2]+m*c[3]))]; } cyc(&mut b, grp, &w, 60, 4, &mut g, &mut vg); b }
        else { let mut a = Lat::<4>::new([nn; 4], grp, grp == Grp::Su2, &mut g); cyc(&mut a, grp, &w, 200, 4, &mut g, &mut vg); a };
    let hs: f64 = std::env::var("HS").map(|x| x.parse().unwrap()).unwrap_or(1.0);
    let ts: Vec<(f64, (f64, f64))> = CS.iter().map(|c| { let t = (c*nn as f64).powi(2)/8.0; (t, tree(nn, t)) }).collect();
    let mut z = vec![[[Z; 3]; 4]; l.v]; let skip = (nn/3).max(3); let nb = 4; let mut acc = vec![[0.0f64; R]; 7]; let mut cnt = 0;
    for c in 0..cf { if c > 0 { cyc(&mut l, grp, &w, skip, 4, &mut g, &mut vg); }
        let keep = l.u.clone(); let mut t = 0.0; let mut r: Vec<[f64; R]> = vec![l.energies(false)[0].map(|x| 1.0 - x/24.0)];
        for x in &ts { while t < x.0 - 1e-9 { let h = (hs * if t < 0.3 { 0.06f64 } else if t < 1.0 { 0.1 } else { 0.2 }).min(x.0 - t);
                l.stage(&mut z, h as f32, 0.25, 0.0); l.stage(&mut z, h as f32, 8.0/9.0, -17.0/9.0); l.stage(&mut z, h as f32, 0.75, -1.0); t += h; }
            let e = l.energies(true); r.push(e[0].map(|y| y/x.1.0)); r.push(e[1].map(|y| y/x.1.1)); }
        l.u = keep; for j in 0..7 { for i in 0..R { acc[j][i] += r[j][i]; } } cnt += 1;
        if (c+1) % cf.div_ceil(nb) == 0 || c+1 == cf { let mut s = String::new(); for i in 0..R { s += &format!("{key},{i},{cnt}"); for a in &acc { s += &format!(",{:.7}", a[i]/cnt as f64); } s += "\n"; } emit(out, s); acc = vec![[0.0; R]; 7]; cnt = 0; } }
    println!("{key} fiterr {:.1e} {:.0} s", w.err, t0.elapsed().as_secs_f64()); }
fn job_d(t: &[String], out: &Mutex<std::fs::File>) { // row: D,wA,wB,s,L,box,seed,replica,meas, means of H and three control variates (whole box)
    let (fa, fb) = (load(&t[1]), load(&t[2])); let s: f64 = t[3].parse().unwrap(); let (l, n): (usize, usize) = (t[4].parse().unwrap(), t[5].parse().unwrap());
    let f: Vec<f64> = (0..NT).map(|i| (1.0-s)*fa[i]+s*fb[i]).collect(); let dh: Vec<f64> = (0..NT).map(|i| fb[i]-fa[i]).collect(); let w = build_h(&f, &dh, Grp::Su2); let t0 = std::time::Instant::now();
    for (nm, bx, k) in [("h", [l, 2*l, 2*l, 2*l], 2*n), ("b", [2*l; 4], n)] {
        let key = format!("D,{},{},{},{l},{nm},{}", t[1], t[2], t[3], t[6]); let mut g = Rng::new(hash(&key)); let mut vg = VRng::new(&mut g); let mut a = Lat::<4>::new(bx, Grp::Su2, true, &mut g);
        cyc(&mut a, Grp::Su2, &w, 150, 2, &mut g, &mut vg); let nb = 8; let per = k.div_ceil(nb*R);
        for _ in 0..nb { let mut m = [[0.0; R]; 4]; for _ in 0..per { cyc(&mut a, Grp::Su2, &w, 1, 2, &mut g, &mut vg); let o = a.measure(Grp::Su2, &w); for j in 0..4 { for i in 0..R { m[j][i] += o[j][i]; } } }
            let mut q = String::new(); for i in 0..R { q += &format!("{key},{i},{per}"); for j in 0..4 { q += &format!(",{:.5}", m[j][i]/per as f64); } q += "\n"; } emit(out, q); } }
    println!("D {:?} fiterr {:.1e} {:.0} s", &t[1..], w.err, t0.elapsed().as_secs_f64()); }
fn main() {
    let a: Vec<String> = std::env::args().collect(); if a[1] == "prep" { std::fs::create_dir_all(&a[2]).unwrap(); prep(&a[2]); return; }
    let txt = std::fs::read_to_string(&a[2]).unwrap(); let mut jobs: Vec<Vec<String>> = txt.lines().map(|l| l.split_whitespace().map(|x| x.to_string()).collect()).filter(|v: &Vec<String>| v.len() >= 5).collect(); jobs.reverse();
    let jobs = Mutex::new(jobs); let out = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).unwrap());
    std::thread::scope(|sc| { for _ in 0..a[4].parse::<usize>().unwrap() { sc.spawn(|| loop { let j = jobs.lock().unwrap().pop(); match j { Some(t) => if t[0] == "G" { job_g(&t, &out) } else { job_d(&t, &out) }, None => break } }); } });
}
