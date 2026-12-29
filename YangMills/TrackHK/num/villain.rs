// Track HK. U(1) lattice gauge theory in 4D with its heat kernel h_t(θ) = Σ_m e^{-t m²/2} e^{imθ} (Villain).
// Closed form without monopoles, box N, V = ΠN:
//   log Z0 = (3V/2) log(2π/t) + (3/2) log(2π/t) + (1/2) log V - log det'(Laplacian) + Σ_planes log θ3(2π² V/(A² t)),
//   A the area of the plane, θ3(x) = Σ_n e^{-x n²}. Monopoles change log Z by O(V e^{-π²/t}).
// F0(t, L) = 2 log Z0(L x (2L)^3) - log Z0((2L)^4). Step tested: F0(t, 2L) <= max(F0(t', L), 0.0385), t' = SU(2)'s schedule sch M t.
// CRITERIA, fixed before the run:
//   check A: Z0 on the box 2x1x1x1 equals the exact Z = h_t(0)^6 h_{2t}(0)^3 up to a relative error 20 e^{-π²/t};
//   KILL if for t <= 1/2 the step fails at some L with V e^{-π²/t} < 0.01 t (V = (4L)^4), at M = 0 and at M = 5;
//   prediction: first failure near L = 5.1/sqrt(t) at M = 0, earlier at M = 5.
// Build: rustc -O villain.rs
use std::f64::consts::PI;
fn logdetp(n: &[usize]) -> f64 {
    let (t, r) = n.split_last().unwrap(); let t = *t as f64;
    let mut m = vec![0.0f64];
    for &k in r { let mut o = Vec::with_capacity(m.len()*k); for x in &m { for j in 0..k { o.push(x + 4.0*(PI*j as f64/k as f64).sin().powi(2)); } } m = o; }
    let (mut s, mut c) = (2.0*t.ln(), 0.0f64);
    for x in &m[1..] { let w = 2.0*(x.sqrt()/2.0).asinh(); let y = t*w + 2.0*(-(-t*w).exp()).ln_1p() - c; let z = s+y; c = (z-s)-y; s = z; }
    s
}
fn th(x: f64) -> f64 { 1.0 + 2.0*(1..60).map(|n| (-x*(n*n) as f64).exp()).sum::<f64>() }
fn h0(t: f64) -> f64 { 1.0 + 2.0*(1..400).map(|m| (-t*(m*m) as f64/2.0).exp()).sum::<f64>() }
fn flux(n: &[usize;4], t: f64) -> f64 { let v: f64 = n.iter().map(|&x| x as f64).product(); let mut s = 0.0;
    for i in 0..4 { for j in 0..i { let a = (n[i]*n[j]) as f64; s += th(2.0*PI*PI*v/(a*a*t)).ln(); } } s }
fn geo(n: &[usize;4]) -> f64 { 0.5*(n.iter().map(|&x| x as f64).product::<f64>()).ln() - logdetp(n) }
fn lz(n: &[usize;4], t: f64) -> f64 { let v: f64 = n.iter().map(|&x| x as f64).product(); 1.5*(v+1.0)*(2.0*PI/t).ln() + geo(n) + flux(n,t) }
fn lam(m: f64, k: f64) -> f64 { 3.0*PI*PI/11.0*k - 51.0/121.0*(1.0+k).ln() + m*(k/(1.0+k)).ln() }
fn sch(m: f64, t: f64) -> f64 { let k = 1.0/t; let y = lam(m,k) - 2f64.ln(); let (mut a, mut b) = (1e-12, k); for _ in 0..200 { let c = 0.5*(a+b); if lam(m,c) < y { a = c } else { b = c } } 1.0/b }
fn main() {
    for t in [0.3, 0.5, 1.0] { let e = 6.0*h0(t).ln() + 3.0*h0(2.0*t).ln(); println!("check A t {t}: closed {:.10} exact {:.10} diff {:+.2e} allowed {:.2e}", lz(&[2,1,1,1],t), e, lz(&[2,1,1,1],t)-e, 20.0*(-PI*PI/t).exp()); }
    let ls = [2usize,3,4,6,8,10,12,16,20,24,32,40,48]; // boxes up to (4L)^4 = 192^4
    let g: Vec<(f64,f64)> = ls.iter().map(|&l| (2.0*geo(&[2*l,2*l,2*l,l]) - geo(&[2*l;4]), 2.0*geo(&[4*l,4*l,4*l,2*l]) - geo(&[4*l;4]))).collect();
    for (i,l) in ls.iter().enumerate() { println!("L {l:3}  h(2L)-h(L) {:+.6}  times L^2 {:+.3}", g[i].1-g[i].0, (g[i].1-g[i].0)*(l*l) as f64); }
    let f = |c: f64, t: f64| 1.5*(2.0*PI/t).ln() + c + 2.0*flux(&[2,2,2,1],t) - flux(&[2,2,2,2],t);
    for m in [0.0, 5.0] { for t in [0.5, 0.35, 0.25, 0.1, 0.05, 0.02] { let u = sch(m,t); let mut first = 0;
        print!("M {m} t {t} t' {u:.5}  F(t,2L)-max(F(t',L),d):");
        for (i,l) in ls.iter().enumerate() { let x = f(g[i].1,t) - f(g[i].0,u).max(0.0385); if x > 0.0 && first == 0 { first = *l; } if [4,8,16,32,48].contains(l) { print!(" {l}:{x:+.4}"); } }
        let mono = if first > 0 { ((4*first) as f64).powi(4)*(-PI*PI/t).exp() } else { f64::NAN };
        println!("  F(t,2L=96) {:.3}  first failure L {first}  5.1/sqrt t {:.1}  V e^(-pi^2/t) {mono:.1e} ok {}", f(g[12].1,t), 5.1/t.sqrt(), mono < 0.01*t); } }
}
