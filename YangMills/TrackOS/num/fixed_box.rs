// Track OS. Exact beta -> infinity constant of the box defect at fixed L (paper derivation in docs/tracks/OS.md).
// SU(2), d = 4: D_f(L) = (3/2) log k + log log k + C(L) + O(1/log k), k = curvature of f at 1.
// C(L) = 2 a(L x (2L)^3) - a((2L)^4) + const,  a(box) = (3/2) log V - 3 log det'(Laplacian).
// Build: rustc -O fixed_box.rs
use std::f64::consts::PI;
fn logdetp(n: &[usize]) -> f64 { // last direction summed in closed form
    let (t, r) = n.split_last().unwrap(); let t = *t as f64;
    let mut m = vec![0.0f64];
    for &k in r { let mut o = Vec::with_capacity(m.len()*k);
        for x in &m { for j in 0..k { o.push(x + 4.0*(PI*j as f64/k as f64).sin().powi(2)); } } m = o; }
    let (mut s, mut c) = (2.0*t.ln(), 0.0f64); // zero spatial mode: product of 2-2cos over k != 0 is t^2
    for x in &m[1..] { let w = 2.0*(x.sqrt()/2.0).asinh(); let y = t*w + 2.0*(-(-t*w).exp()).ln_1p() - c; let z = s+y; c = (z-s)-y; s = z; }
    s
}
fn brute(n: &[usize]) -> f64 { let mut m = vec![0.0f64]; for &k in n { let mut o = vec![]; for x in &m { for j in 0..k { o.push(x+4.0*(PI*j as f64/k as f64).sin().powi(2)); } } m = o; } m[1..].iter().map(|x| x.ln()).sum() }
fn main() {
    for n in [[2usize,4,4,4],[3,6,6,6],[8,8,8,8]] { println!("check {:?}: {:.12} direct {:.12}", n, logdetp(&n), brute(&n)); }
    let a = |n: [usize;4]| 1.5*(n.iter().product::<usize>() as f64).ln() - 3.0*logdetp(&n);
    // d = 5: D = (9/4) log k + C5(L); decimation doubles k, so the comparison is C5(2L) - C5(L) - (9/4) log 2.
    let a5 = |n: [usize;5]| 2.25*(n.iter().product::<usize>() as f64).ln() - 4.5*logdetp(&n);
    let c5 = |l: usize| 2.0*a5([2*l,2*l,2*l,2*l,l]) - a5([2*l;5]);
    for l in [1usize,2,3,4,6,8,12] { let x = c5(2*l)-c5(l)-2.25*2f64.ln(); println!("5D  L {l:3}  D_f(2L) - D_Phi f(L) -> {x:+.6}  times L^2 {:+.4}", x*(l*l) as f64); }
    println!("4D SU(2) below; U(1) is exactly one third of it");
    let c = |l: usize| 2.0*a([2*l,2*l,2*l,l]) - a([2*l;4]);
    for l in [1usize,2,3,4,5,6,8,10,12,16,20,24,32,48,64] {
        let (x,y) = (c(l),c(2*l)); println!("L {l:3}  C(L) {x:.8}  C(2L)-C(L) {:+.8}  times L^2 {:+.5}", y-x, (y-x)*(l*l) as f64); }
}
