// Track IP: second order at s = 0 in the Gaussian theory (weak coupling, fixed box), exact lattice sums.
// V = 1/2 sum_p v_p q_p^2, q the free field strength: D''(0) = 1/2 (2 tr_half - tr_full)(v P v P) per colour component,
// P(k) = d(k) d(k)^* / |k^|^2 on the six planes, zero mode left out. Build: rustc -O gauss.rs
use std::f64::consts::PI;
const PL: [(usize,usize);6] = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
type M = [[(f64,f64);6];6];
fn p(k: [f64;4]) -> M { let h: Vec<(f64,f64)> = k.iter().map(|x| (x.cos()-1.0,x.sin())).collect(); let s: f64 = h.iter().map(|z| z.0*z.0+z.1*z.1).sum();
    let mut o = [[(0.0,0.0);6];6]; if s < 1e-12 { return o; } let mut d = [[(0.0,0.0);4];6]; for (i,&(m,n)) in PL.iter().enumerate() { d[i][n] = h[m]; d[i][m] = (-h[n].0,-h[n].1); }
    for i in 0..6 { for j in 0..6 { for a in 0..4 { let (x,y) = (d[i][a],d[j][a]); o[i][j].0 += (x.0*y.0+x.1*y.1)/s; o[i][j].1 += (x.1*y.0-x.0*y.1)/s; } } } o }
fn tr(n: [usize;4]) -> f64 { let mut t = 0.0;
    for a in 0..n[0] { for b in 0..n[1] { for c in 0..n[2] { for e in 0..n[3] { let x = [a,b,c,e]; let k: [f64;4] = std::array::from_fn(|i| 2.0*PI*x[i] as f64/n[i] as f64); let p0 = p(k);
        for q in 1..16usize { let bit = |r: usize| (q>>r)&1==1; let v: Vec<bool> = PL.iter().map(|&(m,n)| !bit(m)&&!bit(n)).collect(); if !v.iter().any(|z| *z) { continue; }
            let p1 = p(std::array::from_fn(|i| k[i]+if bit(i) {PI} else {0.0}));
            for i in 0..6 { if v[i] { for j in 0..6 { if v[j] { t += p1[i][j].0*p0[j][i].0-p1[i][j].1*p0[j][i].1; } } } } } } } } } t }
fn main() { for m in [2usize,4,6,8,12,16] { let (h,f) = (tr([m,2*m,2*m,2*m]),tr([2*m;4])); println!("M {m}: D''(0) per component {:.5}  (Var per site {:.5})", 0.5*(2.0*h-f), 0.5*f/(2*m).pow(4) as f64); } }
