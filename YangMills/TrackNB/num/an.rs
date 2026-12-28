// Track NB: defect curves and the one-step table from raw.csv.   rustc -O an.rs; ./an <raw.csv> <mode> [reps]
// modes: curves | pairs | d2 (2D: <H> against the exact character sum) ; reps: comma list, default all
// D(b) = D(b0) + spline integral of dD/db = 2 H_small - H_big. D(b0) = 6 (2L)^3 u^(4L) + (L = 2) 96 u^8 with 50% error
// (u1, 4D: twice the first term). Errors: linear propagation through the spline; grid = |spline - trapezoid| / 4.
#[allow(dead_code)]
#[path = "nb.rs"]
mod nb;
use std::collections::BTreeMap;
type Key = (String, u32, usize, usize);
fn spline_int(x: &[f64], y: &[f64]) -> Vec<f64> { // cumulative integral of the natural cubic spline
    let n = x.len(); let mut m = vec![0.0; n]; let (mut c, mut d) = (vec![0.0; n], vec![0.0; n]);
    for i in 1..n-1 { let (a, b) = (x[i]-x[i-1], x[i+1]-x[i]); let r = 6.0*((y[i+1]-y[i])/b - (y[i]-y[i-1])/a); let p = 2.0*(a+b) - a*c[i-1]; c[i] = b/p; d[i] = (r - a*d[i-1])/p; }
    for i in (1..n-1).rev() { m[i] = d[i] - c[i]*m[i+1]; }
    let mut o = vec![0.0]; for i in 1..n { let h = x[i]-x[i-1]; o.push(o[i-1] + h*(y[i]+y[i-1])/2.0 - h*h*h*(m[i]+m[i-1])/24.0); } o
}
struct Curve { x: Vec<f64>, y: Vec<f64>, e: Vec<f64>, d: Vec<f64>, s: Vec<f64>, g: Vec<f64> }
fn curve(k: &Key, p: &BTreeMap<u64, [Vec<(f64, f64)>; 2]>) -> Option<Curve> {
    let comb = |v: &Vec<(f64, f64)>| { let w: f64 = v.iter().map(|a| 1.0/a.1/a.1).sum(); (v.iter().map(|a| a.0/a.1/a.1).sum::<f64>()/w, w.powf(-0.5)) };
    let (mut x, mut y, mut e) = (vec![], vec![], vec![]);
    for (b, v) in p { if v[0].is_empty() || v[1].is_empty() { continue; } let (s, l) = (comb(&v[0]), comb(&v[1])); x.push(f64::from_bits(*b)); y.push(2.0*s.0 - l.0); e.push((4.0*s.1*s.1 + l.1*l.1).sqrt()); }
    if x.len() < 3 { return None; }
    let g = nb::grp(&k.0); let (l, dd) = (k.3 as f64, k.1 as i32);
    let f = nb::weight(g, k.1 as usize, k.2, x[0]); let u = nb::chars(g, &f, 1.0, 2)/nb::chars(g, &f, 1.0, 1);
    let mut d0 = (dd-1)as f64*2.0*(2.0*l).powi(dd-1)/1.0*u.powf(4.0*l)/1.0; if k.0 == "u1" { d0 *= 2.0; } if k.3 == 2 { d0 += 96.0*u.powi(8); }
    let n = x.len(); let si = spline_int(&x, &y); let mut var = vec![0.0; n];
    for i in 0..n { let mut t = vec![0.0; n]; t[i] = e[i]; let r = spline_int(&x, &t); for j in 0..n { var[j] += r[j]*r[j]; } }
    let mut tr = vec![0.0]; for i in 1..n { tr.push(tr[i-1] + (x[i]-x[i-1])*(y[i]+y[i-1])/2.0); }
    Some(Curve { d: si.iter().map(|a| a + d0).collect(), s: var.iter().map(|v| (v + d0*d0/4.0).sqrt()).collect(), g: (0..n).map(|i| (si[i]-tr[i]).abs()/4.0).collect(), x, y, e })
}
// curve value at b: local integration of the spline between nodes (linear interpolation of errors)
fn at(c: &Curve, b: f64) -> Option<(f64, f64)> { let n = c.x.len(); if b < c.x[0]-1e-9 || b > c.x[n-1]+1e-9 { return None; }
    let i = (1..n).find(|&i| b <= c.x[i]+1e-9).unwrap(); let h = c.x[i]-c.x[i-1]; let t = (b-c.x[i-1])/h; // Hermite: values and slopes known at both ends
    let v = c.d[i-1]*(1.0+2.0*t)*(1.0-t)*(1.0-t) + h*c.y[i-1]*t*(1.0-t)*(1.0-t) + c.d[i]*t*t*(3.0-2.0*t) + h*c.y[i]*t*t*(t-1.0);
    let e = |j: usize| (c.s[j].powi(2) + c.g[j].powi(2)).sqrt(); Some((v, e(i-1)*(1.0-t) + e(i)*t)) }
fn bs() -> usize { std::env::var("BB").map(|x| x.parse().unwrap()).unwrap_or(2) }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let reps: Option<Vec<&str>> = a.get(3).map(|s| s.split(',').collect());
    let mut m: BTreeMap<Key, BTreeMap<u64, [Vec<(f64, f64)>; 2]>> = BTreeMap::new();
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() { let t: Vec<&str> = l.split(',').collect(); if let Some(r) = &reps { if !r.contains(&t[6]) { continue; } }
        let p = |i: usize| t[i].parse::<f64>().unwrap(); let e = p(10).max(p(11)*0.9);
        m.entry((t[0].into(), t[1].parse().unwrap(), t[2].parse().unwrap(), t[3].parse().unwrap())).or_default().entry(p(4).to_bits()).or_default()[(t[5] == "big") as usize].push((p(9), e)); }
    if a[2] == "d2" { let mut chi = (0.0, 0);
        for ((g, d, n, l), p) in &m { if *d != 2 { continue; } let gr = nb::grp(g); for (b, v) in p { let b = f64::from_bits(*b); let (l, e) = (*l as i32, 1e-3);
            let z = |b: f64, ar: i32| { let f = nb::weight(gr, 2, *n, b); let s = nb::chars(gr, &f, 1.0, 1); let nn = f.len() as f64;
                let norm = if g == "su2" { 2.0/nn } else { 1.0/nn }; let mut q = 0.0; for j in 1..60 { q += (nb::chars(gr, &f, 1.0, j)/s).powi(ar)*if g == "u1" && j > 1 { 2.0 } else { 1.0 }; } q.ln() + ar as f64*(s*norm).ln() };
            for bx in 0..2 { let ar = if bx == 0 { 2*l*l } else { 4*l*l }; let ex = (z(b+e, ar) - z(b-e, ar))/2.0/e; for (x, s) in &v[bx] { let t = (x-ex)/s; chi.0 += t*t; chi.1 += 1; println!("{g} 2D n {n} L {l} beta {b:.2} box {bx}: H {x:.5} +- {s:.5} exact {ex:.5}  dev {t:+.1}"); } } } }
        println!("chi2 {:.1} for {} values", chi.0, chi.1); return; }
    let c: BTreeMap<Key, Curve> = m.iter().filter(|x| x.0.1 != 2).filter_map(|(k, p)| curve(k, p).map(|c| (k.clone(), c))).collect();
    if a[2] == "curves" { for (k, c) in &c { println!("# {} d {} n {} L {}\n# beta  D  stat  grid  dD/db  err", k.0, k.1, k.2, k.3); for i in 0..c.x.len() { println!("{:.3} {:8.3} {:.3} {:.3} {:8.2} {:.2}", c.x[i], c.d[i], c.s[i], c.g[i], c.y[i], c.e[i]); } } return; }
    for ((g, d, n, l), hi) in &c { let bs = bs(); if l % bs != 0 { continue; } if let Some(lo) = c.get(&(g.clone(), *d, n+1, l/bs)) {
        println!("# {g} d {d}: n = {n}, L = {} -> {l}\n#  beta  D[f_n]({l})   +-    D[f_n+1]({})   +-    margin   +-   sigma", l/bs, l/bs);
        for &b in hi.x.iter() { if let (Some(p), Some(q)) = (at(hi, b), at(lo, b)) { let e = p.1.hypot(q.1); println!("{b:.3} {:8.3} {:.3} {:8.3} {:.3} {:+8.3} {:.3} {:+6.1}", p.0, p.1, q.0, q.1, q.0-p.0, e, (q.0-p.0)/e); } } } }
}
