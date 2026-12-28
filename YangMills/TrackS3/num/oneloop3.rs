// Track S3 (evidence only): one-loop constant of 3D SU(2) and the leading fixed-box defects. Build: rustc -O -C target-cpu=native oneloop3.rs
//   oneloop3 c <N...>  C(N) in Gamma = (1/2) sum F^2 (kappa + C(N)), weight -log f = kappa theta^2/2 (heat-kernel shape) and Wilson; isotropic N^3 box,
//                      background B_0 = eps cos(2 pi x_1/N) in colour 3, charged fields antiperiodic. C(N) = e - A N + O(1/N); kappa + e is 4/(g^2 a).
//                      Adapted from TrackSP/num/oneloop.rs (4D, checked there against 11/(3 pi^2) and -5/12).
//   oneloop3 h         H(L) = lim [D3(kappa, L) - log kappa] up to one constant, SU(2) and U(1):
//                      Z ~ C^V kappa^(-(3V-1)) det'(Lap)^(-1/2) int d^3a prod_p lam(p + a)^(-1)   (a = holonomy of the charged field; U(1): no integral)
//                      step at fixed box: D(f, bL) - D(f', L) -> H(bL) - H(L) + log b
use std::f64::consts::PI;
#[derive(Clone, Copy)] struct C(f64, f64);
impl C { fn m(self, o: C) -> C { C(self.0*o.0-self.1*o.1, self.0*o.1+self.1*o.0) } fn cj(self) -> C { C(self.0,-self.1) } }
fn e(t: f64) -> C { C(t.cos(), t.sin()) }
fn ld(a: &mut Vec<C>, n: usize) -> f64 { let mut s = 0.0;
    for j in 0..n { let d = a[j*n+j].0; if d <= 0.0 { return f64::NAN; } s += d.ln(); let row: Vec<C> = a[j*n..j*n+n].to_vec();
        for i in j+1..n { let f = C(row[i].0/d, -row[i].1/d); if f.0==0.0 && f.1==0.0 { continue; }
            let r = &mut a[i*n..i*n+n]; for k in i..n { let z = row[k]; r[k].0 -= f.0*z.0-f.1*z.1; r[k].1 -= f.0*z.1+f.1*z.0; } } } s }
type Row = Vec<(usize, C)>;
fn add(m: &mut [C], n: usize, l: &Row, r: &Row, c: C) { for &(i,x) in l { for &(j,y) in r { let z = x.cj().m(y).m(c); m[i*n+j].0 += z.0; m[i*n+j].1 += z.1; } } }
fn sc(r: &Row, c: C) -> Row { r.iter().map(|&(i,x)| (i,x.m(c))).collect() }
const D: usize = 3;
fn gam(n: usize, k: [f64; D], eps: f64, wil: bool, neu: bool) -> f64 { let (mu, nu) = (0, 1);
    let ch = if neu {0.0} else {2.0}; let id = |r: usize, x: usize| r*n+(x%n); let dim = D*n;
    let b = |r: usize, x: usize| if r==mu { eps*(2.0*PI*(x%n) as f64/n as f64).cos() } else { 0.0 };
    let sh = |r: usize, s: usize, x: usize| -> (usize, C) { if r==nu { (id(s,x+1), e(k[nu])) } else { (id(s,x), e(k[r]+ch*b(r,x))) } };
    let mut m = vec![C(0.0,0.0); dim*dim]; let mut g = vec![C(0.0,0.0); n*n];
    for x in 0..n { for r in 0..D { for s in 0..D { if r==s { continue; } let mn = (r==mu&&s==nu)||(r==nu&&s==mu); if mn && r!=mu { continue; } if !mn && r>s { continue; }
            let f = if mn { b(mu,x)-b(mu,x+1) } else { 0.0 }; let ph = e(ch*f); let neg = C(-ph.0,-ph.1);
            let (i2,z2) = sh(r,s,x); let (i3,z3) = sh(s,r,x);
            let xs: [Row;4] = [vec![(id(r,x),C(1.0,0.0))], vec![(i2,z2)], sc(&vec![(i3,z3)],neg), vec![(id(s,x),neg)]];
            let q: Row = xs.iter().flatten().cloned().collect(); let gg = if f==0.0 {1.0} else if wil { f.cos() } else if neu {1.0} else { f*f.cos()/f.sin() }; let fs = if neu {0.0} else if wil { f.sin() } else { f };
            add(&mut m, dim, &q, &q, C(gg,0.0));
            if fs != 0.0 { for i in 0..4 { for j in i+1..4 { add(&mut m, dim, &xs[i], &xs[j], C(0.0,-fs)); add(&mut m, dim, &xs[j], &xs[i], C(0.0,fs)); } } } } }
        let mut q: Row = vec![];
        for r in 0..D { q.push((id(r,x),C(1.0,0.0))); let (y,z) = if r==nu { (x+n-1, e(-k[nu])) } else { (x, e(-k[r]-ch*b(r,x))) }; q.push((id(r,y),C(-z.0,-z.1)));
            let (j,z) = sh(r,0,x); let d: Row = vec![(x,C(1.0,0.0)),(j,C(-z.0,-z.1))]; add(&mut g, n, &d, &d, C(1.0,0.0)); }
        add(&mut m, dim, &q, &q, C(1.0,0.0)); }
    ld(&mut m, dim) - 2.0*ld(&mut g, n) }
fn c_n(n: usize, wil: bool) -> f64 { let h = 0.1/n as f64; let f = |s: usize| 2.0*PI*(s as f64+0.5)/n as f64; let mut t = [0.0; 2];
    let gg = |k, x| gam(n,k,x,wil,false) + if wil {0.5*gam(n,k,x,true,true)} else {0.0};
    for i in 0..n { for j in 0..n { let k = [f(i), PI/n as f64, f(j)]; let z = gg(k,0.0); t[0] += gg(k,h)-z; t[1] += gg(k,2.0*h)-z; } }
    let ff = |h: f64| (0..n).map(|x| (h*((2.0*PI*x as f64/n as f64).cos()-(2.0*PI*(x+1) as f64/n as f64).cos())).powi(2)).sum::<f64>()*(n*n) as f64/2.0;
    (4.0*t[0]/ff(h)-t[1]/ff(2.0*h))/3.0 }
fn tp(n: usize, l: f64, a: f64) -> f64 { let w = 2.0*(l.sqrt()/2.0).asinh(); let x = n as f64*w; x + (1.0-2.0*(-x).exp()*a.cos()+(-2.0*x).exp()).ln() } // log prod over one direction
// log Y(box): U(1) part and holonomy integral, midpoint grid m^3
fn ly(b: [usize; 3], m: usize) -> (f64, f64) { let l = |k: usize, n: usize, a: f64| 4.0*((2.0*PI*k as f64+a)/(2.0*n as f64)).sin().powi(2);
    let mut d = 0.0; for i in 0..b[1] { for j in 0..b[2] { if i+j==0 { d += 2.0*(b[0] as f64).ln(); } else { d += tp(b[0], l(i,b[1],0.0)+l(j,b[2],0.0), 0.0); } } }
    let g: Vec<f64> = (0..m/2).map(|i| 2.0*PI*(i as f64+0.5)/m as f64).collect(); let mut v = vec![];
    for &x in &g { for &y in &g { let q: Vec<f64> = (0..b[1]*b[2]).map(|s| l(s%b[1],b[1],x)+l(s/b[1],b[2],y)).collect(); for &z in &g { v.push(-q.iter().map(|&t| tp(b[0],t,z)).sum::<f64>()); } } }
    let mx = v.iter().cloned().fold(f64::MIN, f64::max); (-0.5*d, mx + (v.iter().map(|x| (x-mx).exp()).sum::<f64>()/v.len() as f64).ln()) }
fn hh(l: usize, m: usize) -> (f64, f64) { let (h, b) = (ly([l,2*l,2*l],m), ly([2*l;3],m)); let u = 2.0*h.0-b.0; (u + 2.0*h.1-b.1, u) }
fn main() { let a: Vec<String> = std::env::args().collect();
    if a[1]=="c" { let ns: Vec<usize> = a[2..].iter().map(|x| x.parse().unwrap()).collect(); let mut v = vec![];
        for &n in &ns { let (x,y) = (c_n(n,false), c_n(n,true)); println!("N {n:3}  C_heat {x:.6}  C_wilson {y:.6}  difference {:.6} (tadpole -5/9 = {:.6})", y-x, -5.0/9.0); v.push((n as f64,x)); }
        for w in v.windows(3) { // e - A N + c/N through three sizes
            let (p,q,r) = (w[0],w[1],w[2]); let f = |a:(f64,f64),b:(f64,f64)| ((a.1-b.1)/(a.0-b.0), (1.0/a.0-1.0/b.0)/(a.0-b.0)); let (s1,t1) = f(p,q); let (s2,t2) = f(q,r); let c = (s1-s2)/(t1-t2); let sl = s1-c*t1; println!("fit {} {} {}: e = {:.5}  A = {:.5}  c = {:.4}", p.0,q.0,r.0, p.1-sl*p.0-c/p.0, -sl, c); } }
    else { let ls = [1,2,3,4,6,8,9,12,16,18,24]; let f = |l: usize| { let v: Vec<(f64,f64)> = [16,32,64].iter().map(|&m| hh(l, if l > 9 { m/2 } else { m })).collect(); let (r1,r2) = (2.0*v[1].0-v[0].0, 2.0*v[2].0-v[1].0); (r2, v[0].1, (r2-r1).abs()) };
        let t: Vec<(usize,(f64,f64,f64))> = ls.iter().map(|&l| (l,f(l))).collect(); let g = |l| t.iter().find(|x| x.0==l).map(|x| x.1);
        println!("L  SU2: H(L)+log L, H(2L)-H(L)+log 2, H(3L)-H(L)+log 3, grid err | U1: the same"); for &(l,x) in &t { let y = |q: Option<(f64,f64,f64)>, s: usize, b: f64| q.map_or("-".into(), |z| format!("{:+.5}", if s==0 { z.0-x.0 } else { z.1-x.1 } + b.ln())); let z = (l as f64).ln();
            println!("{l:2}  {:.5} {} {} ({:.0e}) | {:.5} {} {}", x.0+z, y(g(2*l),0,2.0), y(g(3*l),0,3.0), x.2, x.1+z, y(g(2*l),1,2.0), y(g(3*l),1,3.0)); } } }
