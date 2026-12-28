// Track SP: one-loop coupling of each plane for SU(2) on a lattice with spacings a_mu in {1, b} (evidence only).
// Weight per plaquette: -log f = kappa w theta^2/2, w = V/(a_mu^2 a_nu^2), cos theta = tr/2 (heat-kernel shape at large kappa).
// Background B_mu(x) = eps cos(2 pi x_nu/N) in the third colour direction, background gauge, physical box N^4 for every lattice,
// charged fields with half a unit of momentum in each direction (the same infrared cutoff for every lattice).
// Prints C_pl: Gamma = (1/2) w sum F^2 (kappa + C_pl). C(lattice) - C(isotropic, a = 1) compares lattices at equal physics.
//   oneloop <b> <N>            the table;   oneloop w <N>   check: Wilson shape, slopes at xi = 1 against Karsch's coefficients. Build: rustc -O -C target-cpu=native oneloop.rs
use std::f64::consts::PI;
#[derive(Clone, Copy)] struct C(f64, f64);
impl C { fn m(self, o: C) -> C { C(self.0*o.0-self.1*o.1, self.0*o.1+self.1*o.0) } fn cj(self) -> C { C(self.0,-self.1) } }
const O: C = C(0.0,0.0);
fn e(t: f64) -> C { C(t.cos(), t.sin()) }
// log det of a positive Hermitian matrix (Cholesky)
fn ld(a: &mut Vec<C>, n: usize) -> f64 { let mut s = 0.0;
    for j in 0..n { let d = a[j*n+j].0; if d <= 0.0 { return f64::NAN; } s += d.ln();
        let row: Vec<C> = a[j*n..j*n+n].to_vec();
        for i in j+1..n { let f = C(row[i].0/d, -row[i].1/d); if f.0==0.0 && f.1==0.0 { continue; }
            let r = &mut a[i*n..i*n+n]; for k in i..n { let z = row[k]; r[k].0 -= f.0*z.0-f.1*z.1; r[k].1 -= f.0*z.1+f.1*z.0; } } } s }
type Row = Vec<(usize, C)>; // sparse row: (column, value)
fn add(m: &mut [C], n: usize, l: &Row, r: &Row, c: C) { for &(i,x) in l { for &(j,y) in r { let z = x.cj().m(y).m(c); m[i*n+j].0 += z.0; m[i*n+j].1 += z.1; } } }
fn sc(r: &Row, c: C) -> Row { r.iter().map(|&(i,x)| (i,x.m(c))).collect() }
// charged-sector log det M - 2 log det K at background strength eps
fn gam(a: [f64;4], mu: usize, nu: usize, n: usize, k: [f64;4], eps: f64, wil: bool, neu: bool) -> f64 {
    let ch = if neu {0.0} else {2.0}; // charge of the fluctuation
    let v: f64 = a.iter().product(); let id = |r: usize, x: usize| r*n+(x%n); let dim = 4*n;
    let b = |r: usize, x: usize| if r==mu { eps*(2.0*PI*(x%n) as f64/n as f64).cos() } else { 0.0 };
    // forward shift of component s in direction r, evaluated at x: phase * c_s(x + r)
    let sh = |r: usize, s: usize, x: usize| -> (usize, C) { if r==nu { (id(s,x+1), e(k[nu])) } else { (id(s,x), e(k[r]+ch*b(r,x))) } };
    let mut m = vec![O; dim*dim]; let mut g = vec![O; n*n];
    for x in 0..n { for r in 0..4 { for s in 0..4 { if r==s { continue; } let mn = (r==mu&&s==nu)||(r==nu&&s==mu); if mn && r!=mu { continue; } if !mn && r>s { continue; }
            let w = v/(a[r]*a[r]*a[s]*a[s]); let f = if mn { b(mu,x)-b(mu,x+1) } else { 0.0 };
            let ph = e(ch*f); let neg = C(-ph.0,-ph.1);
            let (i2,z2) = sh(r,s,x); let (i3,z3) = sh(s,r,x);
            let xs: [Row;4] = [vec![(id(r,x),C(1.0,0.0))], vec![(i2,z2)], sc(&vec![(i3,z3)],neg), vec![(id(s,x),neg)]];
            let q: Row = xs.iter().flatten().cloned().collect(); let gg = if f==0.0 {1.0} else if wil { f.cos() } else if neu {1.0} else { f*f.cos()/f.sin() }; let fs = if neu {0.0} else if wil { f.sin() } else { f };
            add(&mut m, dim, &q, &q, C(w*gg,0.0));
            if fs != 0.0 { for i in 0..4 { for j in i+1..4 { add(&mut m, dim, &xs[i], &xs[j], C(0.0,-w*fs)); add(&mut m, dim, &xs[j], &xs[i], C(0.0,w*fs)); } } } } }
        let mut q: Row = vec![]; // backward divergence
        for r in 0..4 { let c = 1.0/(a[r]*a[r]); q.push((id(r,x),C(c,0.0)));
            let (y,z) = if r==nu { (x+n-1, e(-k[nu])) } else { (x, e(-k[r]-ch*b(r,x))) }; q.push((id(r,y),C(-c*z.0,-c*z.1)));
            let (j,z) = sh(r,0,x); let d: Row = vec![(x,C(1.0,0.0)),(j,C(-z.0,-z.1))]; add(&mut g, n, &d, &d, C(c,0.0)); }
        add(&mut m, dim, &q, &q, C(v,0.0)); }
    ld(&mut m, dim) - 2.0*ld(&mut g, n) }
fn c_pl(a: [f64;4], mu: usize, nu: usize, big: usize, wil: bool) -> f64 {
    let gam = |a,mu,nu,n,k,h| gam(a,mu,nu,n,k,h,wil,false) + if wil {0.5*gam(a,mu,nu,n,k,h,true,true)} else {0.0};
    let n: Vec<usize> = a.iter().map(|x| (big as f64/x).round() as usize).collect(); let o: Vec<usize> = (0..4).filter(|r| *r!=mu && *r!=nu).collect();
    let mut jobs = vec![]; for i in 0..n[mu] { for j in 0..n[o[0]]/2+n[o[0]]%2 { for l in 0..n[o[1]]/2+n[o[1]]%2 { 
        let wt = (if 2*j+1==n[o[0]] {1.0} else {2.0})*(if 2*l+1==n[o[1]] {1.0} else {2.0}); jobs.push((i,j,l,wt)); } } }
    let h = 0.1/big as f64*a[mu]; let nt = 4; let f = |s: usize| 2.0*PI*(s as f64+0.5);
    let tot: Vec<f64> = std::thread::scope(|sc| { let hs: Vec<_> = (0..nt).map(|t| { let (jobs,n,o,gam) = (&jobs,&n,&o,&gam); sc.spawn(move || { let mut r = [0.0;2];
        for q in jobs.iter().skip(t).step_by(nt) { let mut k = [0.0;4]; k[mu]=f(q.0)/n[mu] as f64; k[o[0]]=f(q.1)/n[o[0]] as f64; k[o[1]]=f(q.2)/n[o[1]] as f64; k[nu]=PI/n[nu] as f64;
            let z = gam(a,mu,nu,n[nu],k,0.0); r[0] += q.3*(gam(a,mu,nu,n[nu],k,h)-z); r[1] += q.3*(gam(a,mu,nu,n[nu],k,2.0*h)-z); } r }) }).collect();
        hs.into_iter().map(|x| x.join().unwrap()).fold(vec![0.0;2], |s,r| vec![s[0]+r[0],s[1]+r[1]]) });
    let w = a.iter().product::<f64>()/(a[mu]*a[mu]*a[nu]*a[nu]); let vp = (n[mu]*n[o[0]]*n[o[1]]) as f64;
    let ff = |h: f64| (0..n[nu]).map(|x| (h*((2.0*PI*x as f64/n[nu] as f64).cos()-(2.0*PI*(x+1) as f64/n[nu] as f64).cos())).powi(2)).sum::<f64>()*vp*w/2.0;
    let (c1,c2) = (tot[0]/ff(h), tot[1]/ff(2.0*h)); (4.0*c1-c2)/3.0 }
fn main() { if std::env::args().nth(1).unwrap()=="w" { let big: usize = std::env::args().nth(2).unwrap().parse().unwrap(); let x = big as f64;
        println!("N {big}  Wilson - heat kernel, isotropic: {:.5} (paper -5/12 = {:.5})", c_pl([1.0;4],0,1,big,true)-c_pl([1.0;4],0,1,big,false), -5.0/12.0);
        let (u,d) = (x/(x-2.0), x/(x+2.0)); let f = |mu,nu| (c_pl([u,1.0,1.0,1.0],mu,nu,big,true)-c_pl([d,1.0,1.0,1.0],mu,nu,big,true))/(u/d).ln();
        println!("dC/dlog a_0 at a_0 = 1, Wilson, plane with 0: {:.5} {:.5}, without 0: {:.5}", f(0,1), f(1,0), f(1,2)); return; }
    let g: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (b,n) = (g[0] as f64,g[1]);
    let c0 = c_pl([1.0;4],0,1,n,false); println!("b {b} N {n}  C(1,1,1,1) = {c0:.6}   11 log b/(3 pi^2) = {:.6}", 11.0*b.ln()/(3.0*PI*PI));
    for s in 1..=4usize { let a: [f64;4] = std::array::from_fn(|i| if i<s {b} else {1.0});
        for (mu,nu) in [(0,1),(0,3),(3,0),(2,3)] { let gl = (mu<s) as usize+(nu<s) as usize; if (mu,nu)==(2,3) && s!=2 && s!=1 { continue; } if s==4 && (mu,nu)!=(0,1) { continue; }
            println!("coarse directions {s}, of these in the plane {gl} (pol {mu}, mom {nu}): C - C0 = {:.6}", c_pl(a,mu,nu,n,false)-c0); } } }
