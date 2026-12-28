// Track NW. Tests of scale concavity  D(L) D(4L) <= D(2L)^2  in solvable models.
// Build: rustc -O concave.rs
use std::f64::consts::PI;
// ---------- 2D gauge theory on a torus of area A (heat kernel): Z = sum over irreps exp(-A c)
fn z_su2(a:f64)->f64{ let mut s=0.0; let mut n=1.0f64; loop{ let t=(-a*(n*n-1.0)/4.0).exp(); s+=t; if t<1e-18*s {break} n+=1.0;} s }
fn z_u1(a:f64)->f64{ let mut s=1.0; let mut n=1.0f64; loop{ let t=2.0*(-a*n*n).exp(); s+=t; if t<1e-18*s {break} n+=1.0;} s }
fn d2(z:&dyn Fn(f64)->f64,a:f64)->f64{ 2.0*z(a).ln()-z(2.0*a).ln() }
// ---------- 2D O(N), N = infinity, nearest neighbour, torus T x S. Returns log Z / N up to an extensive term.
// log Z/N = min over s>0 of  beta V s/2 - (1/2) sum_k log(khat^2 + s)   (constants per site dropped)
fn logdet(t:usize,s:usize,m:f64)->(f64,f64){ // sum log, and d/dm
    let tf=t as f64; let (mut a,mut b)=(0.0,0.0);
    for j in 0..s { let x=m+4.0*(PI*j as f64/s as f64).sin().powi(2);
        let w=2.0*(x.sqrt()/2.0).asinh(); let e=(-w*tf).exp();
        a+=w*tf+2.0*(-e).ln_1p(); b+=tf*(1.0+e)/(1.0-e)/(x*(x+4.0)).sqrt(); }
    (a,b) }
fn f_on(beta:f64,t:usize,s:usize)->(f64,f64){ let v=(t*s) as f64; let (mut lo,mut hi)=(-60.0f64,6.0f64);
    for _ in 0..200 { let u=0.5*(lo+hi); if logdet(t,s,u.exp()).1/v>beta {lo=u} else {hi=u} }
    let m=(0.5*(lo+hi)).exp(); (0.5*beta*v*m-0.5*logdet(t,s,m).0, m) }
fn d_on(beta:f64,l:usize)->f64{ 2.0*f_on(beta,l,2*l).0-f_on(beta,2*l,2*l).0 }
// ---------- C(L) of Track OS (4D SU(2), fixed box, beta -> infinity)
fn logdetp(n:&[usize])->f64{ let (t,r)=n.split_last().unwrap(); let t=*t as f64; let mut m=vec![0.0f64];
    for &k in r { let mut o=vec![]; for x in &m { for j in 0..k { o.push(x+4.0*(PI*j as f64/k as f64).sin().powi(2)); } } m=o; }
    let mut s=2.0*t.ln(); for x in &m[1..] { let w=2.0*(x.sqrt()/2.0).asinh(); s+=t*w+2.0*(-(-t*w).exp()).ln_1p(); } s }
fn c4(l:usize)->f64{ let a=|n:[usize;4]| 1.5*(n.iter().product::<usize>() as f64).ln()-3.0*logdetp(&n); 2.0*a([2*l,2*l,2*l,l])-a([2*l;4]) }
fn main(){
    println!("2D gauge: max over A of D(A)D(4A)... in units of area doubling: ratio D(A)D(16A)/D(4A)^2 (side doubling = area x4)");
    for (nm,z) in [("su2",&z_su2 as &dyn Fn(f64)->f64),("u1",&z_u1)] {
        let mut worst=(0.0,0.0); let mut a=1e-6; while a<8.0 { let (x,y,w)=(d2(z,a),d2(z,4.0*a),d2(z,16.0*a)); let r=x*w/(y*y); if r>worst.0 {worst=(r,a)} a*=1.02; }
        println!("  {nm}: worst ratio {:.9} at A={:.3e}",worst.0,worst.1); }
    println!("2D O(N=inf): xi, then L, D/N, ratio D(L)D(4L)/D(2L)^2");
    for &beta in &[0.5f64,0.8,1.0,1.2] {
        let xi=1.0/f_on(beta,4096,4096).1.sqrt(); println!(" beta {beta} xi {xi:.2}");
        let ds:Vec<f64>=(0..11).map(|k| d_on(beta,1<<k)).collect();
        for k in 0..9 { println!("   L {:5} L/xi {:.4} D {:.8} ratio {:.6}",1<<k,(1<<k) as f64/xi,ds[k],ds[k]*ds[k+2]/(ds[k+1]*ds[k+1])); } }
    println!("4D fixed box, beta->inf: sign of C(L)+C(4L)-2C(2L); positive means concavity fails there");
    for l in [1usize,2,3,4,6,8,12,16] { println!("   L {l:3} {:+.6}",c4(l)+c4(4*l)-2.0*c4(2*l)); }
}
