// Track NW. Can scale concavity come from a structural (tensor stable) argument, and is it equivalent to the gap?
// 2D O(N), N = infinity: (a) two decoupled copies at couplings b1 < b2 (reflection positive, asymptotically free, gapped);
// (b) finer scan of single theories, factor r between boxes, within the scaling window. Build: rustc -O stack.rs
use std::f64::consts::PI;
fn logdet(t:usize,s:usize,m:f64)->(f64,f64){ let tf=t as f64; let (mut a,mut b)=(0.0,0.0);
    for j in 0..s { let x=m+4.0*(PI*j as f64/s as f64).sin().powi(2); let w=2.0*(x.sqrt()/2.0).asinh(); let e=(-w*tf).exp();
        a+=w*tf+2.0*(-e).ln_1p(); b+=tf*(1.0+e)/(1.0-e)/(x*(x+4.0)).sqrt(); } (a,b) }
fn f_on(beta:f64,t:usize,s:usize)->(f64,f64){ let v=(t*s) as f64; let (mut lo,mut hi)=(-60.0f64,6.0f64);
    for _ in 0..100 { let u=0.5*(lo+hi); if logdet(t,s,u.exp()).1/v>beta {lo=u} else {hi=u} }
    let m=(0.5*(lo+hi)).exp(); (0.5*beta*v*m-0.5*logdet(t,s,m).0, m) }
fn d_on(beta:f64,l:usize)->f64{ 2.0*f_on(beta,l,2*l).0-f_on(beta,2*l,2*l).0 }
fn main(){
    println!("(a) stacked copies: ratio D(L)D(4L)/D(2L)^2 of D = D_b1 + D_b2");
    for (b1,b2) in [(0.5f64,1.2f64),(0.8,1.2),(0.8,1.4)] { println!(" b1 {b1} b2 {b2}");
        let d:Vec<(f64,f64)>=(0..11).map(|k| (d_on(b1,1<<k),d_on(b2,1<<k))).collect();
        for k in 2..9 { let r=|i:usize,w:usize| match w {0=>d[i].0,1=>d[i].1,_=>d[i].0+d[i].1}; let q=|w| r(k,w)*r(k+2,w)/r(k+1,w).powi(2);
            println!("   L {:4}  copy1 {:.4}  copy2 {:.4}  stack {:.4}{}",1<<k,q(0),q(1),q(2),if q(2)>1.0{"  FAILS"}else{""}); } }
    println!("(b) smallest L from which the ratio stays <= 1, and L^2 * second difference before that");
    for i in 0..9 { let b=0.6+0.1*i as f64; let mut last=0; for l in 1..60usize { let (x,y,z)=(d_on(b,l),d_on(b,2*l),d_on(b,4*l)); if x*z>y*y {last=l} }
        println!("   beta {b:.1}: fails last at L = {last}"); }
    println!("(c) step function: D(2L) against D(L) at fixed u, is u -> D(2L)/D(L) increasing in u (N = inf, beta 1.2, L 64..)");
    for l in [64usize,96,128,192,256,384,512,768] { let (x,y)=(d_on(1.2,l),d_on(1.2,2*l)); println!("   u {:.5} ratio {:.5}",x,y/x); }
}
