// Track NW. Fixed-point control: 3D O(N), N = infinity, boxes L x (2L)^2, at the critical coupling and around it. Build: rustc -O fixedpt.rs
use std::f64::consts::PI;
fn ld(t:usize,s:usize,m:f64)->(f64,f64){ let tf=t as f64; let q:Vec<f64>=(0..s).map(|j|4.0*(PI*j as f64/s as f64).sin().powi(2)).collect(); let (mut a,mut b)=(0.0,0.0);
    for x1 in &q { for x2 in &q { let x=m+x1+x2; let w=2.0*(x.sqrt()/2.0).asinh(); let e=(-w*tf).exp(); a+=w*tf+2.0*(-e).ln_1p(); b+=tf*(1.0+e)/(1.0-e)/(x*(x+4.0)).sqrt(); } } (a,b) }
fn f(beta:f64,t:usize,s:usize)->f64{ let v=(t*s*s) as f64; let (mut lo,mut hi)=(-60.0f64,6.0f64); for _ in 0..90 { let u=0.5*(lo+hi); if ld(t,s,u.exp()).1/v>beta {lo=u} else {hi=u} } let m=(0.5*(lo+hi)).exp(); 0.5*beta*v*m-0.5*ld(t,s,m).0 }
fn main(){ let bc=0.252731009858663; // Watson's integral for the simple cubic lattice, sum 1/khat^2
    for db in [0.0,-0.002,0.01] { let b=bc+db; let d:Vec<f64>=(0..7).map(|k|{let l=1usize<<k; 2.0*f(b,l,2*l)-f(b,2*l,2*l)}).collect();
        println!("beta - beta_c = {db:+}: D = {}",d.iter().map(|x|format!("{x:.5}")).collect::<Vec<_>>().join(" "));
        println!("   ratio D(L)D(4L)/D(2L)^2 from L=1: {}",(0..5).map(|k|format!("{:.4}",d[k]*d[k+2]/d[k+1].powi(2))).collect::<Vec<_>>().join(" ")); } }
