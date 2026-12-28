// Track TS numerics (evidence only). Migdal-Kadanoff step f -> (f^z)^{*4}, z = 4 - x/kappa, kappa = curvature of -log f at 0.
// Prints log(2^steps / xi(beta)) at the first step with sup|f-1| < 1/20, for x = 0 and x = 4 log 2 / c0 - 1 (one-loop match).
// Build: rustc -O tune.rs
use std::f64::consts::PI;
const N: usize = 6000;
fn step(lf:&[f64], z:f64, th:&[f64])->(Vec<f64>,f64){
 let m=lf.iter().cloned().fold(f64::MIN,f64::max); let w:Vec<f64>=lf.iter().map(|x|(z*(x-m)).exp()).collect();
 let mut h=vec![0.0;N]; let mut c0=1.0;
 for n in 1..=500{ let nn=n as f64; let c:f64=(0..N).map(|i|w[i]*(nn*th[i]).sin()*th[i].sin()).sum::<f64>()/nn; if n==1{c0=c;}
  let q=(c/c0).powi(4)*nn; for i in 0..N{h[i]+=q*(nn*th[i]).sin()/th[i].sin();} if n>3&&q.abs()*nn<1e-15{break;} }
 let s=h.iter().map(|x|(x-1.0).abs()).fold(0.0,f64::max); (h.iter().map(|x|x.max(1e-13).ln()).collect(),s)}
fn kappa(lf:&[f64],th:&[f64])->f64{ // fit log f = a - k t^2/2 + q t^4 on small window
 let i=((0.25/(1.0f64)).min(0.25)*N as f64/PI) as usize; let j=i/2; let k=1usize;
 let g=|a:usize|(lf[k]-lf[a])/(th[a]*th[a]-th[k]*th[k]); let (a,b)=(g(j),g(i)); let (x,y)=(th[j]*th[j],th[i]*th[i]); 2.0*(a-(b-a)/(y-x)*x)}
fn main(){ let th:Vec<f64>=(0..N).map(|i|(i as f64+0.5)*PI/N as f64).collect(); let c0=3.0*PI*PI/11.0; let tw=2f64.ln()/c0;
 let xi=|b:f64|(-(51.0/121.0)*(2.0*c0*b).ln())+c0*b;
 for x in [0.0,4.0*tw-1.0]{ println!("x = {x:.4}"); let mut p:Option<(f64,f64)>=None;
  for b in [8.0,16.0,32.0,64.0,96.0,128.0]{ let mut f:Vec<f64>=th.iter().map(|t|b*(t.cos()-1.0)).collect(); let mut so=9.0f64;
   for n in 1..3000{ let k=kappa(&f,&th).max(0.05); let z=4.0-(x/k).min(1.0); let (h,s)=step(&f,z,&th); f=h;
    if s<0.05{ let v=n as f64-1.0+(so/0.05f64).ln()/(so/s).ln(); let e=v*2f64.ln()-xi(b); print!("beta {b:5} steps {v:8.2}  log(2^n/xi) {e:7.3}"); if let Some((q,y))=p{print!("  d/dlog beta {:.3}",(e-y)/(b/q).ln());} println!(); p=Some((b,e)); break;} so=s; } } } }
