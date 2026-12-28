// Track TD numerics (evidence only). Tuned step f -> (f^z)^{*4}: z = largest power whose output has curvature <= target,
// target from Pot(k') = Pot(k) - log 2 (Budget.lean). Curvature at theta = 0 from the characters (exact), then compared with the
// sup over the group of the second derivatives of -log f. Build: rustc -O flow.rs ; run: flow <M>
// flow z <n> <M>: the tuned power after n plain steps from beta = 8, with the two slack terms that depend on beta left out.
use std::f64::consts::PI;
const N: usize = 4000; const P: f64 = 51.0/121.0;
fn coefs(lf:&[f64], z:f64, th:&[f64]) -> Vec<f64> { // r_j = (c_j/c_1)^4, j = 1..
    let m=lf.iter().cloned().fold(f64::MIN,f64::max); let w:Vec<f64>=lf.iter().map(|x|(z*(x-m)).exp()).collect(); let mut r=vec![]; let mut c0=1.0;
    for n in 1..=600 { let q=n as f64; let c:f64=(0..N).map(|i|w[i]*(q*th[i]).sin()*th[i].sin()).sum::<f64>()/q; if n==1 {c0=c;} let y=(c/c0).powi(4); r.push(y); if n>3&&y*q*q*q*q<1e-17 {break;} } r }
fn k0(r:&[f64])->f64 { let (mut a,mut b)=(0.0,0.0); for (i,y) in r.iter().enumerate() {let j2=((i+1)*(i+1)) as f64; a+=y*j2*(j2-1.0)/3.0; b+=y*j2;} a/b }
fn logf(r:&[f64],th:&[f64])->Vec<f64> { let mut v:Vec<f64>=th.iter().map(|t| r.iter().enumerate().map(|(i,y)|{let j=(i+1) as f64; y*j*(j*t).sin()/t.sin()}).sum::<f64>()).collect(); let m=v[0]; for x in &mut v {*x=(*x/m).max(1e-15).ln();} v }
fn supk(r:&[f64])->f64 { // sup of -F'' and -F' cot over the group where f > 1e-8 f(1)
    let f=|t:f64| r.iter().enumerate().map(|(i,y)|{let j=(i+1) as f64; y*j*(j*t).sin()/t.sin()}).sum::<f64>(); let f0=f(1e-3); let h=2e-3; let mut s=0.0f64;
    for i in 3..300 { let t=i as f64*0.01; if f(t+h)<1e-8*f0 {break;} let (a,b,c)=(f(t-h).ln(),f(t).ln(),f(t+h).ln()); s=s.max(-(a+c-2.0*b)/h/h).max(-(c-a)/2.0/h*t.cos()/t.sin()); } s }
fn zmode(n:usize,ms:f64) { let th:Vec<f64>=(0..N).map(|i|(i as f64+0.5)*PI/N as f64).collect(); let c0=3.0*PI*PI/11.0;
    let pot=|k:f64| c0*k-P*(1.0+k).ln()+ms*((k/(1.0+k)).ln()-1.0/(3.0+k).ln()); let mut lf:Vec<f64>=th.iter().map(|t|8.0*(t.cos()-1.0)).collect(); let mut k=8.0;
    for _ in 0..n {let r=coefs(&lf,4.0,&th); k=k0(&r); lf=logf(&r,&th);} let y=pot(k)-2f64.ln(); let (mut a,mut c)=(1e-9,k); for _ in 0..100 {let m=0.5*(a+c); if pot(m)>y {c=m} else {a=m}}
    let (mut z0,mut z1)=(0.0,8.0); for _ in 0..45 {let z=0.5*(z0+z1); if k0(&coefs(&lf,z,&th))>a {z1=z} else {z0=z}} let psi=|k:f64| c0*k-P*(1.0+k).ln(); println!("{z0:.6} {k:.4} {:.4} {:.4}",k-a,2f64.ln()-psi(k)+psi(a)); }
fn main() { if std::env::args().nth(1).unwrap()=="z" { zmode(std::env::args().nth(2).unwrap().parse().unwrap(),std::env::args().nth(3).unwrap().parse().unwrap()); return; }
    let ms:f64=std::env::args().nth(1).unwrap().parse().unwrap(); let th:Vec<f64>=(0..N).map(|i|(i as f64+0.5)*PI/N as f64).collect(); let c0=3.0*PI*PI/11.0; let l2=2f64.ln();
    let psi=|k:f64| c0*k-P*(1.0+k).ln();
    for b in [8.0f64,16.0,32.0,64.0,96.0] {
        let pot=|k:f64| psi(k)+ms*((k/(1.0+k)).ln()-1.0/(3.0+k).ln()+(1.0+k).ln()/(3.0+b).ln()+k/(1.0+b));
        let mut lf:Vec<f64>=th.iter().map(|t|b*(t.cos()-1.0)).collect(); let mut k=b; let mut sum=0.0; let (mut lo,mut hi)=(1e9f64,-1e9f64); let mut dmax=0.0f64;
        println!("beta {b} M {ms}"); let xi=-P*(2.0*c0*b).ln()+c0*b;
        for n in 1..20000 { let y=pot(k)-l2; let (mut a,mut c)=(1e-9,k); for _ in 0..100 {let m=0.5*(a+c); if pot(m)>y {c=m} else {a=m}} let kt=a;
            let (mut z0,mut z1)=(0.0,8.0); for _ in 0..45 {let z=0.5*(z0+z1); if k0(&coefs(&lf,z,&th))>kt {z1=z} else {z0=z}} let r=coefs(&lf,z0,&th); let kk=k0(&r);
            let mk=k0(&coefs(&lf,4.0,&th)); let mg=l2-(psi(k)-psi(kk)); sum+=mg;
            if n>5 {lo=lo.min((z0-4.0)*k); hi=hi.max((z0-4.0)*k);}
            let show=n<4||(b==32.0&&n%12==0)||(b==8.0&&n%4==0); if show { let s=supk(&r); dmax=dmax.max(s/kk-1.0); println!("  n {n:3} k {k:8.4} target {kt:8.4} k(0) {kk:8.4} sup/k(0)-1 {:+.1e} (z-4)k {:+.4} margin {mg:.4} MK step: drop {:.4} margin {:+.4}",s/kk-1.0,(z0-4.0)*k,k-mk,l2-(psi(k)-psi(mk))); }
            lf=logf(&r,&th); k=kk; if k<1.0 { println!("  k<1 at n {n}: log(2^n/xi) {:.3}  sum of margins {:.3}  (z-4)k in [{lo:.3},{hi:.3}] for n > 5",n as f64*l2-xi,sum); break; } } } }
