// Twisted determinants on T x M^3, normalised: rho(phi) = det(phi)/prod'_k P_T(mu_k) ~ phi0^2 + (T/M)^2 |phi|^2 at 0.
// g = log rho_{bL} - log rho_L.  Criteria fixed before running:
//  pass 1: sup over the grid of L^2 |g|/|phi|^2 changes by < 25% from L=8 to L=16;
//  pass 2: L^2 * dB (dB = int (rho_{bL}^-2 - rho_L^-2) over [-pi,pi]^4) changes by < 25% likewise.
use std::f64::consts::PI;
fn lp(t:f64,x:f64,c:f64)->f64{ // log(P_T(x)+c)
  let w=2.0*(0.5*x.sqrt()).asinh(); let y=t*w;
  if y>1.0 { y + (1.0-2.0*(1.0-0.5*c)*(-y).exp()+(-2.0*y).exp()).ln() } else { let s=(0.5*y).sinh(); (4.0*s*s+c).ln() } }
struct B{t:usize,m:usize,z:f64}
fn sum(t:usize,m:usize,p:[f64;4],skip:bool)->f64{
  let e:Vec<Vec<f64>>=(0..3).map(|i|(0..m).map(|k|{let s=((2.0*PI*k as f64+p[i+1])/(2.0*m as f64)).sin();4.0*s*s}).collect()).collect();
  let s0=(0.5*p[0]).sin(); let c=4.0*s0*s0; let mut r=0.0;
  for a in 0..m{for b in 0..m{let mut q=0.0;for d in 0..m{ if skip&&a+b+d==0{continue}
    q+=lp(t as f64,e[0][a]+e[1][b]+e[2][d],c);} r+=q;}} r }
impl B{fn new(t:usize,m:usize)->B{B{t,m,z:sum(t,m,[0.0;4],true)}}
  fn lr(&self,p:[f64;4])->f64{sum(self.t,self.m,p,false)-self.z}}
fn gl(n:usize)->Vec<(f64,f64)>{(0..n).map(|i|{let mut x=(PI*(i as f64+0.75)/(n as f64+0.5)).cos();let mut d=0.0;
  for _ in 0..50{let(mut a,mut b)=(1.0,x);for k in 2..=n{let c=((2*k-1) as f64*x*b-(k-1) as f64*a)/k as f64;a=b;b=c;}
    d=n as f64*(x*b-a)/(x*x-1.0);x-=b/d;} (0.5*PI*(1.0+x),PI/((1.0-x*x)*d*d))}).collect()}
fn main(){
  for &b in &[2usize,3]{ for &l in &[4usize,8,16]{ if b==3&&l==16{continue}
    let mut db=[0.0;2]; let mut b0=[0.0;2];
    for (j,&t) in [l,2*l].iter().enumerate(){ let m=2*l;
      let x=B::new(t,m); let y=B::new(b*t,b*m);
      let g=|p:[f64;4]|y.lr(p)-x.lr(p);
      let v=[0.0,0.25*PI,0.5*PI,0.75*PI,PI]; let mut w=(0.0f64,[0.0;4]); let mut lo=(1e9f64,-1e9f64);
      for a in 0..5{for i in 0..5{for k in i..5{for n in k..5{ if a+n==0{continue}
        let p=[v[a],v[i],v[k],v[n]]; let q=(l*l) as f64*g(p)/p.iter().map(|u|u*u).sum::<f64>();
        lo.0=lo.0.min(q);lo.1=lo.1.max(q); if q.abs()>w.0.abs(){w=(q,p)}}}}}
      let p=[0.1,0.05,0.0,0.0]; let sm=(l*l) as f64*g(p)/0.0125;
      let q=gl(if l==16{6}else{8}); let n=q.len(); let mut s=0.0; let mut s1=0.0;
      for a in 0..n{for i in 0..n{for k in i..n{for r in k..n{
        let mult=if i==k&&k==r{1.0}else if i==k||k==r{3.0}else{6.0};
        let p=[q[a].0,q[i].0,q[k].0,q[r].0]; let wt=16.0*mult*q[a].1*q[i].1*q[k].1*q[r].1;
        let (lx,ly)=(x.lr(p),y.lr(p)); s+=wt*((-2.0*ly).exp()-(-2.0*lx).exp()); s1+=wt*(-2.0*lx).exp();}}}}
      db[j]=s; b0[j]=s1;
      println!("b={} L={} box {}x{}^3: L^2 g/|phi|^2 in [{:.4},{:.4}] worst {:.4} at phi/pi={:?} small-phi {:.4}  L^2 dB={:.4}",b,l,t,m,lo.0,lo.1,w.0,w.1.map(|u|u/PI),sm,(l*l) as f64*s);
    }
    println!("   correction to D(bL)-D(L): L^2*log(beta)*x = {:.4}   (main term at L: about {:.3}/L^2)",(l*l) as f64*(2.0*db[0]/8.0-db[1])/(PI*PI/2.0),-29.6*(1.0-1.0/(b*b) as f64)/0.75);
  }}}
