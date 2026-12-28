// Track T3D. Cost of a centre twist, F = -log(Z_twist/Z), for SU(2) and for its diagonal U(1),
// same weight exp(beta * half trace), any periodic box, sides >= 2.
// Twist: the plaquettes (0,1) at x0 = x1 = 0 (all other coordinates) get coupling s*beta, s from 1 to -1.
// F = int_{-1}^{1} beta <sum over the stack of half traces>_s ds, Gauss-Legendre, one run per node.
//
// CRITERIA, FIXED BEFORE THE FIRST RUN (2026-12-28)
//  Lemma AD ("abelian domination of the twist"): F_SU2 <= F_U1 on the same box at the same beta.
//   FAIL: at some point F_SU2 - F_U1 > 4 sigma, confirmed with a new seed and 4 times the sweeps.
//   PASS: no such point. Points within 4 sigma are reported as undecided.
//  Weak form: F_SU2 <= B = beta * V * (1 - cos(pi/(L0 L1))), V = number of (0,1) plaquettes.
//   Same rule. F_U1 <= B is a theorem, so it is a check of the code. In 2D the exact sums are another check.
//  Extended form, "for every number n of unit adjoint scalars and every hopping k >= 0": F <= B.
//   FAIL rule the same. A failure here kills proofs by inequalities valid for all positive loop couplings.
//
//  Candidate (a), mode "cond" (added after the pure runs, before its own first run): U_l = exp(i t_l n_x.sigma), x the
//   start of l, n_x independent uniform axes. This is the U(1) theory left when the coset U(1)\\SU(2) background is a pure gauge.
//   The comparison "a background only lowers the U(1) cost" FAILS if F_cond > B by 4 sigma.
// usage: twist MODE sweeps seed threads beta kappa nscalar L0 L1 [L2 [L3]]   MODE = su2 | u1 | cond
use std::env; use std::f64::consts::PI; use std::thread;
type Q=[f64;4];
fn mul(a:Q,b:Q)->Q{[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]]}
fn dag(a:Q)->Q{[a[0],-a[1],-a[2],-a[3]]}
fn dot(a:Q,b:Q)->f64{a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]}
struct R(u64,u64);
impl R{fn new(s:u64)->R{let mut z=s.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(0x1234567);let mut n=||{z=z.wrapping_add(0x9E3779B97F4A7C15);
  let mut x=z;x=(x^(x>>30)).wrapping_mul(0xBF58476D1CE4E5B9);x=(x^(x>>27)).wrapping_mul(0x94D049BB133111EB);x^(x>>31)};R(n(),n())}
 fn u(&mut self)->f64{let s0=self.0;let mut s1=self.1;let r=s0.wrapping_add(s1);s1^=s0;self.0=s0.rotate_left(24)^s1^(s1<<16);self.1=s1.rotate_left(37);
  ((r>>11) as f64+0.5)/9007199254740992.0}}
fn unit3(r:&mut R)->[f64;3]{let z=2.0*r.u()-1.0;let p=2.0*PI*r.u();let s=(1.0-z*z).sqrt();[s*p.cos(),s*p.sin(),z]}
// x in [-1,1] with density sqrt(1-x^2) exp(a x)
fn hb(a:f64,r:&mut R)->f64{ if a<1.5{loop{let x=2.0*r.u()-1.0;if r.u()<(1.0-x*x).sqrt()*(a*(x-1.0)).exp(){return x}}}
 else{loop{let c=(2.0*PI*r.u()).cos();let d=-(r.u().ln()+c*c*r.u().ln())/a; if d<=2.0{let v=r.u(); if v*v<=1.0-d/2.0{return 1.0-d}}}}}
fn vonmises(k:f64,r:&mut R)->f64{ if k<1e-9{return 2.0*PI*r.u()} let t=1.0+(1.0+4.0*k*k).sqrt();let p=(t-(2.0*t).sqrt())/(2.0*k);let q=(1.0+p*p)/(2.0*p);
 loop{let z=(PI*r.u()).cos();let f=(1.0+q*z)/(q+z);let c=k*(q-f);let v=r.u(); if c*(2.0-c)-v>0.0||(c/v).ln()+1.0-c>=0.0{let a=f.clamp(-1.0,1.0).acos();return if r.u()<0.5{a}else{-a}}}}
fn rot(u:Q,v:[f64;3])->[f64;3]{let w=mul(mul(u,[0.0,v[0],v[1],v[2]]),dag(u));[w[1],w[2],w[3]]}
struct L{d:usize,n:usize,up:Vec<usize>,dn:Vec<usize>,st:Vec<bool>}
fn lat(l:&[usize])->L{let d=l.len();let n:usize=l.iter().product();let mut up=vec![0;n*d];let mut dn=vec![0;n*d];let mut st=vec![false;n];
 for x in 0..n{let mut c=vec![0;d];let mut y=x;for i in 0..d{c[i]=y%l[i];y/=l[i];} st[x]=c[0]==0&&c[1]==0; let mut s=1;
  for i in 0..d{up[x*d+i]=if c[i]+1==l[i]{x-s*(l[i]-1)}else{x+s};dn[x*d+i]=if c[i]==0{x+s*(l[i]-1)}else{x-s};s*=l[i];}} L{d,n,up,dn,st}}
fn run(cd:bool,u1:bool,g:&L,b:f64,k:f64,ns:usize,s:f64,sw:usize,seed:u64)->(f64,f64){
 let d=g.d;let mut r=R::new(seed);let mut u=vec![[1.0,0.0,0.0,0.0];g.n*d];let mut ra=R::new(77);let ax:Vec<[f64;3]>=(0..g.n).map(|_|unit3(&mut ra)).collect();let mut ph=vec![[0.0,0.0,1.0];g.n*ns];
 let w=|x:usize,m:usize,n:usize|if g.st[x]&&m.min(n)==0&&m.max(n)==1{s*b}else{b};
 let nb=40;let th=sw/5;let mut bins=vec![0.0;nb];let per=sw/nb;
 for t in 0..th+per*nb{
  for x in 0..g.n{for m in 0..d{ let mut a=[0.0;4]; let xm=g.up[x*d+m];
    for n in 0..d{if n==m{continue}
     let xn=g.up[x*d+n];let p=mul(mul(u[xm*d+n],dag(u[xn*d+m])),dag(u[x*d+n]));let c=w(x,m,n);
     let y=g.dn[x*d+n];let ym=g.up[y*d+m];let q=mul(mul(dag(u[ym*d+n]),dag(u[y*d+m])),u[y*d+n]);let e=w(y,m,n);
     for i in 0..4{a[i]+=c*p[i]+e*q[i]}}
    // weight exp( half trace (U * a) ) = exp( dot(U, dag a) )
    let v=dag(a);let i=x*d+m;
    if cd{let n=ax[x];let c=n[0]*v[1]+n[1]*v[2]+n[2]*v[3];let t=c.atan2(v[0])+vonmises((v[0]*v[0]+c*c).sqrt(),&mut r);let z=t.sin();u[i]=[t.cos(),z*n[0],z*n[1],z*n[2]];}
    else if u1{let kk=(v[0]*v[0]+v[3]*v[3]).sqrt();let th0=v[3].atan2(v[0]);let t=th0+vonmises(kk,&mut r);u[i]=[t.cos(),0.0,0.0,t.sin()];}
    else if ns==0||k==0.0{let kk=dot(v,v).sqrt();if kk<1e-12{let q=[hb(0.0,&mut r)];let e=unit3(&mut r);let z=(1.0-q[0]*q[0]).sqrt();u[i]=[q[0],z*e[0],z*e[1],z*e[2]];}
      else{let e0=[v[0]/kk,v[1]/kk,v[2]/kk,v[3]/kk];let x0=hb(kk,&mut r);let z=(1.0-x0*x0).max(0.0).sqrt();let e=unit3(&mut r);u[i]=mul([x0,z*e[0],z*e[1],z*e[2]],e0);}}
    else{for _ in 0..4{let h=|q:Q|{let mut z=dot(q,v);for f in 0..ns{let y=rot(q,ph[xm*ns+f]);let p=ph[x*ns+f];z+=k*(p[0]*y[0]+p[1]*y[1]+p[2]*y[2])}z};
      let e=unit3(&mut r);let mut al=1.6/(b+k*ns as f64).max(1.0).sqrt()*r.u();if r.u()<0.1{al=PI*r.u()} let q=mul([al.cos(),al.sin()*e[0],al.sin()*e[1],al.sin()*e[2]],u[i]);
      // proposal density depends on |al| only, symmetric under q -> q^-1
      if r.u().ln()<h(q)-h(u[i]){u[i]=q}}}
  }}
  for x in 0..g.n{for f in 0..ns{let mut h=[0.0;3];for m in 0..d{let y=g.up[x*d+m];let a=rot(u[x*d+m],ph[y*ns+f]);let z=g.dn[x*d+m];let c=rot(dag(u[z*d+m]),ph[z*ns+f]);for i in 0..3{h[i]+=k*(a[i]+c[i])}}
    let hh=(h[0]*h[0]+h[1]*h[1]+h[2]*h[2]).sqrt(); if hh<1e-9{ph[x*ns+f]=unit3(&mut r);continue}
    let c=(1.0+((r.u()*(1.0-(-2.0*hh).exp())+(-2.0*hh).exp()).ln())/hh).clamp(-1.0,1.0);let e=[h[0]/hh,h[1]/hh,h[2]/hh];
    let mut p=unit3(&mut r);let q=p[0]*e[0]+p[1]*e[1]+p[2]*e[2];for i in 0..3{p[i]-=q*e[i]}let l=(p[0]*p[0]+p[1]*p[1]+p[2]*p[2]).sqrt();let z=(1.0-c*c).sqrt()/l;
    ph[x*ns+f]=[c*e[0]+z*p[0],c*e[1]+z*p[1],c*e[2]+z*p[2]];}}
  if t>=th{let mut q=0.0;for x in 0..g.n{if g.st[x]{let a=g.up[x*d];let c=g.up[x*d+1];q+=dot(mul(u[x*d],u[a*d+1]),mul(u[x*d+1],u[c*d]))}}bins[(t-th)/per]+=b*q/per as f64;}
 }
 let m=bins.iter().sum::<f64>()/nb as f64;let v=bins.iter().map(|z|(z-m)*(z-m)).sum::<f64>()/(nb*(nb-1)) as f64;(m,v.sqrt())}
fn gl(n:usize)->Vec<(f64,f64)>{(0..n).map(|i|{let mut x=(PI*(i as f64+0.75)/(n as f64+0.5)).cos();let mut dp=0.0;for _ in 0..60{let(mut p0,mut p1)=(1.0,x);for j in 2..=n{let p=((2*j-1) as f64*x*p1-(j-1) as f64*p0)/j as f64;p0=p1;p1=p;}dp=n as f64*(x*p1-p0)/(x*x-1.0);x-=p1/dp;}(x,2.0/((1.0-x*x)*dp*dp))}).collect()}
fn bessel(n:i32,x:f64)->f64{let m=4000;(0..m).map(|i|{let t=PI*(i as f64+0.5)/m as f64;(x*t.cos()-x).exp()*(n as f64*t).cos()}).sum::<f64>()/m as f64}
fn main(){let a:Vec<String>=env::args().collect();let u1=a[1]=="u1";let cd=a[1]=="cond";let sw:usize=a[2].parse().unwrap();let seed:u64=a[3].parse().unwrap();let nt:usize=a[4].parse().unwrap();
 let b:f64=a[5].parse().unwrap();let k:f64=a[6].parse().unwrap();let ns:usize=a[7].parse().unwrap();let l:Vec<usize>=a[8..].iter().map(|z|z.parse().unwrap()).collect();
 let nodes=gl(16);let g=lat(&l);let mut res=vec![(0.0,0.0);nodes.len()];
 thread::scope(|sc|{let mut hs=vec![];for t in 0..nt{let(nodes,g)=(&nodes,&g);hs.push(sc.spawn(move||{let mut o=vec![];let mut i=t;while i<nodes.len(){o.push((i,run(cd,u1,g,b,k,ns,nodes[i].0,sw,seed*1000+i as u64)));i+=nt}o}))}
  for h in hs{for(i,x)in h.join().unwrap(){res[i]=x}}});
 let f:f64=(0..16).map(|i|nodes[i].1*res[i].0).sum();let e:f64=(0..16).map(|i|(nodes[i].1*res[i].1).powi(2)).sum::<f64>().sqrt();
 let bd=b*g.n as f64*(1.0-(PI/(l[0]*l[1]) as f64).cos());
 print!("{} {:?} beta {} k {} n {}  F {:.4} +- {:.4}  B {:.4}",a[1],l,b,k,ns,f,e,bd);
 if l.len()==2&&ns==0{let ar=(l[0]*l[1]) as i32;let q=|n:i32|(bessel(n,b)/bessel(0,b)).powi(ar);
  let(mut p,mut m)=(0.0,0.0);if u1{for n in -60i32..=60{let z=q(n.abs());p+=z;m+=if n%2==0{z}else{-z}}}else{for n in 1..=60{let z=q(n);p+=z;m+=if n%2==1{z}else{-z}}} print!("  exact {:.4}",(p/m).ln())}
 println!();}
