// Track GF: gradient flow identities for SU(2), optional unit adjoint scalar. Evidence only.
// gf <beta> <kappa> <N> <therm> <configs per chain> <skip> <seed>     Build: rustc -O -C target-cpu=native gf.rs
use std::f64::consts::PI;
struct R(u64);
impl R { fn u(&mut self)->f64 { self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; ((self.0>>11) as f64+0.5)/9007199254740992.0 } }
type Q=[f64;4]; type V=[f64;3];
#[inline] fn mul(a:&Q,b:&Q)->Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3], a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]] }
#[inline] fn dg(a:&Q)->Q { [a[0],-a[1],-a[2],-a[3]] }
#[inline] fn d3(a:&V,b:&V)->f64 { a[0]*b[0]+a[1]*b[1]+a[2]*b[2] }
#[inline] fn cr(a:&V,b:&V)->V { [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]] }
#[inline] fn ad(u:&Q,v:&V)->V { let r=mul(&mul(u,&[0.0,v[0],v[1],v[2]]),&dg(u)); [r[1],r[2],r[3]] }
fn unit(a:&Q)->Q { let q=1.0/(a.iter().map(|x|x*x).sum::<f64>()).sqrt(); [a[0]*q,a[1]*q,a[2]*q,a[3]*q] }
struct L { n:usize, v:usize, up:Vec<[usize;4]>, dn:Vec<[usize;4]>, u:Vec<[Q;4]>, f:Vec<V> }
impl L {
  fn new(n:usize)->L { let v=n.pow(4); let st=[1,n,n*n,n*n*n]; let nb=|s:usize,k:usize|{let mut a=[0;4]; for m in 0..4 {let c=(s/st[m])%n; a[m]=s-c*st[m]+((c+k)%n)*st[m];} a};
    L{n,v,up:(0..v).map(|s|nb(s,1)).collect(),dn:(0..v).map(|s|nb(s,n-1)).collect(),u:vec![[[1.0,0.0,0.0,0.0];4];v],f:vec![[0.0,0.0,1.0];v]} }
  // w with (sum of half traces of the 6 plaquettes at the link) = Re(U w^dagger)
  #[inline] fn w(&self,s:usize,m:usize)->Q { let u=&self.u; let mut w=[0.0;4]; for k in 0..4 { if k==m {continue;} let e=self.dn[s][k];
    let a=mul(&mul(&u[s][k],&u[self.up[s][k]][m]),&dg(&u[self.up[s][m]][k])); let b=mul(&dg(&u[e][k]),&mul(&u[e][m],&u[self.up[e][m]][k])); for i in 0..4 {w[i]+=a[i]+b[i];} } w }
  fn hop(&self,s:usize,m:usize,x:&Q)->f64 { d3(&self.f[s],&ad(x,&self.f[self.up[s][m]])) }
  fn sweep(&mut self,b:f64,k:f64,g:&mut R,or:usize) { for it in 0..=or { for s in 0..self.v { for m in 0..4 { let w=self.w(s,m); let r=w.iter().map(|x|x*x).sum::<f64>().sqrt(); let h=unit(&w); let x=self.u[s][m];
      let y=if it>0 { let z=2.0*(0..4).map(|i|x[i]*h[i]).sum::<f64>(); [z*h[0]-x[0],z*h[1]-x[1],z*h[2]-x[2],z*h[3]-x[3]] } else { let al=b*r; // Kennedy-Pendleton
        let c=loop { let q=-g.u().ln()/al; let p=-g.u().ln()/al; let cc=(2.0*PI*g.u()).cos().powi(2); let d=q*cc+p; let z=g.u(); if z*z<=1.0-0.5*d {break 1.0-d;} };
        let sn=(1.0-c*c).max(0.0).sqrt(); let z=2.0*g.u()-1.0; let p=2.0*PI*g.u(); let q=(1.0-z*z).sqrt(); mul(&[c,sn*q*p.cos(),sn*q*p.sin(),sn*z],&h) };
      if k==0.0 || g.u()<(k*(self.hop(s,m,&y)-self.hop(s,m,&x))).exp() {self.u[s][m]=unit(&y);} } }
    if k>0.0 { for s in 0..self.v { let mut h=[0.0;3]; for m in 0..4 {let a=ad(&self.u[s][m],&self.f[self.up[s][m]]); let e=self.dn[s][m]; let c=ad(&dg(&self.u[e][m]),&self.f[e]); for i in 0..3 {h[i]+=a[i]+c[i];}}
      let r=d3(&h,&h).sqrt(); let e=[h[0]/r,h[1]/r,h[2]/r]; let t=k*r; let z=(1.0+(g.u()+(1.0-g.u())*0.0*t).ln()/t).max(-1.0); let z=if t<20.0 {let q=g.u(); 1.0+(q+(1.0-q)*(-2.0*t).exp()).ln()/t} else {z};
      let a=if e[0].abs()<0.7 {[1.0,0.0,0.0]} else {[0.0,1.0,0.0]}; let p=cr(&e,&a); let q=d3(&p,&p).sqrt(); let p=[p[0]/q,p[1]/q,p[2]/q]; let o=cr(&e,&p); let y=2.0*PI*g.u(); let sn=(1.0-z*z).max(0.0).sqrt();
      for i in 0..3 {self.f[s][i]=z*e[i]+sn*(y.cos()*p[i]+y.sin()*o[i]);} } } } }
  fn e(&self)->f64 { let u=&self.u; let mut a=0.0; for s in 0..self.v {for m in 0..4 {for k in m+1..4 { let x=mul(&u[s][m],&u[self.up[s][m]][k]); let y=mul(&u[s][k],&u[self.up[s][k]][m]); a+=1.0-(0..4).map(|i|x[i]*y[i]).sum::<f64>(); }}} a/self.v as f64 }
  fn grad(&self,s:usize,m:usize)->V { let p=mul(&self.u[s][m],&dg(&self.w(s,m))); [p[1],p[2],p[3]] } // gradient of S, left trivialized
  fn g2(&self,k:f64)->(f64,f64) { let (mut a,mut c)=(0.0,0.0); for s in 0..self.v {for m in 0..4 {let g=self.grad(s,m); a+=d3(&g,&g);
    if k>0.0 { let y=ad(&self.u[s][m],&self.f[self.up[s][m]]); let q=cr(&y,&self.f[s]); c+= -2.0*d3(&g,&q); } }} (a/self.v as f64,c/self.v as f64) } // d(-phi.Ad(e^x U)phi') = -2 x.(y x phi)
  fn flow(&mut self,h:f64) { let mut z=vec![[[0.0f64;3];4];self.v]; for (a,b) in [(0.25,0.0),(8.0/9.0,-17.0/9.0),(0.75,-1.0)] {
    for s in 0..self.v {for m in 0..4 {let g=self.grad(s,m); for i in 0..3 {z[s][m][i]=-h*a*g[i]+b*z[s][m][i];}}}
    for s in 0..self.v {for m in 0..4 {let w=z[s][m]; let r=d3(&w,&w).sqrt(); let k=if r<1e-9 {1.0} else {r.sin()/r}; self.u[s][m]=unit(&mul(&[r.cos(),k*w[0],k*w[1],k*w[2]],&self.u[s][m]));}} } }
  // clover: energy, |DF|^2/2, K
  fn clov(&self)->(f64,f64,f64) { let u=&self.u; let mut f=vec![[[[0.0f64;3];4];4];self.v]; let mut e=0.0; for s in 0..self.v {for m in 0..4 {for k in m+1..4 { let (xm,xk)=(self.dn[s][m],self.dn[s][k]); let xmk=self.dn[xm][k];
      let p1=mul(&mul(&u[s][m],&u[self.up[s][m]][k]),&dg(&mul(&u[s][k],&u[self.up[s][k]][m]))); let p2=mul(&mul(&u[s][k],&dg(&u[self.up[xm][k]][m])),&mul(&dg(&u[xm][k]),&u[xm][m]));
      let p3=mul(&mul(&dg(&u[xm][m]),&dg(&u[xmk][k])),&mul(&u[xmk][m],&u[xk][k])); let p4=mul(&mul(&dg(&u[xk][k]),&u[xk][m]),&mul(&u[self.up[xk][m]][k],&dg(&u[s][m])));
      for i in 0..3 {let q=0.25*(p1[i+1]+p2[i+1]+p3[i+1]+p4[i+1]); f[s][m][k][i]=q; f[s][k][m][i]=-q; e+=0.5*q*q;} }}}
    let (mut d,mut kk)=(0.0,0.0); for s in 0..self.v {for m in 0..4 {for n in 0..4 { if m==n {continue;} for a in 0..4 { let y=ad(&u[s][a],&f[self.up[s][a]][m][n]); for i in 0..3 {d+=0.5*(y[i]-f[s][m][n][i]).powi(2);} kk+=2.0*d3(&f[s][m][n],&cr(&f[s][a][m],&f[s][a][n])); } }}}
    let v=self.v as f64; (e/v,d/v,kk/v) }
}
fn tree(n:usize,t:f64)->(f64,f64) { let (mut a,mut b)=(0.0,0.0); let v=n.pow(4); for i in 1..v {let mut j=i; let mut q=0.0; for _ in 0..4 {q+=4.0*(PI*(j%n) as f64/n as f64).sin().powi(2); j/=n;} let w=(-2.0*t*q).exp(); a+=w; b+=2.0*t*q*w;} (4.5*a/v as f64,b/a) }
fn main() { let a:Vec<String>=std::env::args().collect(); let p=|i:usize|->f64{a[i].parse().unwrap()}; let (b,k,n,th,cf,sk,seed)=(p(1),p(2),p(3) as usize,p(4) as usize,p(5) as usize,p(6) as usize,p(7) as u64);
  let ts=[0.5,1.0,2.0,3.0,4.0]; let rows:Vec<Vec<f64>>=std::thread::scope(|sc|{let h:Vec<_>=(0..4u64).map(|c|sc.spawn(move||{let mut r=R(0x9E3779B97F4A7C15u64.wrapping_mul(seed*4+c+1)|1); let mut l=L::new(n); for _ in 0..th {l.sweep(b,k,&mut r,2);} let mut o=vec![];
    for _ in 0..cf { for _ in 0..sk {l.sweep(b,k,&mut r,2);} let keep=l.u.clone(); let (g,c)=l.g2(k); let mut row=vec![l.e(),g,c]; let mut t=0.0; for &x in &ts { while t<x-1e-9 {let h=(if t<0.5 {0.05f64} else {0.1}).min(x-t); l.flow(h); t+=h;} let c=l.clov(); row.extend([l.e(),l.g2(0.0).0,c.0,c.1,c.2]);} l.u=keep; o.push(row);} o})).collect(); h.into_iter().flat_map(|x|x.join().unwrap()).collect()});
  let nb=20; let m=rows.len(); let jk=|f:&dyn Fn(&[f64])->f64|->(f64,f64) { let mean=|sk:usize|{let mut s=vec![0.0;rows[0].len()]; let mut c=0.0; for (i,r) in rows.iter().enumerate() {if i*nb/m==sk {continue;} c+=1.0; for j in 0..s.len() {s[j]+=r[j];}} s.iter().map(|x|x/c).collect::<Vec<_>>()};
    let x=f(&mean(nb)); let e=(0..nb).map(|q|(f(&mean(q))-x).powi(2)).sum::<f64>()*(nb-1) as f64/nb as f64; (x,e.sqrt()) };
  let z=jk(&|s|b*s[1]+k*s[2]-12.0*(6.0-s[0])); let e0=jk(&|s|s[0]); let x=jk(&|s|k*s[2]); println!("beta {b} kappa {k} N {} configs {m}: E(0) {:.5}({:.5}); identity residual {:.4}({:.4}) of {:.3}; hopping part {:.3}({:.3})",n,e0.0,e0.1,z.0,z.1,12.0*(6.0-e0.0),x.0,x.1);
  for (i,&t) in ts.iter().enumerate() { let q=3+5*i; let (te,tr)=tree(n,t); let g2=jk(&|s|4.0*s[q]/te); let r=jk(&|s|tr-t*s[q+1]/s[q]); let kk=jk(&|s|t*s[q+4]/s[q+2]); let id=jk(&|s|(s[q+3]+s[q+4]-s[q+1])/s[q+1]);
    println!("  t {t:.2}: 128pi^2t^2E/9*4 {:.4}  g2 {:.4}({:.4})  R_tree {tr:.4}  del {:+.4}({:.4})  del/g2 {:+.4}  tK/E {:+.5}({:.5})  -tK/(E g2) {:+.4}  identity off by {:+.3}",128.0*PI*PI/9.0*t*t*(g2.0*te/4.0)*4.0,g2.0,g2.1,r.0,r.1,r.0/g2.0,kk.0,kk.1,-kk.0/g2.0,id.0); } }
