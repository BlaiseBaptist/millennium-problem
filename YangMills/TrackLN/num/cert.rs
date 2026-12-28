// Track LN. Interval check of the infinite-volume step on 1e-16 <= mu <= 5 (the two ends are Lean: extreme_strong, extreme_weak in Cone.lean).
// Claim: with I(mu) the 2D lattice Green function at mass^2 mu, q=1/I(mu), t=1+mu/4-q/4, mu'=mu(4+mu), Q=1/I(mu'), t'=1+mu'/4-Q/4:
// the point (x,y) of the extreme curve y=q(x/t)^(1/3), x>=t, with 2x^2+xy/2=1+t' has xy+y^2/4 < Q. If x<t the same with y=q.
// Every operation is widened by 2 ulp. I is decreasing in mu. Build: rustc -O cert.rs
#[derive(Clone,Copy)] struct V(f64,f64);
fn dn(x:f64)->f64{ if x>0.0 {x*(1.0-5e-16)} else {x*(1.0+5e-16)-1e-300} } fn up(x:f64)->f64{ -dn(-x) }
impl V{ fn c(x:f64)->V{V(x,x)} fn add(self,o:V)->V{V(dn(self.0+o.0),up(self.1+o.1))} fn sub(self,o:V)->V{V(dn(self.0-o.1),up(self.1-o.0))}
  fn mul(self,o:V)->V{ assert!(self.0>=0.0&&o.0>=0.0); V(dn(self.0*o.0),up(self.1*o.1)) } fn div(self,o:V)->V{ assert!(self.0>=0.0&&o.0>0.0); V(dn(self.0/o.1),up(self.1/o.0)) } fn sqrt(self)->V{V(dn(self.0.sqrt()),up(self.1.sqrt()))} }
fn green(m:V)->V{ let s=V::c(4.0).add(m); let mut a=V::c(1.0); let mut b=m.mul(V::c(8.0).add(m)).sqrt().div(s); for _ in 0..9 { let c=a.add(b).div(V::c(2.0)); b=a.mul(b).sqrt(); a=c; } V::c(1.0).div(s.mul(V(b.0.min(a.0),a.1.max(b.1)))) }
fn main(){ let n=200000usize; let (l0,l1)=((0.99e-16f64).ln(),5.01f64.ln()); let mut least=(1e9,0.0); let mut bad=0; let g=|i:usize|(l0+(l1-l0)*i as f64/n as f64).exp();
  let four=V::c(4.0); let one=V::c(1.0);
  for i in 0..n { let m=V(g(i),g(i+1)); let ia=green(V::c(m.0)); let ib=green(V::c(m.1)); let q=one.div(V(ib.0,ia.1)); let t=one.add(m.div(four)).sub(q.div(four));
    let mp=m.mul(four.add(m)); let qa=one.div(green(V::c(mp.0))); let qb=one.div(green(V::c(mp.1))); let qq=V(qa.0,qb.1); let c=V::c(2.0).add(mp.div(four)).sub(qq.div(four)); assert!(t.0>0.0);
    // worst corner: q high, t low, c high. A point x with c(x)>=c.1 is above the true one, and xy+y^2/4 increases along the curve
    let (qh,tl)=(q.1,t.0); let yf=|x:f64| if x>tl {qh*(x/tl).cbrt()} else {qh}; let (mut a,mut b)=(0.0,3.0); for _ in 0..60 { let x=0.5*(a+b); if 2.0*x*x+x*yf(x)/2.0<c.1 {a=x} else {b=x} } let x=b+1e-12;
    let y=yf(x); let y=V(y*(1.0-1e-14),y*(1.0+1e-14)); if x>tl { let l=y; let lo=V::c(l.0); let hi=V::c(l.1); let r=V::c(qh).mul(V::c(qh)).mul(V::c(qh)).mul(V::c(x)); assert!(lo.mul(lo).mul(lo).mul(V::c(tl)).1<=r.0 && hi.mul(hi).mul(hi).mul(V::c(tl)).0>=r.1); }
    let xx=V::c(x); assert!(V::c(2.0).mul(xx).mul(xx).add(xx.mul(y).div(V::c(2.0))).0>=c.1); let r=xx.mul(y).add(y.mul(y).div(four)); let e=qq.0/r.1-1.0; if !(r.1<qq.0) {bad+=1} if e<least.0 {least=(e,m.0)} }
  let d=green(V::c(1e-15)); println!("cells {n}, mu from {:.3e} to {:.3}; failures {bad}; least Q/q'-1 = {:.5} at mu = {:.3e}; I(1e-15) in [{:.10},{:.10}]",g(0),g(n),least.0,least.1,d.0,d.1);
}
