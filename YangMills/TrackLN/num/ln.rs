// Track LN. The O(N) spin model at N = infinity, bond weight exp(N u(s.s')). Migdal-Kadanoff step, defect and step inequality.
// CRITERIA, fixed before the first run.
//  A. Plain step true: D(f_n,2L) <= D(f_{n+1},L) at every n >= 0, every L >= 2 scanned, D > 1e-9 (below that rounding). One violation: false.
//  B. Slack = s with D(f_n, 2L e^-s) = D(f_{n+1},L), in log length. True with slack M if min s >= -M. Report min s and its place.
//  C. Controls: 1D must give equality to 1e-9. 3D must violate A at and above the critical coupling.
//  D. No jump: the saddle must be unique; checked by concavity of u_n on (0,1).
// Point (t, q) = (bond expectation, 1/u'(t)). Step with power z=2^(d-1): 1+t' = 2t^2 + t q/z, q' = q^2/z^2 + 2 t q/z.
// Exact at N = infinity: log Z / N = max over covariances G >= 0, diag G = 1, of sum_b u(G_b) + (1/2) log det G.
// Build: rustc -O ln.rs. Usage: ln mode args
use std::cell::RefCell; thread_local!{static ZS:RefCell<Vec<f64>>=RefCell::new(vec![]);} // powers of a tuned flow; empty: the fixed power z
fn lam(k:f64,n:usize,z:f64,t:f64)->f64{ lamq(k,n,z,t).0 }
// u_n'(t) for u_0 = k t. Two-point iteration: t backwards (contracting), q forwards. Second value: p = dq/dt.
fn lamq(k:f64,n:usize,z:f64,t:f64)->(f64,f64){ let zs:Vec<f64>=ZS.with(|c|{let c=c.borrow(); (0..n).map(|j|if j<c.len(){c[j]}else{z}).collect()});
    let mut ts=vec![t;n+1]; let mut qs=vec![1.0/k;n+1];
    for it in 0..400 { for j in 0..n { qs[j+1]=qs[j]*qs[j]/(zs[j]*zs[j])+2.0*ts[j]*qs[j]/zs[j]; }
        let mut dm=0.0f64; for j in (0..n).rev() { let a=qs[j]/zs[j]; let c=1.0+ts[j+1]; let x=2.0*c/(a+(a*a+8.0*c).sqrt()); dm=dm.max((x-ts[j]).abs()); ts[j]=x; }
        if dm<1e-15 && it>1 {break} if it==399 && dm>1e-12 {eprintln!("lamq: no convergence {} {} {} {:e}",k,n,t,dm)} }
    for j in 0..n { qs[j+1]=qs[j]*qs[j]/(zs[j]*zs[j])+2.0*ts[j]*qs[j]/zs[j]; }
    let mut p=0.0; for j in 0..n { let (t,q)=(ts[j],qs[j]); p=(2.0*q/zs[j]+(2.0*q/(zs[j]*zs[j])+2.0*t/zs[j])*p)/(4.0*t+q/zs[j]+t*p/zs[j]); }
    (1.0/qs[n],p) }
const GX:[f64;5]=[0.1488743389816312,0.4333953941292472,0.6794095682990244,0.8650633666889845,0.9739065285171717];
const GW:[f64;5]=[0.2955242247147529,0.2692667193099963,0.2190863625159820,0.1494513491505806,0.0666713443086881];
fn du(k:f64,n:usize,z:f64,a:f64,b:f64)->f64{ let (c,h)=(0.5*(a+b),0.5*(b-a)); (0..5).map(|i|GW[i]*(lam(k,n,z,c+h*GX[i])+lam(k,n,z,c-h*GX[i]))).sum::<f64>()*h }
// torus l1 x l2^(d-1), couplings a (direction 1), b (others). Returns M, t1, t2, sum of logs per site
struct Bx{m:f64,t1:f64,t2:f64,sl:f64}
fn modes(l2:usize,d:usize)->Vec<(f64,f64)>{ // (sum of 2-2cos over transverse, multiplicity)
    let one:Vec<(f64,f64)>=(0..=l2/2).map(|j|{let s=(std::f64::consts::PI*j as f64/l2 as f64).sin(); (4.0*s*s, if j==0||2*j==l2 {1.0} else {2.0})}).collect();
    let mut v=vec![(0.0,1.0)]; for _ in 1..d { let mut w=vec![]; for x in &v { for y in &one { w.push((x.0+y.0,x.1*y.1)); } } v=w; } v }
fn bx(l1:usize,l2:usize,d:usize,a:f64,b:f64)->Bx{
    let md=modes(l2,d); let vt=(l2 as f64).powi(d as i32-1); let l=l1 as f64;
    let ev=|m:f64|{ let (mut s0,mut s1,mut s2,mut sl,mut ds)=(0.0,0.0,0.0,0.0,0.0); for &(e,w) in &md { let x=(m+b*e)/a; let sh=(x*(1.0+x/4.0)).sqrt(); // sinh om, 2cosh om-2=x
            let om=2.0*((x.sqrt()/2.0).asinh()); let y=(-l*om).exp(); let om1=-(-l*om).exp_m1(); let c=(1.0+y)/om1; let g=c/(2.0*a*sh);
            s0+=w*g; s1+=w*((1.0+x/2.0)*c/sh-1.0)/(2.0*a); if d>1 {s2+=w*g*(1.0-e/(2.0*(d as f64-1.0)));} sl+=w*(l*a.ln()+l*om+2.0*om1.ln());
            // dg/dx
            let dom=1.0/(2.0*sh); let dc=-2.0*l*y/(om1*om1)*dom; ds+=w*(dc/sh-c*(0.5+x/4.0)/(sh*sh*sh))/(2.0*a*a); }
        (s0/vt,s1/vt,s2/vt,sl/(vt*l),ds/vt) };
    // solve s0(m)=1 ; 1/s0 is increasing and nearly linear in m
    let mut m=1.0/(l*vt); for i in 0..200 { let r=ev(m); let f=1.0/r.0-1.0; let df=-r.4/(r.0*r.0); let mut n=m-f/df; if n<=0.0 {n=m/10.0} let e=(n-m).abs(); m=n; if e<1e-15*m || (i>40&&e<1e-13*m) {break} }
    let r=ev(m); Bx{m,t1:r.1,t2:r.2,sl:r.3} }
fn sad(k:f64,n:usize,z:f64,l1:usize,l2:usize,d:usize,g:(f64,f64))->(f64,f64,Bx){
    let (mut a,mut b)=g; let mut w=1.0; let mut last=1e9; for i in 0..500 { let r=bx(l1,l2,d,a,b); let na=lam(k,n,z,r.t1.min(1.0)); let nb=if d>1 {if l1==l2 {na} else {lam(k,n,z,r.t2)}} else {1.0}; let e=((na-a)/a).abs().max(((nb-b)/b).abs());
        if e<3e-14 || (i>60&&e<1e-12) {break} if e>0.7*last {w*=0.7} last=e; if e.is_nan() {return (a,b,r)} if i==499 {eprintln!("sad: residual {:e}",e)} a+=w*(na-a); b+=w*(nb-b); }
    let r=bx(l1,l2,d,a,b); (a,b,r) }
fn defect(k:f64,n:usize,d:usize,l:usize)->f64{ let z=(1u32<<(d-1)) as f64;
    let g=lam(k,n,z,0.9); let (af,_,f)=sad(k,n,z,2*l,2*l,d,(g,g)); let (a,b,h)=sad(k,n,z,l,2*l,d,(af,af));
    let v=(2.0*l as f64).powi(d as i32); let e=d as f64-1.0; let tf=f.t1;
    let mut x=du(k,n,z,tf,h.t1)-a*h.t1+af*tf + (h.m-f.m)/2.0+(a-af) -0.5*(h.sl-f.sl); if d>1 {x+=e*(du(k,n,z,tf,h.t2)-b*h.t2+af*tf+(b-af));} v*x }
fn agm(mut a:f64,mut b:f64)->f64{ for _ in 0..60 { let c=0.5*(a+b); b=(a*b).sqrt(); a=c; if (a-b).abs()<1e-16*a {break} } a }
fn green(mu:f64)->f64{ let a=4.0+mu; 1.0/(a*agm(1.0,(mu*(8.0+mu)).sqrt()/a)) }
// infinite-volume mass of f_n in 2D
fn mass(k:f64,n:usize)->(f64,f64,f64){ let h=|y:f64|{ let mu=y.exp(); let g=green(mu); let t=1.0+mu/4.0-0.25/g; lam(k,n,2.0,t)-g }; let (mut a,mut b)=(-300.0f64,40.0f64); for _ in 0..200 { let c=0.5*(a+b); if h(c)<0.0 {a=c} else {b=c} if b-a<1e-14 {break} } let mu=(0.5*(a+b)).exp(); let g=green(mu); (2.0*(mu.sqrt()/2.0).asinh(),g,1.0+mu/4.0-0.25/g) }
// power 2 - x/width at each step
fn tune(k:f64,x:f64,nn:usize){ ZS.with(|c|c.borrow_mut().clear()); for n in 0..nn { let w=lam(k,n,2.0,1.0); let z=(2.0-x/w).max(0.5); ZS.with(|c|c.borrow_mut().push(z)); } }
fn main(){ let mut a:Vec<String>=std::env::args().collect(); let mut xt=0.0; if a.last().unwrap().starts_with("x=") { xt=a.pop().unwrap()[2..].parse().unwrap(); } 
  if a.last().unwrap().starts_with("z=") { let z:f64=a.pop().unwrap()[2..].parse().unwrap(); ZS.with(|c|*c.borrow_mut()=vec![z;200]); } // a fixed power other than 2^(d-1)
  let f=|i:usize|a[i].parse::<f64>().unwrap();
  if xt!=0.0 { let k=if a[1]=="inf" {f(2)} else {f(3)}; tune(k,xt,if a[1]=="inf" {f(3) as usize+1} else {f(5) as usize+1}); }
  match a[1].as_str() {
  "inf"=>{ let k=f(2); let nn=f(3) as usize; println!("n  width  xi  slack s=log(2m_n/m_(n+1))"); let mut m=mass(k,0); for n in 0..nn { let m1=mass(k,n+1); println!("{n:3} {:.4} {:.5e} {:.5}",lam(k,n,2.0,1.0),1.0/m.0,(2.0*m.0/m1.0).ln()); m=m1; } }
  "step"=>{ // d k n0 n1 L...
     let d=f(2) as usize; let k=f(3); let (n0,n1)=(f(4) as usize,f(5) as usize); let ls:Vec<usize>=a[6..].iter().map(|x|x.parse().unwrap()).collect(); let z=(1u32<<(d-1)) as f64;
     println!("d={d} kappa={k}. per L: D(f_n,2L) | D(f_(n+1),L) | slack s"); for n in n0..n1 { let mut o=format!("n={n} w={:.3}",lam(k,n,z,1.0)); for &l in &ls { let x=defect(k,n,d,2*l); let y=defect(k,n+1,d,l); let x1=defect(k,n,d,2*l+2); let x0=defect(k,n,d,2*l-if l>1 {2} else {1}); let sl=(x1/x0).ln()/((2*l+2) as f64/(2*l-if l>1 {2} else {1}) as f64).ln(); o+=&format!("  [{l}] {x:.6} {y:.6} {:+.4}{}",-(y/x).ln()/sl,if x>y+1e-9 {" VIOL"} else {""}); } println!("{o}"); } }
  "D"=>{ let d=f(2) as usize; let n=f(4) as usize; for x in &a[5..] { println!("L={x} D={:.12}",defect(f(3),n,d,x.parse().unwrap())); } }
  "scan"=>{ // d Lmax kmin kmax nk nsteps: smallest slack and number of violations over all n, L >= 1
     let d=f(2) as usize; let lm=f(3) as usize; let z=(1u32<<(d-1)) as f64; let nk=f(6) as usize; let mut res:std::collections::BTreeMap<usize,(f64,f64,f64,usize,usize)>=Default::default();
     for i in 0..nk { let k=f(4)*(f(5)/f(4)).powf(i as f64/(nk.max(2)-1) as f64); for n in 0..f(7) as usize { let mut l=1; while l<=lm { if lam(k,n+1,z,0.5)<2e-3 {break} let x=defect(k,n,d,2*l); let y=defect(k,n+1,d,l); if x>1e-7 { let h=(l/4).max(1); let sl=(defect(k,n,d,2*l+h)/defect(k,n,d,2*l-h)).ln()/((2*l+h) as f64/(2*l-h) as f64).ln();
        let s=-(y/x).ln()/sl; let e=res.entry(l).or_insert((1e9,0.0,0.0,0,0)); e.4+=1; if x>y {e.3+=1; if e.3<4 {println!("violation k={k:.4} n={n} L={l} {x:.9} {y:.9}")}} if sl<0.0&&s<e.0 {e.0=s;e.1=lam(k,n,z,1.0);e.2=x;} } l=if l<4 {l+1} else {l*2}; } } }
     for (l,e) in res { println!("L={l}: least slack {:.4} at width {:.3}, D={:.4}; violations {} of {}",e.0,e.1,e.2,e.3,e.4); } }
  "mono"=>{ // L = 1.. at fixed n=0: is D decreasing in L, concave in log L, log-concave (step 2)
     for x in &a[2..] { let k:f64=x.parse().unwrap(); let ls:Vec<usize>=(0..9).map(|j|1<<j).collect(); let ds:Vec<f64>=ls.iter().map(|&l|defect(k,0,2,l)).collect(); let up=(1..64).filter(|&l|defect(k,0,2,l+1)>defect(k,0,2,l)+1e-11).collect::<Vec<_>>();
       println!("kappa={k} D(1,2,4..)={}",ds.iter().map(|d|format!("{d:.5}")).collect::<Vec<_>>().join(" ")); println!("   rises at L->L+1 for L in {up:?}; second difference in log2 L: {}; ratio D(L)D(4L)/D(2L)^2: {}",(0..7).map(|j|format!("{:+.4}",ds[j]+ds[j+2]-2.0*ds[j+1])).collect::<Vec<_>>().join(" "),(0..7).filter(|&j|ds[j+2]>1e-8).map(|j|format!("{:.4}",ds[j]*ds[j+2]/ds[j+1]/ds[j+1])).collect::<Vec<_>>().join(" ")); } }
  "scal"=>{ // scaling function F(x), x = m L; g(y)=y(ln y-1)/8pi, images by theta sums
     // p(y) = L^2 * sum over images of (1/2) int ds/s /(4 pi s) e^{-ys} (theta1 theta2 - 1)
     let th=|s:f64,l:f64|{ if s<0.3*l*l { let mut r=1.0; for w in 1..12 {r+=2.0*(-(w*w) as f64*l*l/(4.0*s)).exp()} r } else { let mut r=1.0; for w in 1..12 {r+=2.0*(-(w*w) as f64*4.0*9.869604401089358*s/(l*l)).exp()} r*(4.0*std::f64::consts::PI*s).sqrt()/l } };
     let p=|y:f64,l1:f64,j:i32|{ let h=0.02; let mut r=0.0; let mut u=-7.0f64; while u<(60.0/y).ln().max(1.0) { let s=u.exp(); r+=h*0.5/(4.0*std::f64::consts::PI*s)*(-y*s).exp()*(th(s,l1)*th(s,2.0)-1.0)*(if j==1 {-s} else {1.0}); u+=h; } r }; // j=1: derivative
     let pi=std::f64::consts::PI; let val=|tau:f64,l1:f64|{ let (mut a,mut b)=(-14.0f64,14.0f64); for _ in 0..60 { let c=0.5*(a+b); if c/(8.0*pi)+p(c.exp(),l1,1)-tau/(4.0*pi)<0.0 {a=c} else {b=c} } let y=(0.5*(a+b)).exp(); (y*(y.ln()-1.0-2.0*tau)/(8.0*pi)+p(y,l1,0),y) };
     let ff=|tau:f64|{ let (h,f)=(val(tau,1.0),val(tau,2.0)); (4.0*(h.0-f.0),(h.1-f.1)/pi) };
     println!("x=mL  F  -dF/dlogx  d2F/dlogx2  d2 log F/dlogx2"); for i in 0..14 { let tau=-6.0+0.6*i as f64; let e=0.01; let (a,b,c)=(ff(tau-e),ff(tau),ff(tau+e)); let d2=-(c.1-a.1)/(2.0*e); println!("{:.5} {:.6} {:.6} {:+.6} {:+.6}",tau.exp(),b.0,b.1,d2,d2/b.0-(b.1/b.0).powi(2)); } }
  "jump"=>{ // convex u = k ((1+t)/2)^p: number of infinite-volume saddles
     for x in &a[2..] { let p:f64=x.parse().unwrap(); let mut best=(0,0.0); for i in 0..400 { let k=0.05*1.02f64.powi(i); let mut c=0; let mut pr=0.0; for j in 0..4000 { let mu=(-60.0+j as f64*0.02f64).exp(); let g=green(mu); let t=1.0+mu/4.0-0.25/g; let h=k*p/2.0*((1.0+t)/2.0).powf(p-1.0)-g; if j>0 && h*pr<0.0 {c+=1} pr=h; } if c>best.0 {best=(c,k)} } println!("p={p}: at most {} saddles (kappa={:.3})",best.0,best.1); } }
  "low"=>{ // infinite volume, all n at once: least slack the cone allows
     let mut w=(1e9,0.0,0.0); let mut i=0; while i<2400 { let lm=-46.0+i as f64*0.025; i+=1; let mu=lm.exp(); let g=green(mu); let t=1.0+mu/4.0-0.25/g; let q=1.0/g; let h=|y:f64|{ let m=y.exp(); let gg=green(m); let c=2.0+m/4.0-0.25/gg; let (mut a,mut b)=(0.0,2.0); for _ in 0..70 { let x=0.5*(a+b); let r=if x>t {q*(x/t).cbrt()} else {q}; if 2.0*x*x+x*r/2.0<c {a=x} else {b=x} } let x=0.5*(a+b); let r=if x>t {q*(x/t).cbrt()} else {q}; 1.0/(x*r+r*r/4.0)-gg }; let (mut a,mut b)=(lm-3.0,2.0*lm.max(0.0)+lm.min(0.0)+6.0); for _ in 0..70 { let c=0.5*(a+b); if h(c)<0.0 {a=c} else {b=c} } let ma=|y:f64|2.0*((y.exp()).sqrt()/2.0).asinh(); let s=(2.0*ma(lm)/ma(0.5*(a+b))).ln(); if i%200==1 {println!("mu={mu:.3e} I={g:.4} m={:.4} slack>={s:.5}",ma(lm))} if s<w.0 {w=(s,mu,g);} } println!("least {:.5} at mu={:.3e} I={:.3}; limit log 2 - pi/6 = {:.5}",w.0,w.1,w.2,2f64.ln()-std::f64::consts::PI/6.0); }
  "W"=>{ // reduction: all n at once, from the cone 0<=p<=q/(3t). Lmax
     let lm=f(2) as usize; let mut l=1; while l<=lm { let mut w=(1e9,0.0,0.0,0.0); let mut bad=0; let mut cnt=0; let mut mono=true; let mut prev=-1e9; for i in 0..400 { let lk=-2.5+i as f64*0.0125; let k=10f64.powf(lk); // f has coupling k at its saddle on the full torus of side 4L
          let r=bx(4*l,4*l,2,k,k); let (t,q)=(r.t1,1.0/k); let lo=wlow(t,q,l); let dl=dw(lo,l,true); let df=dw(k,2*l,false); if lo.is_finite() { if dl<prev-1e-10 {mono=false} prev=dl; if df>1e-7 { cnt+=1; if dl<=df {bad+=1} let e=(dl-df)/df.min(1.0); if e<w.0 {w=(e,k,df,lo);} } } }
        println!("L={l}: least (lower bound - D)/min(D,1) = {:.5} at kappa {:.3}, D={:.4}, kappa'={:.3}; failures {bad} of {cnt}; lower bound monotone {mono}",w.0,w.1,w.2,w.3); l=if l<8 {l+1} else {l*2}; } }
  _=>{} } }
// Wilson defect at coupling k, box l; with the largest concavity loss the cone allows
fn dw(k:f64,l:usize,loss:bool)->f64{ let f=bx(2*l,2*l,2,k,k); let h=bx(l,2*l,2,k,k); let v=4.0*(l*l) as f64; let mut x=(h.m-f.m)/2.0-0.5*(h.sl-f.sl); if loss { for t in [h.t1,h.t2] { let e=(t-f.t1)/f.t1; let c=if e.abs()<1e-4 {e*e/6.0-2.0*e*e*e/27.0} else {e-1.5*((1.0+e).powf(2.0/3.0)-1.0)}; x-=k*f.t1*c; } } v*x }
// least coupling of Tf at its saddle on the torus of side 2l, given the point (t,q) of f and the cone
fn wlow(t:f64,q:f64,l:usize)->f64{ let g=|k:f64|{ let r=bx(2*l,2*l,2,k,k); let c=1.0+r.t1; // preimage on the extreme curve q1=q max(1,(t1/t)^(1/3)) [t1>t] or q1=q (t1<t)
        let (mut a,mut b)=(0.0,2.0); for _ in 0..80 { let x=0.5*(a+b); let y=if x>t {q*(x/t).cbrt()} else {q}; if 2.0*x*x+x*y/2.0<c {a=x} else {b=x} } let x=0.5*(a+b); let y=if x>t {q*(x/t).cbrt()} else {q}; 1.0/(x*y+y*y/4.0)-k };
    let (mut a,mut b)=(1e-9f64,2.0/q+4.0/q/q); if g(b)>0.0 {return f64::NAN} for _ in 0..70 { let c=if b/a>4.0 {(a*b).sqrt()} else {0.5*(a+b)}; if g(c)>0.0 {a=c} else {b=c} } 0.5*(a+b) }
