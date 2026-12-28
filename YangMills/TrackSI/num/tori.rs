// Track SI, platform T. Metropolis on small tori; quaternion links restricted to SU(2), U(1) or Z2; optional trace-zero loop at each site.
// usage: tori theory sweepsL1 ; theories su2 hk u1 z2 loopK nlP su2_5d ; check2d
use std::sync::{Arc,Mutex,atomic::{AtomicUsize,Ordering}}; use std::thread;
type Q=[f64;4];
#[inline] fn mul(a:&Q,b:&Q)->Q{[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]]}
#[inline] fn cj(a:&Q)->Q{[a[0],-a[1],-a[2],-a[3]]}
#[inline] fn dot(a:&Q,b:&Q)->f64{a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]}
struct R(u64,u64);
impl R{fn new(s:u64)->R{let mut r=R(s.wrapping_mul(0x9E3779B97F4A7C15)|1,s^0xD1B54A32D192ED03);for _ in 0..50{r.n();}r}
 #[inline] fn n(&mut self)->f64{let mut a=self.0;let b=self.1;self.0=b;a^=a<<23;a^=a>>17;a^=b^(b>>26);self.1=a;(a.wrapping_add(b)>>11) as f64/(1u64<<53) as f64}}
#[derive(Clone,Copy,PartialEq)] enum G{Su2,U1,Z2}
#[derive(Clone)] enum Act{Wilson,Nl(i32),Hk(Vec<f64>,Vec<f64>)} // Hk: log weight and beta-derivative on a grid in t
const NT:usize=4000;
fn hk(b:f64)->Act{ let k=|b:f64,x:f64|{ // SU(2) heat kernel, c_n=exp(-(n^2-1)/(2b)), by the sum over images (positive form)
   let x=x.max(1e-6).min(std::f64::consts::PI-1e-6); let mut s=0.0; let tp=2.0*std::f64::consts::PI; for m in -3i32..=3{let y=x+tp*m as f64; s+=y*(-b*y*y/2.0+b*x*x/2.0).exp();}
   s=s/x.sin(); (0.5/b)+1.5*b.ln()+0.5*(std::f64::consts::PI/2.0).ln()+s.max(1e-300).ln()-b*x*x/2.0 };
  let mut w=vec![];let mut d=vec![]; for i in 0..=NT{let t:f64=-1.0+2.0*i as f64/NT as f64; let x=t.acos(); w.push(k(b,x)); let h=1e-3*b; d.push((k(b+h,x)-k(b-h,x))/(2.0*h));} Act::Hk(w,d)}
#[inline] fn itp(v:&Vec<f64>,t:f64)->f64{let u=((t+1.0)*0.5*NT as f64).max(0.0).min(NT as f64-1e-9);let i=u as usize;let f=u-i as f64;v[i]*(1.0-f)+v[i+1]*f}
impl Act{#[inline] fn w(&self,b:f64,t:f64)->f64{match self{Act::Wilson=>b*t,Act::Nl(p)=>b*(0.5*(1.0+t)).powi(*p),Act::Hk(w,_)=>itp(w,t)}}
 #[inline] fn d(&self,t:f64)->f64{match self{Act::Wilson=>t,Act::Nl(p)=>(0.5*(1.0+t)).powi(*p),Act::Hk(_,d)=>itp(d,t)}}}
struct Out{s:f64,es:f64,t:f64,ad:f64,var:f64,np:f64}
fn run(g:G,act:&Act,b:f64,kap:f64,dims:&[usize],sw:usize,seed:u64)->Out{
 let d=dims.len(); let v:usize=dims.iter().product(); let mut r=R::new(seed); let mut st=vec![1usize;d]; for m in 1..d{st[m]=st[m-1]*dims[m-1];}
 let c=|x:usize,m:usize|(x/st[m])%dims[m]; let up:Vec<Vec<usize>>=(0..v).map(|x|(0..d).map(|m|if c(x,m)+1==dims[m]{x+st[m]-dims[m]*st[m]}else{x+st[m]}).collect()).collect();
 let dn:Vec<Vec<usize>>=(0..v).map(|x|(0..d).map(|m|if c(x,m)==0{x+dims[m]*st[m]-st[m]}else{x-st[m]}).collect()).collect();
 let mut u:Vec<Q>=vec![[1.0,0.0,0.0,0.0];v*d]; let mut h:Vec<Q>=vec![[0.0,0.0,0.0,1.0];v];
 // hot start for half of the seeds would mix phases; start cold and thermalise with annealed steps
 let mut eps:f64=0.8; let np=(v*d*(d-1)/2) as f64; let therm=(sw/8).max(400); let nb=50; let per=(sw/nb).max(1);
 let (mut bs,mut bt,mut ba,mut b2)=(vec![0.0;nb],0.0,0.0,0.0); let mut lin:Vec<Q>=vec![]; let mut quad:Vec<(Q,Q,f64)>=vec![];
 for it in 0..therm+per*nb{ let (mut ac,mut tr)=(0usize,0usize);
  for x in 0..v{ for m in 0..d{ lin.clear();quad.clear(); let xm=up[x][m];
    for n in 0..d{ if n==m{continue}
      if dims[n]==1 { quad.push((cj(&u[x*d+n]),u[xm*d+n],-1.0)); continue } // 1/2 tr(U V' U^+ V^+)
      let f=mul(&mul(&u[xm*d+n],&cj(&u[up[x][n]*d+m])),&cj(&u[x*d+n])); lin.push(cj(&f));
      let y=dn[x][n]; let f=mul(&mul(&cj(&u[up[y][m]*d+n]),&cj(&u[y*d+m])),&u[y*d+n]); lin.push(cj(&f)); }
    if kap>0.0{quad.push((h[x],cj(&h[xm]),kap));}
    let en=|q:&Q|{let mut e=0.0; for l in &lin{e+=act.w(b,dot(q,l));} for (a,c,k) in &quad{let t=dot(&mul(&mul(a,q),c),q); e+=if *k<0.0{act.w(b,t)}else{k*t};} e};
    let mut cur=u[x*d+m]; let mut e0=en(&cur);
    for _ in 0..3{ let p=match g{G::Su2=>{let a=[1.0,eps*(2.0*r.n()-1.0),eps*(2.0*r.n()-1.0),eps*(2.0*r.n()-1.0)];let q=mul(&a,&cur);let z=1.0/dot(&q,&q).sqrt();[q[0]*z,q[1]*z,q[2]*z,q[3]*z]}
      G::U1=>{let a=eps.min(3.2)*(2.0*r.n()-1.0);let q=mul(&[a.cos(),0.0,0.0,a.sin()],&cur);let z=1.0/dot(&q,&q).sqrt();[q[0]*z,0.0,0.0,q[3]*z]} G::Z2=>[-cur[0],0.0,0.0,0.0]};
      let e1=en(&p); tr+=1; if (if g==G::Z2{r.n()<1.0/(1.0+(e0-e1).exp())}else{e1>=e0||r.n()<(e1-e0).exp()}){cur=p; // Z2: heat bath, since always accepting equal energies is reducible
       e0=e1;ac+=1;} }
    u[x*d+m]=cur; }
   if kap>0.0{ let mut fl=[0.0f64;4]; let mut selfq:Option<Q>=None; for m in 0..d{ if dims[m]==1{selfq=Some(u[x*d+m]);continue}
      let uu=u[x*d+m]; let a=mul(&mul(&uu,&h[up[x][m]]),&cj(&uu)); let w=u[dn[x][m]*d+m]; let e=mul(&mul(&cj(&w),&h[dn[x][m]]),&w); for i in 1..4{fl[i]+=kap*(a[i]+e[i]);} }
     let k=(fl[1]*fl[1]+fl[2]*fl[2]+fl[3]*fl[3]).sqrt().max(1e-9); let z=(1.0+(r.n()*(1.0-(-2.0*k).exp())+(-2.0*k).exp()).ln()/k).max(-1.0).min(1.0);
     let e=[fl[1]/k,fl[2]/k,fl[3]/k]; let p=loop{let a=[2.0*r.n()-1.0,2.0*r.n()-1.0,2.0*r.n()-1.0];let s=a[0]*e[0]+a[1]*e[1]+a[2]*e[2];let q=[a[0]-s*e[0],a[1]-s*e[1],a[2]-s*e[2]];let n=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]).sqrt();if n>0.05{break [q[0]/n,q[1]/n,q[2]/n]}};
     let s=(1.0-z*z).sqrt(); let nw=[0.0,z*e[0]+s*p[0],z*e[1]+s*p[1],z*e[2]+s*p[2]];
     let ok=match selfq{None=>true,Some(q)=>{let f=|h:&Q|kap*dot(h,&mul(&mul(&q,h),&cj(&q)));let de=f(&nw)-f(&h[x]);de>=0.0||r.n()<de.exp()}}; if ok{h[x]=nw;} } }
  if it<therm{ let a=ac as f64/tr as f64; eps=(eps*(1.0+0.3*(a-0.45))).max(0.02).min(4.0); continue }
  let (mut s,mut t1,mut a1)=(0.0,0.0,0.0); for x in 0..v{for m in 0..d{for n in m+1..d{ let t=dot(&mul(&u[x*d+m],&u[up[x][m]*d+n]),&mul(&u[x*d+n],&u[up[x][n]*d+m])); s+=act.d(t);t1+=t;a1+=(4.0*t*t-1.0)/3.0; }}}
  let k=(it-therm)/per; bs[k]+=s; b2+=s*s; bt+=t1; ba+=a1; }
 let tot=(per*nb) as f64; for z in bs.iter_mut(){*z/=per as f64;} let m=bs.iter().sum::<f64>()/nb as f64; let es=(bs.iter().map(|z|(z-m).powi(2)).sum::<f64>()/(nb*(nb-1)) as f64).sqrt();
 Out{s:m,es,t:bt/tot/np,ad:ba/tot/np,var:b2/tot-m*m,np} }
fn main(){ let a:Vec<String>=std::env::args().collect(); let th=a[1].clone(); let sw:usize=a[2].parse().unwrap();
 if th=="check2d"{ // exact 2D torus of area A: Z=sum_n c_n^A
  for (g,nm) in [(G::Su2,"su2"),(G::U1,"u1"),(G::Z2,"z2")]{ let b=if g==G::Z2{0.6}else{1.7}; let z=|b:f64,ar:i32|->f64{ let m=2000; let mut s=0.0; let mut c0=0.0;
     if g==G::Z2{return ((b.cosh()).powi(ar)+(b.sinh()).powi(ar)).ln()}
     for n in 0..14{let mut c=0.0; for i in 0..m{let x=(i as f64+0.5)*std::f64::consts::PI/m as f64; let w=(b*x.cos()).exp()/m as f64; c+=if g==G::Su2{2.0*x.sin()*((n+1) as f64*x).sin()*w/(n+1) as f64}else{(n as f64*x).cos()*w};} if n==0{c0=c;} s+=(c/c0 as f64).powi(ar)*if g==G::U1&&n>0{2.0}else{1.0};} s.ln()+ar as f64*(c0 as f64).ln()};
   for dm in [[1usize,3],[2,2],[2,3]]{ let ar=(dm[0]*dm[1]) as i32; let e=(z(b+1e-4,ar)-z(b-1e-4,ar))/2e-4; let o=run(g,&Act::Wilson,b,0.0,&dm,sw,7); println!("{nm} {dm:?} <S>={:.4}({:.4}) exact {:.4}",o.s,o.es,e);} }
  for dm in [[1usize,3],[2,3]]{ let ar=(dm[0]*dm[1]) as f64; let b=1.7; let z=|b:f64|(1..40).map(|n|(-ar*((n*n-1) as f64)/(2.0*b)).exp()).sum::<f64>().ln(); let o=run(G::Su2,&hk(b),b,0.0,&dm,sw,7); println!("hk {dm:?} dlogZ/db={:.4}({:.4}) exact {:.4}",o.s,o.es,(z(b+1e-4)-z(b-1e-4))/2e-4);} return }
 let mut d=4; let (mut g,mut kap,mut act)=(G::Su2,0.0,0); if th=="u1"{g=G::U1} if th=="z2"{g=G::Z2} if th=="hk"{act=1} if let Some(k)=th.strip_prefix("loop"){kap=k.parse().unwrap()} if let Some(p)=th.strip_prefix("nl"){act=100+p.parse::<i32>().unwrap()} if th=="su2_5d"{d=5}
 let (nn,h)=if g==G::Z2{(20usize,0.06)}else if act>100{(20,0.6)}else{(20,0.2)};
 // fine window across the transition: 5 points per base step
 let (lo,hi)=match th.as_str(){"su2"|"hk"=>(1.4,2.8),"u1"=>(0.6,1.4),"loop16"=>(0.6,1.6),"loop4"=>(0.8,2.0),"loop1"=>(1.2,2.6),"nl8"=>(3.0,4.8),"su2_5d"=>(1.2,2.0),_=>(9e9,9e9)};
 let mut gr:Vec<(f64,bool)>=vec![]; for i in 1..=nn{let b=h*i as f64; if b>lo+1e-6&&b<hi+1e-6{for k in 1..5{gr.push((b-h+h*k as f64/5.0,false));}} gr.push((b,true));} let nn=gr.len(); let gr=Arc::new(gr);
 let mk=|t:usize,s:usize|{let mut v=vec![s;d];v[0]=t;v}; let vols=[mk(1,2),mk(2,2),mk(2,4),mk(4,4)]; let mult=[24usize,12,2,1];
 let mut jobs=vec![]; for i in (1..=nn).rev(){for v in (0..4).rev(){jobs.push((i,v));}} jobs.sort_by_key(|j|std::cmp::Reverse(j.1)); let jobs=Arc::new(jobs); let nx=Arc::new(AtomicUsize::new(0)); let res=Arc::new(Mutex::new(std::collections::HashMap::new()));
 let hs:Vec<_>=(0..11).map(|_|{let gr=gr.clone();let (jobs,nx,res,vols)=(jobs.clone(),nx.clone(),res.clone(),vols.clone());thread::spawn(move||loop{let k=nx.fetch_add(1,Ordering::SeqCst);if k>=jobs.len(){break}let (i,v)=jobs[k];let b=gr[i-1].0;
   let ac=if act==0{Act::Wilson}else if act==1{hk(b)}else{Act::Nl(act-100)}; let o=run(g,&ac,b,kap,&vols[v],sw*mult[v],(i*10+v) as u64+977); res.lock().unwrap().insert((i,v),o);})}).collect(); for x in hs{x.join().unwrap();}
 let r=res.lock().unwrap(); let mut acc=[[0.0f64;2];2]; let mut pr=[[0.0f64;2];2];
 let mut bp=0.0; for i in 1..=nn{ let b=gr[i-1].0; let h=b-bp; bp=b; let mut row=format!("{th},{b:.3}"); for l in 0..2{ let (o1,o2)=(&r[&(i,2*l)],&r[&(i,2*l+1)]); let e=2.0*o1.s-o2.s; let ee=(4.0*o1.es*o1.es+o2.es*o2.es).sqrt();
    acc[l][0]+=0.5*h*(e+pr[l][0]); acc[l][1]+=0.25*h*h*(ee*ee+pr[l][1]*pr[l][1]); // neighbouring half-weights treated as independent
    pr[l]=[e,ee]; row+=&format!(",{:.5},{:.5},{:.5},{:.5}",acc[l][0],(2.0*acc[l][1]).sqrt(),b*e,b*ee); if l==1{row+=&format!(",{:.6},{:.6},{:.6}",o2.t,o2.ad,b*b*o2.var/o2.np);} } if gr[i-1].1{println!("{row}");} } }
