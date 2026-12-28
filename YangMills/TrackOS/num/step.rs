// Track OS Monte Carlo (evidence only). SU(2) in d = 4 or 5, weight f_n = n-th decimation of the Wilson weight.
//   step gf  <d> <beta> <n> <N> <therm> <configs> <skip> <seed>    t^2 E on N^d at sqrt(8t) = c N; 4 chains
//   step def <d> <beta> <n> <L> <tmin> <points> <sweeps> <seed>    D_f(L) by integrating over f^t, tmin <= t <= 1 (D(tmin) must be known)
// Environment B: decimation scale factor (default 2). Environment U1=1: U(1) instead of SU(2), angle theta with weight exp(beta (cos theta - 1)).
// D_f(L) = 2 log Z(L x (2L)^(d-1)) - log Z((2L)^d). Errors: 4 chains x 5 bins. Build: rustc -O -C target-cpu=native step.rs
use std::f64::consts::PI;
const N: usize = 4096; const T: usize = 8192;
fn bb()->i32 { static F:std::sync::OnceLock<i32>=std::sync::OnceLock::new(); *F.get_or_init(|| std::env::var("B").map(|x| x.parse().unwrap()).unwrap_or(2)) }
fn u1()->bool { static F:std::sync::OnceLock<bool>=std::sync::OnceLock::new(); *F.get_or_init(|| std::env::var("U1").is_ok()) }
fn decim(lf: &[f64], p: f64) -> Vec<f64> {
    if u1() { let th: Vec<f64> = (0..N).map(|i| (i as f64+0.5)*PI/N as f64).collect(); let c0:f64=(0..N).map(|i| (p*lf[i]).exp()).sum(); let mut h=vec![1.0;N];
        for j in 1..700 { let q=j as f64; let c:f64=(0..N).map(|i| (p*lf[i]).exp()*(q*th[i]).cos()).sum(); let r=(c/c0).powi(bb()*bb()); for i in 0..N {h[i]+=2.0*r*(q*th[i]).cos();} if r<1e-16 {break;} }
        let m=h[0]; return h.iter().map(|x| (x/m).max(1e-15).ln()).collect(); }
    let th: Vec<f64> = (0..N).map(|i| (i as f64+0.5)*PI/N as f64).collect(); let mut h = vec![0.0; N]; let mut c0 = 1.0;
    for j in 1..700 { let q = j as f64; let c: f64 = (0..N).map(|i| (p*lf[i]).exp()*(q*th[i]).sin()*th[i].sin()/q).sum(); if j==1 {c0=c;}
        let r = (c/c0).powi(bb()*bb()); for i in 0..N { h[i] += r*q*(q*th[i]).sin()/th[i].sin(); } if r*q*q < 1e-16 && j>3 {break;} }
    let m = h[0]; h.iter().map(|x| (x/m).max(1e-15).ln()).collect() }
thread_local! { static HS: std::cell::Cell<f64> = std::cell::Cell::new(std::env::var("HS").map(|x| x.parse().unwrap()).unwrap_or(1.0)); } // HS scales the flow step
struct R(u64);
impl R { fn u(&mut self) -> f64 { self.0 ^= self.0<<13; self.0 ^= self.0>>7; self.0 ^= self.0<<17; (self.0>>11) as f64/9007199254740992.0 } }
type Q = [f64;4];
#[inline] fn mul(a:&Q,b:&Q)->Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3], a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]] }
#[inline] fn dg(a:&Q)->Q { [a[0],-a[1],-a[2],-a[3]] }
#[inline] fn dot(a:&Q,b:&Q)->f64 { a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3] }
fn unit(a:&Q)->Q { let q=1.0/dot(a,a).sqrt(); [a[0]*q,a[1]*q,a[2]*q,a[3]*q] }
fn rnd(g:&mut R,e:f64)->Q { if u1() { let a=if e>=1.0 {PI} else {e*1.5}*(2.0*g.u()-1.0); return [a.cos(),a.sin(),0.0,0.0]; } loop { let v=[2.0*g.u()-1.0,2.0*g.u()-1.0,2.0*g.u()-1.0,2.0*g.u()-1.0];
    if e>=1.0 { let r=dot(&v,&v); if r>1.0||r<1e-6 {continue;} return unit(&v); }
    let w=[v[1]*e,v[2]*e,v[3]*e]; let r=w[0]*w[0]+w[1]*w[1]+w[2]*w[2]; if r>=1.0 {continue;} return [(1.0-r).sqrt(),w[0],w[1],w[2]]; } }
struct Lat { d:usize, v:usize, up:Vec<[usize;5]>, dn:Vec<[usize;5]>, u:Vec<[Q;5]> }
impl Lat {
    fn new(n:&[usize])->Lat { let d=n.len(); let v:usize=n.iter().product(); let mut st=vec![1;d]; for i in 1..d {st[i]=st[i-1]*n[i-1];}
        let nb=|s:usize,m:usize,k:usize| {let c=(s/st[m])%n[m]; s-c*st[m]+((c+k)%n[m])*st[m]};
        let f=|k:bool| (0..v).map(|s| {let mut a=[0;5]; for m in 0..d {a[m]=nb(s,m,if k {1} else {n[m]-1});} a}).collect::<Vec<_>>();
        Lat{d,v,up:f(true),dn:f(false),u:vec![[[1.0,0.0,0.0,0.0];5];v]} }
    // b with x . b = Re(half trace of plaquette)
    #[inline] fn staples(&self,s:usize,m:usize,o:&mut [Q;8])->usize { let u=&self.u; let mut c=0; for k in 0..self.d { if k==m {continue;} let e=self.dn[s][k];
        o[c]=mul(&mul(&u[s][k],&u[self.up[s][k]][m]),&dg(&u[self.up[s][m]][k]));
        o[c+1]=mul(&dg(&u[e][k]),&mul(&u[e][m],&u[self.up[e][m]][k])); c+=2; } c }
    fn action(&self,look:&dyn Fn(f64)->f64)->f64 { let mut a=0.0; for s in 0..self.v { for m in 0..self.d { for k in m+1..self.d {
        a+=look(dot(&mul(&self.u[s][m],&self.u[self.up[s][m]][k]),&mul(&self.u[s][k],&self.u[self.up[s][k]][m]))); } } } a }
    fn e_plaq(&self)->f64 { self.action(&|x| 4.0*(1.0-x))/self.v as f64 }
    fn e_clov(&self)->f64 { let u=&self.u; let mut a=0.0; for s in 0..self.v { for m in 0..self.d { for k in m+1..self.d {
        let (xm,xk)=(self.dn[s][m],self.dn[s][k]); let xmk=self.dn[xm][k]; let (um,uk)=(self.up[s][m],self.up[s][k]);
        let p1=mul(&mul(&u[s][m],&u[um][k]),&dg(&mul(&u[s][k],&u[uk][m])));
        let p2=mul(&mul(&u[s][k],&dg(&u[self.up[xm][k]][m])),&mul(&dg(&u[xm][k]),&u[xm][m]));
        let p3=mul(&mul(&dg(&u[xm][m]),&dg(&u[xmk][k])),&mul(&u[xmk][m],&u[xk][k]));
        let p4=mul(&mul(&dg(&u[xk][k]),&u[xk][m]),&mul(&u[self.up[xk][m]][k],&dg(&u[s][m])));
        for i in 1..4 { let q=0.25*(p1[i]+p2[i]+p3[i]+p4[i]); a+=2.0*q*q; } } } } a/self.v as f64 }
    fn sweep(&mut self,look:&dyn Fn(f64)->f64,t:f64,e:&mut f64,adapt:bool,g:&mut R,or:usize) { let mut st=[[0.0;4];8]; let (mut ac,mut tot)=(0.0,0.0);
        for it in 0..=or { for s in 0..self.v { for m in 0..self.d { let c=self.staples(s,m,&mut st); let en=|x:&Q|->f64 {let mut a=0.0; for b in &st[..c] {a+=look(dot(x,b));} a};
            let mut x=self.u[s][m]; let mut ex=en(&x);
            if it>0 { let mut b=[0.0;4]; for q in &st[..c] {for i in 0..4 {b[i]+=q[i];}} if dot(&b,&b)<1e-12 {continue;} let b=unit(&b); let z=2.0*dot(&x,&b);
                let y=[z*b[0]-x[0],z*b[1]-x[1],z*b[2]-x[2],z*b[3]-x[3]]; let ey=en(&y); if g.u()<(t*(ey-ex)).exp() {x=y;} }
            else { for h in 0..4 { let r=rnd(g,if h==0 {1.0} else {*e}); let y=mul(&r,&x); let ey=en(&y); if h>0 {tot+=1.0;} if g.u()<(t*(ey-ex)).exp() {x=y;ex=ey; if h>0 {ac+=1.0;}} } }
            self.u[s][m]=unit(&x); } } }
        if adapt { *e=(*e*(1.0+0.3*(ac/tot-0.45))).clamp(0.02,0.99); } }
    fn flow(&mut self,h:f64) { // Luescher's third-order scheme for the Wilson flow
        let mut z=vec![[[0.0f64;3];5];self.v]; let mut st=[[0.0;4];8];
        for (a,b) in [(0.25,0.0),(8.0/9.0,-17.0/9.0),(0.75,-1.0)] {
            for s in 0..self.v { for m in 0..self.d { let c=self.staples(s,m,&mut st); let mut w=[0.0;4]; for q in &st[..c] {for i in 0..4 {w[i]+=q[i];}}
                let p=mul(&self.u[s][m],&dg(&w)); for i in 0..3 { let f=-h*p[i+1]; z[s][m][i]=match () {_ if b==0.0 => a*f, _ if b< -1.5 => a*f+b*z[s][m][i], _ => a*f+b*z[s][m][i]}; } } }
            for s in 0..self.v { for m in 0..self.d { let w=z[s][m]; let r=(w[0]*w[0]+w[1]*w[1]+w[2]*w[2]).sqrt(); let k=if r<1e-9 {1.0} else {r.sin()/r};
                self.u[s][m]=unit(&mul(&[r.cos(),k*w[0],k*w[1],k*w[2]],&self.u[s][m])); } } } }
}
fn tree(n:usize,d:usize,t:f64)->(f64,f64) { // sum over k != 0 of e^{-2 t k^2} (plaquette, clover weight), per site
    let mut s=(0.0,0.0); let v=n.pow(d as u32); for i in 1..v { let mut j=i; let mut k=[0.0;5]; for m in 0..d {k[m]=2.0*PI*(j%n) as f64/n as f64; j/=n;}
        let h:Vec<f64>=(0..d).map(|m| 4.0*(k[m]/2.0).sin().powi(2)).collect(); let c:Vec<f64>=(0..d).map(|m| (k[m]/2.0).cos().powi(2)).collect(); let q:f64=h.iter().sum(); let w=(-2.0*t*q).exp();
        let mut x=0.0; for a in 0..d {for b in a+1..d {x+=(h[a]+h[b])*c[a]*c[b];}} s.0+=w*(d-1) as f64; s.1+=w*x/q; } (s.0/v as f64,s.1/v as f64) }
fn stat(x:&[f64])->(f64,f64) { let n=x.len() as f64; let m=x.iter().sum::<f64>()/n; (m,(x.iter().map(|y|(y-m)*(y-m)).sum::<f64>()/n/(n-1.0)).sqrt()) }
fn main() {
    let a:Vec<String>=std::env::args().collect(); let g=|i:usize|->f64{a[i].parse().unwrap()}; let d=g(2) as usize; let (b,k)=(g(3),g(4) as usize);
    let mut f:Vec<f64>=(0..N).map(|i| b*(((i as f64+0.5)*PI/N as f64).cos()-1.0)).collect(); for _ in 0..k {f=decim(&f,(bb() as f64).powi(d as i32-2));} let mx=f[0];
    // table in y = sqrt((1-x)/2) = sin(theta/2): smooth at theta = 0
    let tab:Vec<f64>=(0..=T).map(|i| {let th=2.0*(i as f64/T as f64).asin(); let y=(th/PI*N as f64-0.5).clamp(0.0,(N-1) as f64-1e-9); let j=y as usize; f[j]+(y-j as f64)*(f[(j+1).min(N-1)]-f[j])-mx}).collect();
    let look=|x:f64|->f64 {let y=((1.0-x.clamp(-1.0,1.0))*0.5).sqrt()*T as f64; let i=(y as usize).min(T-1); let r=y-i as f64; tab[i]*(1.0-r)+tab[i+1]*r}; let look=&look;
    { let l1:f64=(0..N).map(|i| {let t=(i as f64+0.5)*PI/N as f64; f[i].exp()*(2.0*t).sin()*t.sin()/2.0}).sum::<f64>()/(0..N).map(|i| {let t=(i as f64+0.5)*PI/N as f64; f[i].exp()*t.sin()*t.sin()}).sum::<f64>(); if !u1() {eprintln!("kappa {:.3}",-1.5/l1.ln()-1.0/3.0);} }
    if a[1]=="gf" { let (n,th,cf,sk,seed)=(g(5) as usize,g(6) as usize,g(7) as usize,g(8) as usize,g(9) as u64); let cs=[0.2,0.25,0.3,0.35,0.4];
        let ts:Vec<f64>=cs.iter().map(|c| (c*n as f64).powi(2)/8.0).collect(); let ts=&ts;
        let out:Vec<Vec<Vec<f64>>>=std::thread::scope(|sc| {let hs:Vec<_>=(0..4u64).map(|c| sc.spawn(move || {let mut r=R(0x9E3779B97F4A7C15u64.wrapping_mul(seed*4+c+1)|1); let mut l=Lat::new(&vec![n;d]); let mut e=0.5; if c%2==0 {for s in 0..l.v {for m in 0..d {l.u[s][m]=rnd(&mut r,1.0);}}}
            for _ in 0..th {l.sweep(look,1.0,&mut e,true,&mut r,3);} let mut o=vec![];
            for _ in 0..cf { for _ in 0..sk {l.sweep(look,1.0,&mut e,false,&mut r,3);} let keep=l.u.clone(); let mut t=0.0; let mut row=vec![1.0-l.e_plaq()/4.0/((d*(d-1)/2) as f64)];
                for &x in ts { while t<x-1e-9 {let h=(HS.with(|q| q.get())*if t<0.5 {0.04f64} else if t<2.0 {0.08} else {0.15}).min(x-t); l.flow(h); t+=h;} row.push(t*t*l.e_plaq()); row.push(t*t*l.e_clov()); } l.u=keep; o.push(row); } o})).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect()});
        let nb=5; let col=|j:usize|->(f64,f64) {let mut x=vec![]; for ch in &out {let m=ch.len()/nb; for q in 0..nb {x.push(ch[q*m..(q+1)*m].iter().map(|r| r[j]).sum::<f64>()/m as f64);}} stat(&x)};
        let p=col(0); print!("gf d {d} beta {b} n {k} N {n}: plaq {:.5}({:.5})",p.0,p.1);
        for (i,c) in cs.iter().enumerate() { let tr=tree(n,d,ts[i]); let co=1.0/ts[i].powf(d as f64/2.0); // tree-level normalised: E/(E_tree) in units of the volume-independent t^-d/2
            let _=co; let (x,y)=(col(2*i+1),col(2*i+2)); let z=ts[i]*ts[i]; print!(" | c {c} t2E {:.5}({:.5}) gP {:.4}({:.4}) gC {:.4}({:.4})",x.0,x.1,x.0/z/tr.0,x.1/z/tr.0,y.0/z/tr.1,y.1/z/tr.1); } println!(); return; }
    let (l,t0,np,sw,seed)=(g(5) as usize,g(6),g(7) as usize,g(8) as usize,g(9) as u64); let x=std::sync::atomic::AtomicUsize::new(0); let o=std::sync::Mutex::new(vec![vec![0.0;np];8]); let (o2,x2)=(&o,&x);
    // Gauss-Legendre nodes on [t0,1]
    let mut gl=vec![]; for i in 0..np {let mut z=((i as f64+0.75)/(np as f64+0.5)*PI).cos(); let mut dp=0.0; for _ in 0..60 {let (mut p,mut q)=(1.0,0.0); for j in 0..np {let r=q;q=p;p=((2*j+1) as f64*z*q-j as f64*r)/(j+1) as f64;} dp=np as f64*(z*p-q)/(z*z-1.0); z-=p/dp;} gl.push((t0+(1.0-t0)*(z+1.0)/2.0,(1.0-t0)/((1.0-z*z)*dp*dp)));} let gl=&gl;
    std::thread::scope(|sc| {for _ in 0..4 {sc.spawn(move || loop {let i=x2.fetch_add(1,std::sync::atomic::Ordering::SeqCst); if i>=8*np {break;} let (c,j)=(i/np,i%np); let t=gl[j].0;
        let run=|n:Vec<usize>,sw:usize,sd:u64| {let mut r=R(0x9E3779B97F4A7C15u64.wrapping_mul(sd)|1); let mut l=Lat::new(&n); let mut e=0.5; let th=sw/5+50; let mut s=0.0; for q in 0..th+sw {l.sweep(look,t,&mut e,q<th,&mut r,1); if q>=th {s+=l.action(look);}} s/sw as f64};
        let mut n1=vec![2*l;d]; n1[0]=l; let sd=seed*100000+i as u64*2+1; let r=2.0*run(n1,2*sw,sd)-run(vec![2*l;d],sw,sd+1); o2.lock().unwrap()[c][j]=r;});}});
    let o=o.into_inner().unwrap(); let vals:Vec<f64>=o.iter().map(|r| (0..np).map(|j| gl[j].1*r[j]).sum()).collect(); let s=stat(&vals);
    print!("def d {d} beta {b} n {k} L {l} tmin {t0}: D - D(tmin) = {:.3} +- {:.3}  integrand:",s.0,s.1); for j in 0..np {let v:Vec<f64>=o.iter().map(|r| r[j]).collect(); let q=stat(&v); print!(" {:.3}:{:.1}({:.1})",gl[j].0,q.0,q.1);} println!();
}
