// Track I numerics (evidence only): dF/dbeta = <A>_{2L x S} - 2 <A>_{L x S}, A = sum_p (1 - tr U_p/2),
// on tiny 4D boxes, for SU(2) and finite subgroups of it, by Metropolis with batch errors.
// rustc -O defect_mc.rs -o /tmp/defect_mc && /tmp/defect_mc <seconds per point> [n0,n1,n2,n3 group beta,beta,...]
use std::{env, thread, time::{Duration, Instant}};
type Q = [f64; 4];
fn mul(a: Q, b: Q) -> Q {
    [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
     a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]]
}
fn inv(a: Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
struct R(u64);
impl R {
    fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z>>30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z>>27)).wrapping_mul(0x94D049BB133111EB); z ^ (z>>31) }
    fn u(&mut self) -> f64 { (self.n() >> 11) as f64 / (1u64<<53) as f64 }
}
struct Box4 { p: Vec<[usize;4]>, at: Vec<Vec<usize>> }
fn lattice(n: [usize;4]) -> Box4 {
    let v: usize = n.iter().product();
    let sh = |x: usize, m: usize| { let mut c=[0;4]; let mut y=x; for i in 0..4 { c[i]=y%n[i]; y/=n[i]; }
        c[m]=(c[m]+1)%n[m]; c[0]+n[0]*(c[1]+n[1]*(c[2]+n[2]*c[3])) };
    let mut p=vec![]; let mut at=vec![vec![];4*v];
    for x in 0..v { for m in 0..4 { for k in m+1..4 {
        let l=[4*x+m, 4*sh(x,m)+k, 4*sh(x,k)+m, 4*x+k];
        for &e in &l { if !at[e].contains(&p.len()) { at[e].push(p.len()); } }
        p.push(l);
    }}}
    Box4 { p, at }
}
fn pl(u: &[Q], l: &[usize;4]) -> f64 { 1.0 - mul(mul(u[l[0]],u[l[1]]), inv(mul(u[l[3]],u[l[2]])))[0] }
fn group(name: &str) -> Vec<Q> {
    let mut g: Vec<Q> = vec![];
    if name=="Z2" { return vec![[1.,0.,0.,0.],[-1.,0.,0.,0.]]; }
    if name=="Q8" || name=="2T" { for i in 0..4 { for s in [1.,-1.] { let mut q=[0.;4]; q[i]=s; g.push(q); } } }
    if name=="2T" { for b in 0..16 { let f=|i:usize| if b>>i&1==1 {0.5} else {-0.5}; g.push([f(0),f(1),f(2),f(3)]); } }
    g
}
fn run(b: &Box4, beta: f64, g: &[Q], secs: f64, seed: u64) -> (f64,f64) {
    let mut r=R(seed); let mut u=vec![[1.,0.,0.,0.];b.at.len()]; let mut eps=1.0f64;
    let t0=Instant::now(); let lim=Duration::from_secs_f64(secs); let mut therm=true;
    let mut bat: Vec<f64>=vec![];
    while t0.elapsed()<lim || bat.len()<10 {
        let mut s=0.0; let mut acc=0; let mut tot=0;
        for _ in 0..200 {
            for l in 0..u.len() { let old=u[l]; let e0: f64=b.at[l].iter().map(|&p| pl(&u,&b.p[p])).sum();
                u[l]= if g.is_empty() { let mut q=[1.0, eps*(2.*r.u()-1.), eps*(2.*r.u()-1.), eps*(2.*r.u()-1.)];
                        let n=q.iter().map(|x|x*x).sum::<f64>().sqrt(); for x in q.iter_mut(){*x/=n;} mul(q,old) }
                    else { g[(r.n()>>8) as usize % g.len()] };
                let e1: f64=b.at[l].iter().map(|&p| pl(&u,&b.p[p])).sum();
                tot+=1; if r.u()< (-beta*(e1-e0)).exp() { acc+=1 } else { u[l]=old } }
            if g.is_empty() && r.u()<0.5 { let l=(r.n()>>8) as usize%u.len(); for x in u[l].iter_mut(){*x=-*x;}
                let l2=l; let e1: f64=b.at[l2].iter().map(|&p| pl(&u,&b.p[p])).sum(); for x in u[l].iter_mut(){*x=-*x;}
                let e0: f64=b.at[l].iter().map(|&p| pl(&u,&b.p[p])).sum();
                if r.u()<(-beta*(e1-e0)).exp() { for x in u[l].iter_mut(){*x=-*x;} } }
            s+=b.p.iter().map(|p| pl(&u,p)).sum::<f64>();
        }
        if therm { let a=acc as f64/tot as f64; eps=(eps*(0.5+a)).clamp(0.02,3.0); if t0.elapsed()>lim.mul_f64(0.15) { therm=false } }
        else { bat.push(s/200.) }
    }
    let n=(bat.len()/10).max(1); let bl: Vec<f64>=bat.chunks_exact(n).map(|c| c.iter().sum::<f64>()/n as f64).collect();
    let k=bl.len() as f64; let m=bl.iter().sum::<f64>()/k;
    (m,(bl.iter().map(|x|(x-m)*(x-m)).sum::<f64>()/k/(k-1.)).sqrt())
}
fn main() {
    let secs: f64=env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(1.0);
    if let (Some(n),Some(g),Some(bs))=(env::args().nth(2),env::args().nth(3),env::args().nth(4)) {
        let n: Vec<usize>=n.split(',').map(|x| x.parse().unwrap()).collect(); let n=[n[0],n[1],n[2],n[3]];
        let mut m=n; m[0]*=2; let (a,c,gs)=(&lattice(n),&lattice(m),&group(&g));
        thread::scope(|s| { for b in bs.split(',') { let b: f64=b.parse().unwrap(); let g=&g; s.spawn(move || {
            let x=run(a,b,gs,secs,101); let y=run(c,b,gs,secs,203);
            println!("{:?}->{:?} {} b={} {:.4}({:.4})",n,m,g,b,y.0-2.*x.0,(y.1*y.1+4.*x.1*x.1).sqrt()); }); } });
        return;
    }
    let betas=[0.5,1.0,1.5,2.0,3.0,4.0,6.0,9.0,14.0];
    for (n,l) in [([1,1,1,1],1),([1,2,1,1],1),([1,2,2,2],1),([2,4,1,1],2)] {
        let _=l; let mut m=n; m[0]*=2; let (a,c)=(lattice(n),lattice(m));
        for g in ["SU2","Z2","Q8","2T"] {
            let gs=group(g); print!("{:?}->{:?} {:4}",n,m,g);
            for ch in betas.chunks(3) { let v: Vec<_>=thread::scope(|s| { let h: Vec<_>=ch.iter().map(|&b| {
                let (a,c,gs)=(&a,&c,&gs); s.spawn(move || { let x=run(a,b,gs,secs,7); let y=run(c,b,gs,secs,11);
                    (b,y.0-2.*x.0,(y.1*y.1+4.*x.1*x.1).sqrt()) }) }).collect(); h.into_iter().map(|h|h.join().unwrap()).collect() });
                for (b,d,e) in v { print!(" | b={} {:.4}({:.4})",b,d,e); } }
            println!();
        }
    }
}
