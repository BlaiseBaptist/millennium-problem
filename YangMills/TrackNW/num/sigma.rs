// Track NW. Monte Carlo of D(L) = 2 log Z(L x 2L) - log Z(2L x 2L) in the 2D O(3) model, weight exp(b sum s.s').
// dD/db = 2<A>_{L x 2L} - <A>_{2L x 2L}, A = sum of s.s'; integrated from 0 with 4-point Gauss-Legendre pieces.
// Update: heat bath, one overrelaxation every fourth sweep. Two threads. Build: rustc -O -C target-cpu=native sigma.rs ; usage: sigma sweeps seed
use std::thread;
struct R(u64,u64);
impl R{ fn n(&mut self)->f64{ let mut a=self.0; let b=self.1; self.0=b; a^=a<<23; a^=a>>17; a^=b^(b>>26); self.1=a; (a.wrapping_add(b)>>11) as f64/(1u64<<53) as f64 } }
fn dir(r:&mut R)->[f64;3]{ let z=2.0*r.n()-1.0; let p=6.283185307179586*r.n(); let q=(1.0-z*z).max(0.0).sqrt(); let (s,c)=p.sin_cos(); [q*c,q*s,z] }
fn run(b:f64,t:usize,s:usize,sw:usize,seed:u64)->(f64,f64){
    let v=t*s; let mut r=R(seed.wrapping_mul(0x9E3779B97F4A7C15)|1,seed^0xD1B54A32D192ED03); for _ in 0..50 {r.n();}
    let mut x:Vec<[f64;3]>=(0..v).map(|_|dir(&mut r)).collect();
    let nbs:Vec<[u32;4]>=(0..v).map(|i|{ let (a,c)=(i/s,i%s); [(((a+1)%t)*s+c) as u32,(((a+t-1)%t)*s+c) as u32,(a*s+(c+1)%s) as u32,(a*s+(c+s-1)%s) as u32] }).collect();
    let nbin=64; let per=sw/nbin; let therm=per.min(20000).max(300); let mut bins=vec![0.0f64;nbin];
    for it in 0..therm+per*nbin { let mut a=0.0;
        for i in 0..v { let n=&nbs[i]; let mut h=[0.0;3]; for &j in n { if j as usize==i {continue} let y=&x[j as usize]; for c in 0..3 {h[c]+=y[c];} }
            let hh=(h[0]*h[0]+h[1]*h[1]+h[2]*h[2]).sqrt(); let k=b*hh; if k<1e-9 {x[i]=dir(&mut r); continue}
            let u=r.n(); let z=(1.0+(u+(1.0-u)*(-2.0*k).exp()).ln()/k).max(-1.0); let d=dir(&mut r); let e=[h[0]/hh,h[1]/hh,h[2]/hh];
            let p=d[0]*e[0]+d[1]*e[1]+d[2]*e[2]; let q=((1.0-z*z).max(0.0)/(1.0-p*p).max(1e-300)).sqrt(); for c in 0..3 {x[i][c]=z*e[c]+q*(d[c]-p*e[c]);} }
        if it%4==3 { for i in 0..v { let n=&nbs[i]; let mut h=[0.0;3]; for &j in n { if j as usize==i {continue} let y=&x[j as usize]; for c in 0..3 {h[c]+=y[c];} } let hh=h[0]*h[0]+h[1]*h[1]+h[2]*h[2]; if hh>1e-12 { let q=2.0*(h[0]*x[i][0]+h[1]*x[i][1]+h[2]*x[i][2])/hh; for c in 0..3 {x[i][c]=q*h[c]-x[i][c];} } } }
        if it>=therm { for i in 0..v { let (y,z)=(&x[nbs[i][0] as usize],&x[nbs[i][2] as usize]); for c in 0..3 {a+=x[i][c]*(y[c]+z[c]);} } bins[(it-therm)/per]+=a; } }
    for z in bins.iter_mut(){*z/=per as f64;} let m=bins.iter().sum::<f64>()/nbin as f64; (m,(bins.iter().map(|z|(z-m).powi(2)).sum::<f64>()/(nbin*(nbin-1)) as f64).sqrt()) }
fn main(){ let a:Vec<String>=std::env::args().collect(); let sw:usize=a[1].parse().unwrap(); let sd:u64=a[2].parse().unwrap();
    let gx=[-0.8611363115940526,-0.3399810435848563,0.3399810435848563,0.8611363115940526]; let gw=[0.3478548451374538,0.6521451548625461,0.6521451548625461,0.3478548451374538];
    // check: width 1 is a ring (self-bonds do not act; each adds 1 to A). There <s.s'> = coth b - 1/b up to (coth b - 1/b)^63
    let (m,e)=run(1.3,64,1,sw/4,sd+7); let c=1.3f64.cosh()/1.3f64.sinh()-1.0/1.3; println!("check 64 x 1 ring, b=1.3: <s.s'> = {:.5}({:.5}), exact {:.5}",(m-64.0)/64.0,e/64.0,c);
    let ed=[0.0,0.7,1.1,1.3,1.5,1.7]; let ls=[2usize,4,8,16]; let mut out=vec![];
    for &l in &ls { let mut acc=(0.0,0.0); let mut row=vec![]; for w in 0..ed.len()-1 { for g in 0..4 { let hw=0.5*(ed[w+1]-ed[w]); let b=ed[w]+hw*(1.0+gx[g]);
            let s1=sd*1000+(l*20+w*4+g) as u64; let h=thread::spawn(move|| run(b,l,2*l,2*sw,s1)); let (m2,e2)=run(b,2*l,2*l,sw,s1+500); let (m1,e1)=h.join().unwrap();
            acc.0+=hw*gw[g]*(2.0*m1-m2); acc.1+=(hw*gw[g]).powi(2)*(4.0*e1*e1+e2*e2); }
            row.push((acc.0,(acc.1 as f64).sqrt())); } println!("L {l}: {}",row.iter().zip(&ed[1..]).map(|(r,b)|format!("b={b}: {:.4}({:.4})",r.0,r.1)).collect::<Vec<_>>().join("  ")); out.push(row); }
    for w in 0..ed.len()-1 { for k in 0..2 { let (x,y,z)=(out[k][w],out[k+1][w],out[k+2][w]); let r=x.0*z.0/(y.0*y.0); let e=((z.0*x.1).powi(2)+(x.0*z.1).powi(2)+(2.0*r*y.0*y.1).powi(2)).sqrt()/(y.0*y.0);
        println!("b {} triple ({},{},{}): ratio {:.4} +- {:.4}",ed[w+1],ls[k],2*ls[k],4*ls[k],r,e); } } }
