use std::thread;
struct R(u64);
impl R { fn n(&mut self)->f64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17;
  ((self.0.wrapping_mul(0x2545F4914F6CDD1D))>>11) as f64/(1u64<<53) as f64 } }
fn gl(n:usize)->(Vec<f64>,Vec<f64>){ let mut x=vec![0.;n];let mut w=vec![0.;n];
  for i in 0..n{ let mut z=(std::f64::consts::PI*(i as f64+0.75)/(n as f64+0.5)).cos(); let mut d=0.;
    for _ in 0..100{ let(mut a,mut b)=(1.,0.); for j in 0..n{let c=b;b=a;a=((2*j+1) as f64*z*b-j as f64*c)/(j+1) as f64;}
      d=n as f64*(z*a-b)/(z*z-1.); z-=a/d;} x[i]=z; w[i]=2./((1.-z*z)*d*d);} (x,w)}
fn top(k:f64,odd:bool)->f64{ let(x,w)=gl(48); let mut v:Vec<f64>=x.iter().map(|&t| if odd{t}else{1.}).collect(); let mut l=0.;
  for _ in 0..400{ let u:Vec<f64>=x.iter().map(|&a| (0..48).map(|j|{let e=k*a*x[j]; 0.5*w[j]*v[j]*if odd{e.sinh()}else{e.cosh()}}).sum()).collect();
    l=u.iter().fold(0f64,|m,t|m.max(t.abs())); v=u.iter().map(|t|t/l).collect(); } l}
// returns mean and error of chi/L^2
fn mc(l:usize,kap:f64,bg:bool,seed:u64,sw:usize)->(f64,f64){ let v=l*l*l*l; let mut r=R(seed*7919+12345); for _ in 0..50{r.n();}
  let st=[1,l,l*l,l*l*l];
  let up=|s:usize,m:usize|{let c=s/st[m]%l; if c+1==l{s+st[m]-l*st[m]}else{s+st[m]}};
  let dn=|s:usize,m:usize|{let c=s/st[m]%l; if c==0{s+l*st[m]-st[m]}else{s-st[m]}};
  let tab:Vec<[usize;8]>=(0..v).map(|s|{let mut t=[0;8];for m in 0..4{t[m]=up(s,m);t[m+4]=dn(s,m);}t}).collect();
  let th:Vec<[(f64,f64);4]>=(0..v).map(|_|{let mut t=[(1.,0.);4]; if bg{for m in 0..4{let a=r.n()*std::f64::consts::TAU;t[m]=(a.cos(),a.sin());}}t}).collect();
  let mut f=vec![[0f64,0.,1.];v]; let nb=20; let mut bins=vec![0.;nb]; let th0=sw/5;
  for t in 0..sw+th0{ for k in 0..3{ for s in 0..v{ let mut h=[0f64;3];
        for m in 0..4{ let p=f[tab[s][m]]; let(c,q)=th[s][m]; h[0]+=c*p[0]-q*p[1]; h[1]+=q*p[0]+c*p[1]; h[2]+=p[2];
          let j=tab[s][m+4]; let p=f[j]; let(c,q)=th[j][m]; h[0]+=c*p[0]+q*p[1]; h[1]+= -q*p[0]+c*p[1]; h[2]+=p[2]; }
        let n=(h[0]*h[0]+h[1]*h[1]+h[2]*h[2]).sqrt().max(1e-12); let e=[h[0]/n,h[1]/n,h[2]/n];
        if k>0 { let d=2.*(e[0]*f[s][0]+e[1]*f[s][1]+e[2]*f[s][2]); for i in 0..3{f[s][i]=d*e[i]-f[s][i];} }
        else { let b=kap*n; let u=r.n(); let c=(1.+(u+(1.-u)*(-2.*b).exp()).ln()/b).max(-1.); let q=(1.-c*c).max(0.).sqrt(); let a=r.n()*std::f64::consts::TAU;
          let g=if e[2].abs()<0.9{[0.,0.,1.]}else{[1.,0.,0.]}; let mut x=[e[1]*g[2]-e[2]*g[1],e[2]*g[0]-e[0]*g[2],e[0]*g[1]-e[1]*g[0]];
          let xn=(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]).sqrt(); for i in 0..3{x[i]/=xn;}
          let y=[e[1]*x[2]-e[2]*x[1],e[2]*x[0]-e[0]*x[2],e[0]*x[1]-e[1]*x[0]];
          for i in 0..3{f[s][i]=c*e[i]+q*(a.cos()*x[i]+a.sin()*y[i]);} } } }
    if t>=th0{ let mut m=[0f64;3]; for p in &f{for i in 0..3{m[i]+=p[i];}}
      let q=if bg{m[2]*m[2]}else{m[0]*m[0]+m[1]*m[1]+m[2]*m[2]}; bins[(t-th0)*nb/sw]+=q/v as f64/(l*l) as f64/(sw/nb) as f64; } }
  let a=bins.iter().sum::<f64>()/nb as f64; let e=(bins.iter().map(|b|(b-a)*(b-a)).sum::<f64>()/(nb*(nb-1)) as f64).sqrt(); (a,e)}
fn main(){
  println!("P1 chain: K, flat rate, background rate, difference, ratio of correlation lengths");
  for k in [0.2,0.5,1.,2.,4.,8.]{ let a=1./f64::tanh(k)-1./k; let b=top(k,true)/top(k,false); println!("{k:5} {a:.8} {b:.8} {:+.2e} {:.4}",b-a,a.ln()/b.ln()); }
  println!("P2: kappa | flat chi/L^2 L=4, L=8, R | background L=4, L=8, R (4 backgrounds; error includes spread)");
  let ks=[0.40,0.41,0.42,0.43,0.44,0.45,0.46]; let hs:Vec<_>=(0..4).map(|w| thread::spawn(move||{ let mut o=vec![];
    for (i,&k) in ks.iter().enumerate(){ if i%4!=w{continue}
      let f4=mc(4,k,false,1+i as u64,40000); let f8=mc(8,k,false,101+i as u64,8000);
      let g=|l:usize,sw:usize|{let x:Vec<(f64,f64)>=(0..4).map(|j|mc(l,k,true,(1000*l+10*i+j) as u64,sw)).collect(); let a=x.iter().map(|p|p.0).sum::<f64>()/4.;
        let sp=(x.iter().map(|p|(p.0-a).powi(2)).sum::<f64>()/12.).sqrt(); let st=(x.iter().map(|p|p.1*p.1).sum::<f64>()).sqrt()/4.; (a,sp.max(st))};
      let b4=g(4,20000); let b8=g(8,3000); let q=|a:(f64,f64),b:(f64,f64)|{let r=b.0/a.0;(r,r*((a.1/a.0).powi(2)+(b.1/b.0).powi(2)).sqrt())};
      let(rf,rb)=(q(f4,f8),q(b4,b8));
      o.push((i,format!("{k:.2} | {:.4}({:.4}) {:.4}({:.4}) R={:.3}({:.3}) | {:.4}({:.4}) {:.4}({:.4}) R={:.3}({:.3})",f4.0,f4.1,f8.0,f8.1,rf.0,rf.1,b4.0,b4.1,b8.0,b8.1,rb.0,rb.1))); } o})).collect();
  let mut o:Vec<(usize,String)>=hs.into_iter().flat_map(|h|h.join().unwrap()).collect(); o.sort(); for (_,s) in o{println!("{s}");}
  // P3: walks on Z^4: (1/2) sum_{l>=4} p_l / l * exp(mu l b), p_l return probability
  println!("P3: strength per site of one massless Gaussian adjoint scalar (3 colours), loops of length >= 4b");
  let n=32; let c:Vec<f64>=(0..n).map(|i|(std::f64::consts::TAU*(i as f64+0.5)/n as f64).cos()).collect();
  let mut hist=vec![0f64;0]; for i in 0..n{for j in 0..n{for k in 0..n{for m in 0..n{hist.push((c[i]+c[j]+c[k]+c[m])/4.);}}}}
  let s0:f64=hist.iter().map(|x| -0.5*(1.-x).ln()-0.25*x*x).sum::<f64>()/hist.len() as f64*3.;
  for b in [1,2,4,8]{ println!("mu=0  b={b}: {:.3e}",s0/(b as f64).powi(4)); }
  println!("shortest loops only, with weight: 3*p4/8*exp(4 b mu)/b^4, p4=168/4096");
  for mu in [0.1,0.3,1.0]{ let m=(1..200).map(|b|3.*168./4096./8.*(4.*b as f64*mu).exp()/(b as f64).powi(4)).fold(f64::MAX,f64::min); println!("mu={mu}: least over b {m:.2e}, over mu^4: {:.2}",m/mu.powi(4)); }
}
