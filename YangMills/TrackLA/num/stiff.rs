// O(3) spins with a four-derivative action in 4D: stiffness and magnetization.
use std::env; type V=[f64;3];
fn dot(a:V,b:V)->f64{a[0]*b[0]+a[1]*b[1]+a[2]*b[2]}
fn cr(a:V,b:V)->V{[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]}
fn ad(a:&mut V,b:V,c:f64){for i in 0..3{a[i]+=c*b[i]}}
struct R(u64); impl R{fn u(&mut self)->f64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;((self.0.wrapping_mul(0x2545F4914F6CDD1D)>>11) as f64+0.5)/9007199254740992.0}
 fn s(&mut self)->V{let z=2.0*self.u()-1.0;let p=6.283185307179586*self.u();let r=(1.0-z*z).sqrt();[r*p.cos(),r*p.sin(),z]}}
struct M{n:usize,nb:Vec<[u32;8]>,s:Vec<V>,b:f64,j:f64} // nb: +mu = 2mu, -mu = 2mu+1
impl M{
 fn new(l:usize,b:f64,j:f64,r:&mut R,hot:bool)->M{let n=l.pow(4);let mut nb=vec![[0u32;8];n];
  for x in 0..n{let mut st=1;for m in 0..4{let c=(x/st)%l;nb[x][2*m]=(x-c*st+(c+1)%l*st) as u32;nb[x][2*m+1]=(x-c*st+(c+l-1)%l*st) as u32;st*=l}}
  let s=(0..n).map(|_|if hot{r.s()}else{[0.,0.,1.]}).collect();M{n,nb,s,b,j}}
 fn lap(&self,x:usize)->V{let mut d=[0.;3];for &y in &self.nb[x]{ad(&mut d,self.s[y as usize],1.)}ad(&mut d,self.s[x],-8.);d}
 fn field(&self,x:usize)->V{ // weight exp(s_x . h)
  let sx=self.s[x];let mut n1=[0.;3];let mut n2=[0.;3];
  for &y in &self.nb[x]{let y=y as usize;ad(&mut n1,self.s[y],1.);for &z in &self.nb[y]{ad(&mut n2,self.s[z as usize],1.)}}
  ad(&mut n2,sx,-8.);let mut h=[0.;3];ad(&mut h,n1,16.*self.b+self.j);ad(&mut h,n2,-self.b);h}
 fn sweep(&mut self,r:&mut R,or:bool){for x in 0..self.n{let h=self.field(x);let k=dot(h,h).sqrt();if k<1e-12{self.s[x]=r.s();continue}
  let e=[h[0]/k,h[1]/k,h[2]/k];
  if or{let c=2.*dot(e,self.s[x]);let mut t=[0.;3];ad(&mut t,e,c);ad(&mut t,self.s[x],-1.);let q=dot(t,t).sqrt();self.s[x]=[t[0]/q,t[1]/q,t[2]/q]}
  else{let u=r.u();let z=(1.+(u+(1.-u)*(-2.*k).exp()).ln()/k).max(-1.);let mut v=r.s();let c=dot(v,e);ad(&mut v,e,-c);let q=dot(v,v).sqrt();let w=(1.-z*z).max(0.).sqrt()/q;
   self.s[x]=[z*e[0]+w*v[0],z*e[1]+w*v[1],z*e[2]+w*v[2]]}}}
 // twisted action, axis z, direction m
 fn act(&self,q:f64,m:usize)->f64{let rot=|v:V,t:f64|[t.cos()*v[0]-t.sin()*v[1],t.sin()*v[0]+t.cos()*v[1],v[2]];let mut a=0.;
  for x in 0..self.n{let mut d=[0.;3];for k in 0..8{let t=if k==2*m{q}else if k==2*m+1{-q}else{0.};let w=rot(self.s[self.nb[x][k] as usize],t);ad(&mut d,w,1.);if k%2==0{a-=self.j*dot(self.s[x],w)}}
   ad(&mut d,self.s[x],-8.);a+=0.5*self.b*dot(d,d)}a}
 fn meas(&self)->(f64,f64,f64,[V;4],[f64;4]){let mut s2=0.;let mut g=[[0.;3];4];let mut mg=[0.;3];let mut zz=[0.;4];
  for x in 0..self.n{let l=self.lap(x);ad(&mut mg,self.s[x],1.);
   for m in 0..4{let p=self.s[self.nb[x][2*m] as usize];let q=self.s[self.nb[x][2*m+1] as usize];let d=[p[0]-q[0],p[1]-q[1],p[2]-q[2]];let c=[p[0]+q[0],p[1]+q[1],p[2]+q[2]];
    s2+=self.b/3.*(2.*dot(d,d)-2.*dot(l,c))+self.j*2./3.*dot(self.s[x],p);
    let pr=|a:V,b:V|a[0]*b[0]+a[1]*b[1];zz[m]+=self.b*(pr(d,d)-pr(l,c))+self.j*pr(self.s[x],p);
    ad(&mut g[m],cr(d,l),self.b);ad(&mut g[m],cr(p,self.s[x]),-self.j)}}
  let n=self.n as f64;let g2:f64=g.iter().map(|v|dot(*v,*v)).sum::<f64>()/12.;(s2/4./n,g2/n,dot(mg,mg)/n/n,g,zz)}}
fn y0(l:usize)->f64{let w=6.283185307179586/l as f64;let mut t=0.;for x in 1..l.pow(4){let p:Vec<f64>=(0..4).map(|m|w*((x/l.pow(m))%l) as f64).collect();let e:f64=p.iter().map(|p|2.-2.*p.cos()).sum();t+=(4.*p[0].sin().powi(2)+2.*p[0].cos()*e)/e/e}t/l.pow(4) as f64*2./3.}
fn main(){let a:Vec<String>=env::args().collect();
 if a[1]=="check"{let mut r=R(12345);let mut m=M::new(4,1.3,-0.4,&mut r,true);for _ in 0..3{m.sweep(&mut r,false)}
  let(_,_,_,g,zz)=m.meas();for d in 0..4{let e=1e-4;let(p,z,q)=(m.act(e,d),m.act(0.,d),m.act(-e,d));println!("dir {d}: S' {:.6} fd {:.6}   S'' {:.4} fd {:.4}",g[d][2],(p-q)/2./e,zz[d],(p+q-2.*z)/e/e)}
  let x=37;let h=m.field(x);let o=m.s[x];let a0=m.act(0.,0);let nw=r.s();m.s[x]=nw;println!("field: dS {:.6} -h.ds {:.6}",m.act(0.,0)-a0,-(dot(h,nw)-dot(h,o)));for l in [4,6,8,12,16]{println!("Y0({l}) = {:.4}",y0(l))}return}
 // args: L beta J sweeps
 let l:usize=a[1].parse().unwrap();let b:f64=a[2].parse().unwrap();let j:f64=a[3].parse().unwrap();let ns:usize=a[4].parse().unwrap();
 let mut r=R(0x9E3779B97F4A7C15^((l as u64)<<32)^((b*1000.) as u64)<<8^((j*1000.) as i64 as u64));let mut m=M::new(l,b,j,&mut r,a.len()>5);
 for k in 0..ns/4{m.sweep(&mut r,k%4!=0)}
 let nb=20;let mut bl=vec![[0f64;4];nb];let per=ns/nb;
 for k in 0..per*nb{m.sweep(&mut r,k%4!=0);let(s2,g2,mm,..)=m.meas();let c=&mut bl[k/per];c[0]+=(s2-g2)/per as f64;c[1]+=s2/per as f64;c[2]+=g2/per as f64;c[3]+=mm/per as f64}
 let st=|i:usize|{let v:Vec<f64>=bl.iter().map(|c|c[i]).collect();let mu=v.iter().sum::<f64>()/nb as f64;(mu,(v.iter().map(|x|(x-mu).powi(2)).sum::<f64>()/(nb*(nb-1)) as f64).sqrt())};
 let(y,ey)=st(0);let(s,es)=st(1);let(g,_)=st(2);let(q,eq)=st(3);
 println!("L={l:2} beta={b} J={j:5} Y={y:.4}({ey:.4}) Y0={:.4} contact={s:.4}({es:.4}) cancel={g:.4} m2={q:.4}({eq:.4})",y0(l))}
