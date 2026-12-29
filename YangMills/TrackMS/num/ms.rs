// Track MS, parts 1 and 2. Criteria: plan.txt.  rustc -O ms.rs && ./ms ../../TrackSB/num/features.csv ../../TrackRS/num/rows.txt > ms.txt
use std::collections::BTreeMap as M;
type V=(f64,f64);
#[derive(Clone)]struct Row{x:M<String,V>}
type Tab=M<(String,i64),M<usize,Row>>;
fn read(p:&str)->Tab{let s=std::fs::read_to_string(p).unwrap();let mut l=s.lines();let h:Vec<&str>=l.next().unwrap().split(',').collect();let mut t=Tab::new();
 for r in l{let c:Vec<&str>=r.split(',').collect();let mut x=M::new();let mut i=4;while i+1<h.len(){let(a,b)=(c[i].parse::<f64>().unwrap_or(f64::NAN),c[i+1].parse::<f64>().unwrap_or(f64::NAN));if a.is_finite()&&b.is_finite(){x.insert(h[i].to_string(),(a,b));}i+=2;}
  t.entry((c[0].into(),(c[1].parse::<f64>().unwrap()*1000.0).round() as i64)).or_default().insert(c[2].parse().unwrap(),Row{x});}t}
fn get(t:&Tab,k:&(String,i64),s:usize,q:&str)->Option<V>{t.get(k)?.get(&s)?.x.get(q).copied()}
const UEND:f64=12.2;
// cut second difference of p: m = min-cut(d1) - d0, i.e. p2 - min(2p1-p0, pend)
fn con(p:[V;3],pend:f64)->V{let r=2.0*p[1].0-p[0].0;if r<pend{(p[2].0-r,(p[2].1.powi(2)+4.0*p[1].1.powi(2)+p[0].1.powi(2)).sqrt())}else{(p[2].0-pend,p[2].1)}}
fn verdict(m:V)->&'static str{let z=m.0/m.1;if z>2.0{"HOLDS (power)"}else if z> -2.0{"holds/undecided"}else{"BROKEN"}}
fn neg(v:V)->V{(-v.0,v.1)} fn lg(v:V)->V{(v.0.max(1e-9).ln(),v.1/v.0.max(1e-9))}
fn terp(c:&[(f64,V)],x:f64)->V{let n=c.len();let mut i=0;while i+2<n&&x>c[i+1].0{i+=1}let f=((x-c[i].0)/(c[i+1].0-c[i].0)).clamp(-0.05,1.0);(c[i].1.0*(1.0-f)+c[i+1].1.0*f,c[i].1.1.max(c[i+1].1.1))}
fn kind(k:&(String,i64))->i8{ // 1 train, 2 held out, -1 control, 0 not used
 let(t,b)=(k.0.as_str(),k.1);match t{"su2"=>match b{2300|2500|2700|3000=>1,2400|2600|2800=>2,_=>0},"hk"=>2,"u1"|"u1^3"|"higgs"=>-1,_ if t.starts_with("hig")=>{let h:f64=t[3..].parse().unwrap();if h<0.67{2}else{-1}},_=>0}}
struct Seq{name:String,k:i8,s:usize,p:[V;3],ended:bool}
#[derive(Clone,Copy)]enum Q{One(usize,f64),Two(usize,usize,f64,f64)}
const NQ:[&str;8]=["u2","u3","u4","X","Y","L","B","D"];
fn coord(v:V,l:f64)->V{let x=v.0.max(1e-6);if l==0.0{(x.ln(),v.1/x)}else{((x.powf(l)-1.0)/l,v.1*x.powf(l-1.0))}}
fn val(t:&Tab,k:&(String,i64),s:usize,q:Q)->Option<V>{match q{Q::One(i,l)=>Some(coord(get(t,k,s,NQ[i])?,l)),Q::Two(i,j,a,b)=>{let(x,y)=(coord(get(t,k,s,NQ[i])?,0.0),coord(get(t,k,s,NQ[j])?,0.0));Some((a*x.0+b*y.0,((a*x.1).powi(2)+(b*y.1).powi(2)).sqrt()))}}}
fn qn(q:Q)->String{match q{Q::One(i,l)=>format!("{}^({l})",NQ[i]),Q::Two(i,j,a,b)=>format!("{a:+}log {} {b:+}log {}",NQ[i],NQ[j])}}
fn seqs(t:&Tab,q:Q)->(Vec<Seq>,usize){let mut o=vec![];let mut miss=0;for(k,m)in t{let kd=kind(k);if kd==0{continue}for s in [8usize,16]{if!m.contains_key(&(4*s)){continue}let v:Vec<Option<V>>=(0..3).map(|i|val(t,k,s<<i,q)).collect();if v.iter().any(|x|x.is_none()){if kd<0{miss+=1}continue}
  let u=get(t,k,2*s,"u3").unwrap().0;o.push(Seq{name:format!("{} {}",k.0,k.1 as f64/1000.0),k:kd,s,p:[v[0].unwrap(),v[1].unwrap(),v[2].unwrap()],ended:kd>0&&u>=UEND});}}(o,miss)}
#[derive(Clone,Copy)]enum R{A(f64),C(f64)}
// returns None if dropped, else (passes good, bounded, stops all controls, list of where)
fn test(sq:&[Seq],lab:&[i8],pend0:f64,r:R)->Option<(bool,bool,bool,Vec<String>)>{
 let tr:Vec<&Seq>=sq.iter().zip(lab).filter(|(s,l)|**l==1&&!s.ended).map(|x|x.0).collect();if tr.is_empty(){return None}
 let sg=if tr.iter().all(|s|s.p[1].0>s.p[0].0){1.0}else if tr.iter().all(|s|s.p[1].0<s.p[0].0){-1.0}else{return None};let pend=sg*pend0;
 let g=|s:&Seq|{let p:Vec<V>=s.p.iter().map(|v|(sg*v.0,v.1)).collect();(p[0],p[1],p[2])};
 let(dmin,c)=match r{R::A(_)=>(0.5*tr.iter().map(|s|{let p=g(s);p.1.0-p.0.0}).fold(f64::MAX,f64::min),0.0),
  R::C(e)=>{let v:Vec<f64>=tr.iter().map(|s|{let p=g(s);p.1.0-p.0.0-e*p.0.0}).collect();let(a,b)=(v.iter().cloned().fold(f64::MAX,f64::min),v.iter().cloned().fold(f64::MIN,f64::max));(0.0,a-0.1*(b-a))}};
 // (hyp value, conclusion value) >0 means true
 let hc=|s:&Seq|->(V,V){let(a,b,d)=g(s);let e2=|x:f64,y:f64,z:f64|(x*x+y*y+z*z).sqrt();match r{
  R::A(rho)=>{let h=(b.0-a.0-dmin,e2(a.1,b.1,0.0));let t=b.0+rho*(b.0-a.0);let cc=if t<pend{(d.0-t,e2(d.1,(1.0+rho)*b.1,rho*a.1))}else{(d.0-pend,d.1)};(h,cc)}
  R::C(e)=>{let h=(b.0-a.0-c-e*a.0,e2(b.1,(1.0+e)*a.1,0.0));let x=(d.0-b.0-c-e*b.0,e2(d.1,(1.0+e)*b.1,0.0));let y=(d.0-pend,d.1);(h,if x.0/x.1.max(1e-12)>y.0/y.1.max(1e-12){x}else{y})}}};
 let mut good=true;let mut bnd=true;let mut stop=true;let mut wh=vec![];let mut ct:M<String,bool>=M::new();
 for(s,l)in sq.iter().zip(lab){let(h,k)=hc(s);if*l>0{if s.ended{continue}if matches!(r,R::C(_))&&h.0< -2.0*h.1{good=false}if h.0>0.0&&k.0< -2.0*k.1{good=false}
   if*l==1{let p=g(s);match r{R::A(rho)=>if rho<1.0&&(p.1.0-p.0.0)/(1.0-rho)<pend-p.0.0{bnd=false},R::C(e)=>if s.s==8&&(c+e*p.0.0<=0.0||c+e*pend<=0.0){bnd=false}}}}
  else{let e=ct.entry(s.name.clone()).or_insert(false);if h.0< -2.0*h.1{*e=true;wh.push(format!("{} start@{}",s.name,s.s))}else if k.0< -2.0*k.1{*e=true;wh.push(format!("{} step@{}",s.name,2*s.s))}}}
 if ct.is_empty()||ct.values().any(|x|!x){stop=false}
 wh.extend(ct.iter().filter(|x|!x.1).map(|x|format!("{} NOT STOPPED",x.0)));Some((good,bnd,stop,wh))}
fn main(){let a:Vec<String>=std::env::args().collect();let t=read(&a[1]);
 println!("== PART 1. m = p(4S) - min(2p(2S)-p(S), p_end); negative = concavity broken\n-- (a) p = -D and p = -log D raw, S,2S,4S = 8,16,32 (and 16,32,64); p = +log u3");
 for(k,m)in &t{for s in [8usize,16]{if!m.contains_key(&(4*s)){continue}let u:Vec<Option<V>>=(0..3).map(|i|get(&t,k,s<<i,"u3")).collect();let d:Vec<Option<V>>=(0..3).map(|i|get(&t,k,s<<i,"D")).collect();
  let mut l=format!("{:8}{:5} S={s:2}",k.0,k.1 as f64/1000.0);if let(Some(x),Some(y),Some(z))=(u[0],u[1],u[2]){if kind(k)>0&&y.0>=UEND{l+=" ended"}else{let c=con([lg(x),lg(y),lg(z)],UEND.ln());l+=&format!(" | u3: d0 {:+.3} m {:+.3}({:.3}) {}",(y.0/x.0).ln(),c.0,c.1,verdict(c));}}
  if let(Some(x),Some(y),Some(z))=(d[0],d[1],d[2]){if y.0>0.1{let c=con([neg(x),neg(y),neg(z)],-0.05);let e=con([neg(lg(x)),neg(lg(y)),neg(lg(z))],-(0.05f64.ln()));l+=&format!(" | D: d0 {:+.2} m {:+.2}({:.2}) {} | log D: m {:+.3}({:.3}) {}",x.0-y.0,c.0,c.1,verdict(c),e.0,e.1,verdict(e));}}println!("{l}");}}
 println!("-- (b) SU(2) matched: D at S = 16 only, step sigma from u3(16) -> u3(32)");
 let bs=[3000i64,2800,2700,2600,2500,2400,2300];let sg:Vec<(f64,V)>=bs.iter().map(|b|{let k=("su2".to_string(),*b);let(x,y)=(get(&t,&k,16,"u3").unwrap(),get(&t,&k,32,"u3").unwrap());(x.0.ln(),(y.0.ln(),(y.1/y.0).hypot(0.05)))}).collect();
 let dc:Vec<(f64,V)>=bs.iter().map(|b|{let k=("su2".to_string(),*b);let(x,y)=(get(&t,&k,16,"u3").unwrap(),get(&t,&k,16,"D").unwrap());(x.0.ln(),y)}).collect();
 let u0=sg[0].0;for i in 0..12{let x0=u0+0.13*i as f64;let x1=terp(&sg,x0);let x2=terp(&sg,x1.0);let d=[terp(&dc,x0),terp(&dc,x1.0),terp(&dc,x2.0)];if d[1].0<0.1{break}
  let slope=|x:f64|((terp(&dc,x+0.05).0-terp(&dc,x-0.05).0)/0.1).abs();let e=[d[0].1,d[1].1.hypot(slope(x1.0)*x1.1),d[2].1.hypot(slope(x2.0)*x2.1)];let p=[(d[0].0,e[0]),(d[1].0,e[1]),(d[2].0,e[2])];
  let c=con([neg(p[0]),neg(p[1]),neg(p[2])],-0.05);let l=con([neg(lg(p[0])),neg(lg(p[1])),neg(lg(p[2]))],-(0.05f64.ln()));println!("u {:.2} -> {:.2} -> {:.2}: D {:.2} {:.2} {:.2} | D: m {:+.2}({:.2}) {} | log D: m {:+.2}({:.2}) {}",x0.exp(),x1.0.exp(),x2.0.exp(),p[0].0,p[1].0,p[2].0,c.0,c.1,verdict(c),l.0,l.1,verdict(l));}
 println!("-- (c) D of the near-critical Higgs theory, two readings (SU(2) curve / photon formula)");
 for b in ["hig0.66","hig0.68","hig0.7"]{let k=(b.to_string(),2700);let mut l=b.to_string();for(s,c)in[(16usize,4.2537),(32,4.0754)]{let u=get(&t,&k,s,"u3").unwrap().0;l+=&format!("  S={s}: {:.2} / {:.2}",terp(&dc,u.ln()).0,1.5*(2.0*std::f64::consts::PI/u).ln()+c);}println!("{l}");}
 // spin models
 println!("-- (d) spin models: D at L = 4..32 (triples from L=4 and L=8), and length ratio R at N");
 let mut dd:M<(String,String),M<usize,Vec<V>>>=M::new();let mut rr=dd.clone();for l in std::fs::read_to_string(&a[2]).unwrap().lines(){let w:Vec<&str>=l.split_whitespace().collect();if w.len()<12||w[3]!="base"{continue}let i=w.iter().position(|x|*x=="|").unwrap();let v=(w[i+2].parse().unwrap(),w[i+3].parse().unwrap());let e=if w[0]=="D"{&mut dd}else if w[0]=="R"{&mut rr}else{continue};e.entry((w[1].into(),w[2].into())).or_default().entry(w[4].parse().unwrap()).or_default().push(v);}
 let av=|v:&Vec<V>|{let w:f64=v.iter().map(|x|1.0/x.1.powi(2)).sum();(v.iter().map(|x|x.0/x.1.powi(2)).sum::<f64>()/w,(1.0/w).sqrt())};
 for(nm,tb,log)in[("D",&dd,false),("log D",&dd,true),("log R",&rr,true)]{let mut cnt:M<(String,usize),[usize;3]>=M::new();let mut bad=vec![];for(k,m)in tb.iter(){for s in m.keys(){if let(Some(y),Some(z))=(m.get(&(2*s)),m.get(&(4*s))){let mut p=[av(&m[s]),av(y),av(z)];if nm!="log R"&&p[1].0<0.05||nm=="log R"&&p[1].0<0.12{continue}let pe=if nm=="D"{-0.05}else if nm=="log D"{-(0.05f64.ln())}else{-(0.12f64.ln())};let d0=if log{(p[0].0/p[1].0).ln()}else{p[0].0-p[1].0};for v in p.iter_mut(){*v=neg(if log{lg(*v)}else{*v})}let c=con(p,pe);let i=if c.0/c.1>2.0{0}else if c.0/c.1> -2.0{1}else{2};cnt.entry((k.0.clone(),*s)).or_insert([0;3])[i]+=1;if i==2{bad.push(format!("O({}) k={} from {}: d0 {:+.4} m {:+.4}({:.4})",k.0,k.1,s,d0,c.0,c.1))}}}}
  for(k,c)in cnt{println!("{nm}: O({}) from {}: holds with power {}, undecided {}, broken {}",k.0,k.1,c[0],c[1],c[2])}for b in bad{println!("   broken: {b}")}}
 // search
 println!("== PART 2");let mut qs=vec![];for i in 0..8{for l in[-2.0,-1.0,-0.5,0.0,0.5,1.0,2.0]{qs.push(Q::One(i,l))}for j in i+1..8{for x in[1.0,-1.0,2.0,-2.0f64]{for y in[1.0,-1.0,2.0,-2.0f64]{if x.abs()==2.0&&y.abs()==2.0||x<0.0{continue}qs.push(Q::Two(i,j,x,y))}}}}
 let rs:Vec<R>=[0.5,0.7,0.8,0.9,1.0,1.1,1.25].iter().map(|r|R::A(*r)).chain([0.0,0.25,0.5,1.0].iter().map(|e|R::C(*e))).collect();
 let kend=("su2".to_string(),2400);let mut n=[0usize;8];let mut out=vec![];let mut pl=0;let mut perm=0;let mut seed=88172645463325252u64;let mut rnd=||{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;(seed>>20) as usize};
 // label permutations over curves, fixed for all rules
 let(sq0,_)=seqs(&t,Q::One(1,0.0));let mut names:Vec<(String,i8)>=sq0.iter().map(|s|(s.name.clone(),s.k)).collect();names.dedup();let mut perms=vec![];for _ in 0..20{let mut l:Vec<i8>=names.iter().map(|x|x.1).collect();for i in(1..l.len()).rev(){l.swap(i,rnd()%(i+1))}perms.push(names.iter().map(|x|x.0.clone()).zip(l).collect::<M<String,i8>>());}
 for q in &qs{let(sq,miss)=seqs(&t,*q);let pe=match val(&t,&kend,16,*q){Some(v)=>v.0,None=>continue};let lab:Vec<i8>=sq.iter().map(|s|s.k).collect();for r in &rs{n[0]+=1;let rn=match r{R::A(x)=>format!("A({x})"),R::C(e)=>format!("C({e})")};
   if let Some((g,b,s,w))=test(&sq,&lab,pe,*r){n[1]+=1;if g{n[2]+=1;if b{n[3]+=1;if s{n[4]+=1;if miss==0{n[5]+=1}out.push(format!("{} {rn}{} :: {}",qn(*q),if miss>0{" [some controls have no data]"}else{""},w.join("; ")))}}}}
   let l2:Vec<i8>=sq.iter().map(|s|if s.name.starts_with("su2"){s.k}else if s.name.starts_with("hk"){-1}else{0}).collect();let(sf,lf):(Vec<&Seq>,Vec<i8>)=sq.iter().zip(l2).filter(|x|x.1!=0).unzip();let sf:Vec<Seq>=sf.into_iter().map(|s|Seq{name:s.name.clone(),k:0,s:s.s,p:s.p,ended:s.ended}).collect();if let Some((true,true,true,_))=test(&sf,&lf,pe,*r){pl+=1}
   for p in &perms{let l:Vec<i8>=sq.iter().map(|s|p[&s.name]).collect();if let Some((true,true,true,_))=test(&sq,&l,pe,*r){perm+=1}}}}
 println!("tried {}  oriented {}  hold on SU(2) {}  and bounded {}  and stop every control {}  (of these with data for every control {})",n[0],n[1],n[2],n[3],n[4],n[5]);println!("placebo Wilson vs heat kernel {pl}; permuted labels, mean of 20: {:.2}",perm as f64/20.0);for o in out{println!("{o}")}}
