// Track IP numerics (evidence only). Interpolated plaquette weights f^(a_p), d = 4, b = 2:
//   a_p = 1 + 3 s   if both coordinates transverse to p are even (receiving), else 1 - s (moved).
// s = 0: true theory with weight f; s = 1: integrates out exactly to the decimated weight on the halved box.
// D(s) = 2 log Z_s(M x (2M)^3) - log Z_s((2M)^4), M = 2L even;  D'(s) = 2 <3R - Q>_half - <3R - Q>_full,
// R, Q = sums of log f over receiving, moved plaquettes. D(0) = D_f(2L), D(1) = D_{Tf}(L).
//   interp <su2|u1|z2> <beta> <k> <M> <sweeps> <threads> <s1,s2,...|grid:n>
// Environment B = scale factor b (default 2; powers 1 + (b^2-1) s and 1 - s, M a multiple of b; read 3 as b^2-1 above).
// k = number of decimation steps applied to the Wilson weight first (su2 only). Build: rustc -O interp.rs
use std::f64::consts::PI;
use std::sync::{Mutex, atomic::{AtomicUsize, Ordering::SeqCst}};
const N: usize = 4000;
fn step(lf: &[f64], j: usize, z: f64) -> Vec<f64> { // Track ME, mk_step.rs; z = b^2
    let th: Vec<f64> = (0..N).map(|i| (i as f64 + 0.5) * PI / N as f64).collect();
    let m = lf.iter().cloned().fold(f64::MIN, f64::max);
    let mut h = vec![0.0; N]; let mut c0 = 1.0;
    for n in 1..=j { let nn = n as f64;
        let c: f64 = (0..N).map(|i| (z*(lf[i]-m)).exp()*(nn*th[i]).sin()*th[i].sin()).sum::<f64>()*2.0/N as f64/nn;
        if n == 1 { c0 = c; } let q = (c/c0).powf(z)*nn;
        for i in 0..N { h[i] += q*(nn*th[i]).sin()/th[i].sin(); }
        if n > 3 && q.abs()*nn < 1e-15 { break; } }
    h.iter().map(|x| x.max(1e-13).ln()).collect()
}
struct R(u64);
impl R { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; ((self.0 >> 11) as f64 + 0.5) / 9007199254740992.0 } }
type Q = [f64; 4];
fn mul(a: &Q, b: &Q) -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3], a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]] }
fn dg(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
fn sphere(g: &mut R, r: f64) -> [f64;3] { let c = 2.0*g.u()-1.0; let p = 2.0*PI*g.u(); let s = (1.0-c*c).sqrt(); [r*s*p.cos(), r*s*p.sin(), r*c] }
#[derive(Clone, Copy, PartialEq)] enum G { Su2, U1, Z2 }
fn prop(g: &mut R, gr: G, e: f64) -> Q { match gr {
    G::Z2 => [-1.0,0.0,0.0,0.0],
    G::U1 => { let t = (2.0*g.u()-1.0)*PI*e.min(1.0); [t.cos(), t.sin(), 0.0, 0.0] }
    G::Su2 => { if e >= 1.0 { loop { let x = 2.0*g.u()-1.0; if g.u() < (1.0-x*x).sqrt() { let v = sphere(g,(1.0-x*x).sqrt()); return [x,v[0],v[1],v[2]]; } } }
        let r = e*g.u().cbrt(); let v = sphere(g, r); [(1.0-r*r).sqrt(), v[0], v[1], v[2]] } } }
// x0 distributed as sqrt(1-x^2) exp(k x)
fn hb(g: &mut R, k: f64) -> f64 { loop {
    if k < 2.0 { let lo = (-2.0*k).exp(); let y = lo + (1.0-lo)*g.u(); let x = if k > 1e-9 { 1.0 + y.ln()/k } else { 2.0*g.u()-1.0 }; if g.u().powi(2) < 1.0-x*x { return x; } }
    else { let c = (2.0*PI*g.u()).cos(); let l = -(g.u().ln() + c*c*g.u().ln())/k; if g.u().powi(2) <= 1.0-0.5*l && l < 2.0 { return 1.0-l; } } } }
struct Wt { beta: f64, tab: Option<Vec<f64>> }
impl Wt { fn lf(&self, x: f64) -> f64 { match &self.tab { None => self.beta*(x-1.0),
    Some(t) => { let y = (x.clamp(-1.0,1.0)+1.0)*0.5*(t.len()-1) as f64; let i = (y as usize).min(t.len()-2); let f = y-i as f64; t[i]*(1.0-f)+t[i+1]*f } } } }
// returns means and errors (20 bins) of 3R-Q, R, Q and Var(3R-Q); D''(s) = 2 Var_half - Var_full
fn run(n: [usize;4], gr: G, w: &Wt, s: f64, bl: usize, sw: usize, seed: u64) -> [(f64,f64);4] {
    let zt = (bl*bl-1) as f64; let v: usize = n.iter().product(); let mut g = R(seed); for _ in 0..10 { g.u(); }
    let st = [1, n[0], n[0]*n[1], n[0]*n[1]*n[2]];
    let co = |x: usize, m: usize| (x/st[m])%n[m];
    let nb = |x: usize, m: usize, d: usize| { let c = co(x,m); x - c*st[m] + ((c+d)%n[m])*st[m] };
    let up: Vec<[usize;4]> = (0..v).map(|x| [nb(x,0,1),nb(x,1,1),nb(x,2,1),nb(x,3,1)]).collect();
    let dn: Vec<[usize;4]> = (0..v).map(|x| [nb(x,0,n[0]-1),nb(x,1,n[1]-1),nb(x,2,n[2]-1),nb(x,3,n[3]-1)]).collect();
    let rec = |x: usize, m: usize, k: usize| (0..4).all(|r| r==m || r==k || co(x,r)%bl==0);
    let mut ap = vec![[[0.0;4];4]; v]; for x in 0..v { for m in 0..4 { for k in 0..4 { if m!=k { ap[x][m][k] = if rec(x,m,k) {1.0+zt*s} else {1.0-s}; } } } }
    let mut u = vec![[[1.0,0.0,0.0,0.0];4]; v]; let mut ex = [0.5f64;2]; let th = sw/5; const B: usize = 20; let mut bins = [[0.0;B];4];
    let wil = gr==G::Su2 && w.tab.is_none();
    for it in 0..th+sw { let (mut ac, mut tot) = ([0usize;2],[0usize;2]);
        for rep in 0..(if wil {2} else {1}) { for x in 0..v { for m in 0..4 {
            let mut sp = [[0.0;4];6]; let mut a = [0.0;6]; let mut c = 0;
            for k in 0..4 { if k==m { continue; } let d = dn[x][k];
                sp[c] = mul(&u[up[x][m]][k], &dg(&mul(&u[x][k], &u[up[x][k]][m]))); a[c] = ap[x][m][k];
                sp[c+1] = mul(&dg(&mul(&u[d][m], &u[up[d][m]][k])), &u[d][k]); a[c+1] = ap[d][m][k]; c += 2; }
            if wil { let mut t = [0.0;4]; for i in 0..6 { for j in 0..4 { t[j] += w.beta*a[i]*sp[i][j]; } }
                let k = t.iter().map(|z| z*z).sum::<f64>().sqrt();
                if k < 1e-12 { u[x][m] = prop(&mut g, gr, 2.0); continue; }
                let e = [t[0]/k,t[1]/k,t[2]/k,t[3]/k];
                if rep==1 { let y = mul(&dg(&e), &mul(&dg(&u[x][m]), &dg(&e))); let q = 1.0/y.iter().map(|a| a*a).sum::<f64>().sqrt(); u[x][m] = [y[0]*q,y[1]*q,y[2]*q,y[3]*q]; }
                else { let y0 = hb(&mut g,k); let r = sphere(&mut g,(1.0-y0*y0).max(0.0).sqrt()); u[x][m] = mul(&[y0,r[0],r[1],r[2]], &dg(&e)); }
                continue; }
            // two step sizes: links on the coarse skeleton (stiff) and the others
            let cl = if (0..4).filter(|&r| r!=m && co(x,r)%bl!=0).count() <= 1 {0} else {1};
            let en = |z: &Q| -> f64 { (0..6).map(|i| a[i]*w.lf(z[0]*sp[i][0]-z[1]*sp[i][1]-z[2]*sp[i][2]-z[3]*sp[i][3])).sum() };
            let mut z = u[x][m]; let mut e0 = en(&z);
            for h in 0..(if gr==G::Z2 {1} else {5}) { let e = if h==0 {1.0} else {ex[cl]}; let y = mul(&prop(&mut g,gr,e),&z); let e1 = en(&y);
                if g.u() < (e1-e0).exp() { z=y; e0=e1; if h>0 {ac[cl]+=1;} } if h>0 {tot[cl]+=1;} }
            let q = 1.0/z.iter().map(|a| a*a).sum::<f64>().sqrt(); u[x][m] = [z[0]*q,z[1]*q,z[2]*q,z[3]*q];
        } } }
        if it < th { for c in 0..2 { if tot[c]>0 { let r = ac[c] as f64/tot[c] as f64; ex[c] = (ex[c]*(1.0+0.3*(r-0.45))).clamp(0.01,0.99); } } }
        else { let (mut rr, mut qq) = (0.0,0.0); for x in 0..v { for m in 0..4 { for k in m+1..4 {
            let p = mul(&u[x][m],&u[up[x][m]][k]); let q = mul(&u[x][k],&u[up[x][k]][m]);
            let l = w.lf(p[0]*q[0]+p[1]*q[1]+p[2]*q[2]+p[3]*q[3]); if rec(x,m,k) { rr += l } else { qq += l } } } }
            let b = (it-th)*B/sw; let c = B as f64/sw as f64; bins[0][b] += (zt*rr-qq)*c; bins[1][b] += rr*c; bins[2][b] += qq*c; bins[3][b] += (zt*rr-qq).powi(2)*c; } }
    let av = bins[0].iter().sum::<f64>()/B as f64; for b in 0..B { bins[3][b] += av*av - 2.0*av*bins[0][b]; }
    let mut o = [(0.0,0.0);4]; for i in 0..4 { let m = bins[i].iter().sum::<f64>()/B as f64; o[i] = (m,(bins[i].iter().map(|x| (x-m).powi(2)).sum::<f64>()/(B*(B-1)) as f64).sqrt()); } o
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let gr = match a[1].as_str() { "su2"=>G::Su2, "u1"=>G::U1, _=>G::Z2 };
    let (beta,k,m,sw,nt): (f64,usize,usize,usize,usize) = (a[2].parse().unwrap(),a[3].parse().unwrap(),a[4].parse().unwrap(),a[5].parse().unwrap(),a[6].parse().unwrap());
    let bl: usize = std::env::var("B").map_or(2, |x| x.parse().unwrap());
    let tab = if k==0 { None } else { let mut f: Vec<f64> = (0..N).map(|i| beta*(((i as f64+0.5)*PI/N as f64).cos()-1.0)).collect(); for _ in 0..k { f = step(&f,400,(bl*bl) as f64); }
        let i = N/40; let t = (i as f64+0.5)*PI/N as f64; println!("curvature of -log f at 0: kappa = {:.3}", 2.0*(f[0]-f[i])/(t*t));
        let mt = 4096; let mx = f[0]; Some((0..=mt).map(|i| { let th = (2.0*i as f64/mt as f64-1.0).acos(); let y = (th/PI*N as f64-0.5).clamp(0.0,(N-1) as f64-1e-9); let j = y as usize; f[j]+(y-j as f64)*(f[(j+1).min(N-1)]-f[j])-mx }).collect()) };
    let w = Wt { beta, tab };
    let grid = a[7].strip_prefix("grid:").map(|x| x.parse::<usize>().unwrap());
    // grid: midpoint rule in t with s = 1 - (1-t)^2, finer near s = 1
    let sv: Vec<(f64,f64)> = match grid { Some(n) => (0..n).map(|i| { let t = (i as f64+0.5)/n as f64; (1.0-(1.0-t).powi(2), 2.0*(1.0-t)/n as f64) }).collect(),
        None => a[7].split(',').map(|x| (x.parse().unwrap(),0.0)).collect() };
    let nx = AtomicUsize::new(0); let out = Mutex::new(vec![[(0.0,0.0);4];sv.len()]); let seed = a.get(8).map_or(1u64, |x| x.parse().unwrap());
    std::thread::scope(|sc| { for _ in 0..nt { sc.spawn(|| loop { let i = nx.fetch_add(1,SeqCst); if i >= sv.len() { break; }
        let h = run([m,2*m,2*m,2*m],gr,&w,sv[i].0,bl,2*sw,seed*7919*(i as u64+1)+12345); let f = run([2*m;4],gr,&w,sv[i].0,bl,sw,seed*104729*(i as u64+1)+999);
        let mut o = [(0.0,0.0);4]; for j in 0..4 { o[j] = (2.0*h[j].0-f[j].0,(4.0*h[j].1.powi(2)+f[j].1.powi(2)).sqrt()); } out.lock().unwrap()[i] = o; }); } });
    let o = out.into_inner().unwrap(); println!("{} beta {beta} k {k} b {bl} box M={m}", a[1]);
    let tot: f64 = o.iter().zip(&sv).map(|(x,s)| x[0].0*s.1).sum(); let mut cum = 0.0; let mut ce = 0.0;
    for (x,s) in o.iter().zip(&sv) { cum += x[0].0*s.1; ce += (x[0].1*s.1).powi(2);
        println!("s {:.4} x=(1-s)beta {:.3}  D' {:9.2} +- {:.2}   R {:8.2} +- {:.2}  Q {:8.2} +- {:.2}   D''=2Var-Var {:8.1} +- {:.1}   D(s)-D(0) {:8.2} +- {:.2}  D(s)-D(1) {:8.2}", s.0,(1.0-s.0)*beta,x[0].0,x[0].1,x[1].0,x[1].1,x[2].0,x[2].1,x[3].0,x[3].1,cum,ce.sqrt(),cum-tot); }
}
