// Track ME numerics (evidence only). SU(2), d = 4, b = 2 Migdal-Kadanoff step  Phi f = (f^4)^{*4}.
//   mk_step flow                      steps until sup|f-1| < 1/20, and the exponent log 2 * d(steps)/d(beta)
//   mk_step eff                       one-loop effective coupling along the orbit
//   mk_step def <beta> <k> <L> <sweeps>   D_f(L) for f = Phi^k(Wilson beta), by integrating over f^t, t in [0,1]
// D_f(L) = 2 log Z(L x (2L)^3) - log Z((2L)^4); constants per plaquette cancel. Build: rustc -O mk_step.rs
use std::f64::consts::PI;
const N: usize = 4000;
fn wilson(b: f64) -> Vec<f64> { (0..N).map(|i| b * (((i as f64 + 0.5) * PI / N as f64).cos() - 1.0)).collect() }
fn step(lf: &[f64], j: usize) -> (Vec<f64>, f64) {
    let th: Vec<f64> = (0..N).map(|i| (i as f64 + 0.5) * PI / N as f64).collect();
    let m = lf.iter().cloned().fold(f64::MIN, f64::max);
    let mut h = vec![0.0; N]; let mut c0 = 1.0;
    for n in 1..=j {
        let nn = n as f64;
        let c: f64 = (0..N).map(|i| (4.0 * (lf[i] - m)).exp() * (nn * th[i]).sin() * th[i].sin()).sum::<f64>() * 2.0 / N as f64 / nn;
        if n == 1 { c0 = c; }
        let q = (c / c0).powi(4) * nn;
        for i in 0..N { h[i] += q * (nn * th[i]).sin() / th[i].sin(); }
        if n > 3 && q.abs() * nn < 1e-15 { break; }
    }
    let s = h.iter().map(|x| (x - 1.0).abs()).fold(0.0, f64::max);
    (h.iter().map(|x| x.max(1e-13).ln()).collect(), s)
}
struct R(u64);
impl R { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / 9007199254740992.0 } }
type Q = [f64; 4];
fn mul(a: &Q, b: &Q) -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3], a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]] }
fn dg(a: &Q) -> Q { [a[0], -a[1], -a[2], -a[3]] }
fn rnd(g: &mut R, e: f64) -> Q { // e >= 1: Haar
    loop { let v = [2.0*g.u()-1.0, 2.0*g.u()-1.0, 2.0*g.u()-1.0, 2.0*g.u()-1.0];
        if e >= 1.0 { let r: f64 = v.iter().map(|x| x*x).sum(); if r > 1.0 || r < 1e-6 { continue; } let s = r.sqrt(); return [v[0]/s, v[1]/s, v[2]/s, v[3]/s]; }
        let w = [v[1]*e, v[2]*e, v[3]*e]; let r = w[0]*w[0]+w[1]*w[1]+w[2]*w[2]; if r >= 1.0 { continue; }
        return [(1.0-r).sqrt(), w[0], w[1], w[2]]; } }
// mean of S = sum_p lf(p) under weight exp(t S), with error from 10 bins
fn mean_s(n: [usize; 4], tab: &[f64], t: f64, sw: usize, seed: u64) -> (f64, f64) {
    let v: usize = n.iter().product(); let mut g = R(seed);
    let st = [1, n[0], n[0]*n[1], n[0]*n[1]*n[2]];
    let nb = |s: usize, m: usize, d: usize| { let c = (s/st[m])%n[m]; s - c*st[m] + ((c+d)%n[m])*st[m] };
    let up: Vec<[usize;4]> = (0..v).map(|s| [nb(s,0,1),nb(s,1,1),nb(s,2,1),nb(s,3,1)]).collect();
    let dn: Vec<[usize;4]> = (0..v).map(|s| [nb(s,0,n[0]-1),nb(s,1,n[1]-1),nb(s,2,n[2]-1),nb(s,3,n[3]-1)]).collect();
    let look = |x: f64| { let y = (x.clamp(-1.0,1.0)+1.0)*0.5*(tab.len()-1) as f64; let i = (y as usize).min(tab.len()-2); let f = y-i as f64; tab[i]*(1.0-f)+tab[i+1]*f };
    let mut u = vec![[[1.0,0.0,0.0,0.0];4]; v]; let mut e = 0.5f64; let th = sw/5; let mut bins = [0.0;10];
    for it in 0..th+sw {
        let (mut ac, mut tot) = (0usize, 0usize);
        for s in 0..v { for m in 0..4 {
            let mut st6 = [[0.0;4];6]; let mut c = 0;
            for k in 0..4 { if k==m { continue; }
                let d = dn[s][k];
                st6[c] = mul(&u[up[s][m]][k], &dg(&mul(&u[s][k], &u[up[s][k]][m])));
                st6[c+1] = mul(&dg(&mul(&u[d][m], &u[up[d][m]][k])), &u[d][k]); c += 2; }
            let en = |x: &Q| -> f64 { st6.iter().map(|a| look(x[0]*a[0]-x[1]*a[1]-x[2]*a[2]-x[3]*a[3])).sum() };
            let mut x = u[s][m]; let mut ex = en(&x);
            for h in 0..5 { let r = rnd(&mut g, if h==0 {1.0} else {e}); let y = mul(&r,&x); let ey = en(&y);
                if g.u() < (t*(ey-ex)).exp() { x=y; ex=ey; if h>0 {ac+=1;} } if h>0 {tot+=1;} }
            let q = 1.0/x.iter().map(|a| a*a).sum::<f64>().sqrt(); u[s][m] = [x[0]*q,x[1]*q,x[2]*q,x[3]*q];
        } }
        if it < th { let r = ac as f64/tot as f64; e = (e*(1.0+0.3*(r-0.45))).clamp(0.02,0.99); }
        else { let mut a = 0.0; for s in 0..v { for m in 0..4 { for k in m+1..4 {
            let p = mul(&u[s][m],&u[up[s][m]][k]); let q = mul(&u[s][k],&u[up[s][k]][m]);
            a += look(p[0]*q[0]+p[1]*q[1]+p[2]*q[2]+p[3]*q[3]); } } } bins[(it-th)*10/sw] += a*10.0/sw as f64; }
    }
    let m = bins.iter().sum::<f64>()/10.0; (m, (bins.iter().map(|x| (x-m)*(x-m)).sum::<f64>()/90.0).sqrt())
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "flow" {
        let mut p: Option<(f64,f64)> = None;
        for b in [2.0,4.0,6.0,8.0,12.0,16.0,24.0,32.0,48.0,64.0] {
            let mut f = wilson(b); let mut so = 9.0f64;
            for k in 1..2000 { let (h,s) = step(&f, 400); f = h;
                if s < 0.05 { let x = k as f64 - 1.0 + (so/0.05f64).ln()/(so/s).ln(); // interpolated in log s
                    print!("beta {b:5.1} steps {x:8.2}"); if let Some((q,y)) = p { print!("  exponent {:.3}", (x-y)/(b-q)*2f64.ln()); } println!(); p = Some((b,x)); break; } so = s; } }
        return; }
    if a[1] == "eff" { // -log f = kappa th^2/2 - q th^4 near 0; one-loop coupling b_eff = kappa - 10 q / kappa
        for b in [16.0,32.0,64.0] { let mut f = wilson(b); let mut p = 0.0;
            print!("beta {b}: drops of b_eff per step (true one-loop drop 0.2575):");
            for k in 0..9 {
                let (mut s4,mut s6,mut s8,mut y4,mut y6) = (0.0,0.0,0.0,0.0,0.0); let f0 = (9.0*f[0]-f[1])/8.0; let w = 1.2/(b as f64).sqrt();
                // least squares of (f0 - f)/x on x, x = th^2, with a free constant
                let mut n = 0.0; for i in 3..N { let t = (i as f64+0.5)*PI/N as f64; if t > w { break; } let x = t*t; let y = (f0-f[i])/x; n+=1.0; s4+=x; s6+=x*x; s8+=x*x*x; y4+=y; y6+=x*y; }
                let _ = s8; let d = n*s6-s4*s4; let c1 = (n*y6-s4*y4)/d; let c0 = (y4-c1*s4)/n;
                let e = 2.0*c0 + 10.0*c1/(2.0*c0); if k>0 { print!(" {:.4}", p-e); } else { print!(" [b_eff {:.3}]", e); } p = e; f = step(&f,400).0; }
            println!(); }
        println!("check: Lambda(Manton)/Lambda(Wilson) = {:.3}", (3.0*PI*PI/11.0*5.0/12.0f64).exp()); return; }
    let (b,k,l,sw): (f64,usize,usize,usize) = (a[2].parse().unwrap(),a[3].parse().unwrap(),a[4].parse().unwrap(),a[5].parse().unwrap());
    let mut f = wilson(b); for _ in 0..k { f = step(&f,400).0; }
    let m = 4096; let mx = f[0];
    let tab: Vec<f64> = (0..=m).map(|i| { let th = (2.0*i as f64/m as f64-1.0).acos(); let y = (th/PI*N as f64-0.5).clamp(0.0,(N-1) as f64-1e-9); let j = y as usize; f[j]+(y-j as f64)*(f[(j+1).min(N-1)]-f[j])-mx }).collect();
    let np = 24; // midpoint rule in t, substitution t = s
    let next = std::sync::atomic::AtomicUsize::new(0); let out = std::sync::Mutex::new(vec![(0.0,0.0);np]);
    std::thread::scope(|sc| { for _ in 0..4 { sc.spawn(|| loop { let i = next.fetch_add(1,std::sync::atomic::Ordering::SeqCst); if i>=np {break;}
        let t = (i as f64+0.5)/np as f64;
        let s1 = mean_s([l,2*l,2*l,2*l],&tab,t,2*sw,7919*(i as u64+1)+1); let s2 = mean_s([2*l;4],&tab,t,sw,104729*(i as u64+1)+3);
        out.lock().unwrap()[i] = (2.0*s1.0-s2.0,(4.0*s1.1*s1.1+s2.1*s2.1).sqrt()); }); } });
    let o = out.into_inner().unwrap();
    println!("beta {b} k {k} L {l}: D_f = {:.3} +- {:.3}", o.iter().map(|x| x.0).sum::<f64>()/np as f64, o.iter().map(|x| x.1*x.1).sum::<f64>().sqrt()/np as f64);
}
