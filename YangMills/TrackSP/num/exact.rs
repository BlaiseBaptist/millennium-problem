// Track SP: exact small systems (no sampling). Build: rustc -O exact.rs
// A. Z2 gauge theory in 3D, space X x Y, all sub-steps S of b = 2, moves first: plane p gets power 2^(s-g), then g-fold tiling.
//    D = 2 log Z(M) - log Z(2M) in time; also log-majorization data. Basis: closed electric fluxes; T = K V.
// B. one spatial plaquette (2+1 D, open): SU(2) and U(1), Wilson weight, time sub-step T^2 -> K^2 V^2.
type M = Vec<f64>;
fn mul(a: &M, b: &M, n: usize) -> M { let mut c = vec![0.0; n*n]; for i in 0..n { for k in 0..n { let x = a[i*n+k]; if x != 0.0 { for j in 0..n { c[i*n+j] += x*b[k*n+j]; } } } } c }
fn tr(a: &M, n: usize) -> f64 { (0..n).map(|i| a[i*n+i]).sum() }
fn pw(a: &M, n: usize, p: usize) -> (M, f64) { let mut r = a.clone(); let mut l = 0.0; for _ in 1..p { r = mul(&r,a,n); let t = tr(&r,n); l += t.ln(); for x in r.iter_mut() { *x /= t; } } (r,l) }
fn lz(a: &M, n: usize, p: usize) -> f64 { let (r,l) = pw(a,n,p); l + tr(&r,n).ln() }
fn dd(a: &M, n: usize, m: usize) -> f64 { 2.0*lz(a,n,m) - lz(a,n,2*m) }
// Z2 transfer matrix, couplings k01, k02, k12
fn z2(x: usize, y: usize, k: [f64;3]) -> (M, usize) { let s = |i: usize, j: usize| (i%x)+x*(j%y); let l = |r: usize, v: usize| 2*v+r;
    let nl = 2*x*y; let mut st = vec![];
    for e in 0..1usize<<nl { if (0..x*y).all(|v| { let (i,j) = (v%x,v/x); let b = |q: usize| (e>>q)&1; (b(l(0,v))+b(l(1,v))+b(l(0,s(i+x-1,j)))+b(l(1,s(i,j+y-1))))%2==0 }) { st.push(e); } }
    let n = st.len(); let ix: std::collections::HashMap<usize,usize> = st.iter().enumerate().map(|(i,e)| (*e,i)).collect();
    let mut m = vec![0.0; n*n]; let t = [k[0].tanh(),k[1].tanh()];
    for (i,e) in st.iter().enumerate() { m[i*n+i] = (0..nl).map(|q| if (e>>q)&1==1 { t[q%2] } else { 1.0 }).product(); }
    let tp = k[2].tanh(); for j in 0..y { for i in 0..x { let f = (1usize<<l(0,s(i,j)))^(1<<l(1,s(i+1,j)))^(1<<l(0,s(i,j+1)))^(1<<l(1,s(i,j)));
        let mut r = m.clone(); for a in 0..n { for c in 0..n { r[a*n+ix[&(st[c]^f)]] += tp*m[a*n+c]; } } m = r; } } (m,n) }
fn cpl(k: f64, p: i32, g: i32) -> f64 { (k*2f64.powi(p)).tanh().powi(1<<g).atanh() }
fn coef(b: f64, n: usize, u1: bool) -> Vec<f64> { let g = 4000; let pi = std::f64::consts::PI; let c: Vec<f64> = (0..n).map(|k| (0..g).map(|i| { let t = (i as f64+0.5)*pi/g as f64;
        (b*(t.cos()-1.0)).exp()*(if u1 {(k as f64*t).cos()} else {((k+1) as f64*t).sin()*t.sin()/(k+1) as f64}) }).sum::<f64>()).collect(); c.iter().map(|x| (x/c[0]).max(0.0)).collect() }
fn plaq(be: f64, bv: f64, e: i32, n: usize, u1: bool) -> M { let (c,v) = (coef(be,n,u1),coef(bv,2*n,u1)); let mut m = vec![0.0;n*n]; // K = c^(4e), V = multiplication by f_bv
    for i in 0..n { for j in 0..n { let x = if u1 { let (a,b) = (i as i64-n as i64/2, j as i64-n as i64/2); c[a.unsigned_abs() as usize].powi(4*e)*v[(a-b).unsigned_abs() as usize] }
        else { let d = i.abs_diff(j); c[i].powi(4*e)*(d..=(i+j).min(2*n-1)).step_by(2).map(|k| v[k]*(k+1) as f64).sum::<f64>() }; m[i*n+j] = x; } } m }
fn main() {
    println!("A. Z2, 3D. D of the theory with directions S decimated; 0 = time. Last column: full step minus start");
    let sets = [vec![],vec![1],vec![1,2],vec![0],vec![0,1],vec![0,1,2]];
    for (x,y,m) in [(2,2,2),(2,2,4),(4,2,2),(4,2,4)] { println!("space {x}x{y}, half time {m}:  K, then S = {:?}", sets);
        for k in [0.2,0.4,0.6,0.7,0.8,1.0,1.4,2.0] { let mut r = vec![];
            for s in &sets { let g = |p: [usize;2]| s.iter().filter(|i| p.contains(i)).count() as i32; let ks = [[0,1],[0,2],[1,2]].map(|p| cpl(k, s.len() as i32-g(p), g(p)));
                let (a,n) = z2(if s.contains(&1) {x/2} else {x}, if s.contains(&2) {y/2} else {y}, ks); r.push(dd(&a,n,if s.contains(&0) {m/2} else {m})); }
            println!("  {k:.1}  {}   {:+.4}", r.iter().map(|z| format!("{z:.4}")).collect::<Vec<_>>().join("  "), r[5]-r[0]); } }
    println!("B. one plaquette, time step b = 2: D after minus D before");
    for u1 in [false,true] { println!("{}", if u1 {"U(1)"} else {"SU(2)"}); let n = 61;
        for b in [0.5,1.0,2.0,4.0,8.0,16.0] { let a = plaq(b,b,1,n,u1); let c = plaq(b,2.0*b,2,n,u1);
            println!("  beta {b:4}: {}", [2usize,4,8,16,32].map(|m| format!("m={m} {:+.5} (D {:.4})", dd(&c,n,m/2)-dd(&a,n,m), dd(&a,n,m))).join("  ")); } }
}
