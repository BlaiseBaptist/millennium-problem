mod gpu; mod lat; mod sim; mod cpu; mod runs;
use lat::*; use sim::Sim; use std::time::Instant;
pub struct Args(std::collections::HashMap<String, String>);
impl Args { pub fn f(&self, k: &str, d: f64) -> f64 { self.0.get(k).map_or(d, |v| v.parse().unwrap()) } pub fn u(&self, k: &str, d: usize) -> usize { self.f(k, d as f64) as usize } pub fn s(&self, k: &str, d: &str) -> String { self.0.get(k).cloned().unwrap_or(d.into()) } }
pub fn stat(x: &[f64]) -> (f64, f64) { let nb = 20.min(x.len()); let b: Vec<f64> = (0..nb).map(|i| { let s = &x[i*x.len()/nb..(i+1)*x.len()/nb]; s.iter().sum::<f64>()/s.len() as f64 }).collect(); let m = b.iter().sum::<f64>()/nb as f64; (m, (b.iter().map(|a| (a-m).powi(2)).sum::<f64>()/(nb*(nb-1)) as f64).sqrt()) }
fn main() { let mut it = std::env::args().skip(1); let cmd = it.next().unwrap(); let a = Args(it.map(|s| { let (k, v) = s.split_once('=').unwrap(); (k.into(), v.into()) }).collect());
    let u1 = a.s("group", "su2") == "u1"; let (beta, p, c) = (a.f("beta", 2.5), a.f("p", 10.), a.f("c", 0.5)); let seed = a.u("seed", 1) as u32;
    match cmd.as_str() {
        "loops" => { for n in [4, 6, 8] { for (c, v) in loops(n) { println!("{n} {:?} {}", c, v.len()) } } let b = Basis::new(8); println!("{} {:?}", b.n(), b.names); }
        "grad" => { let l = 4; let g = Geo::new(l); let nb = g.nb(); let mut r = Rng::new(3); let mut v: Vec<V4> = (0..4*g.v).map(|_| r.haar(u1)).collect(); let b = Basis::new(8); let n = b.n();
            let tot = |v: &[V4]| { let pl = Basis::plaq(v, &nb); let mut t = vec![0.; n]; let mut gr = vec![[0.; 4]; n]; for s in 0..g.v { for m in 0..4 { b.grad(v, &nb, &pl, s, m, &mut gr); for a in 0..n { t[a] += dot(gr[a], v[4*s+m])/b.deg(a) } } } t };
            let (s, m) = (37, 2); let pl = Basis::plaq(&v, &nb); let mut gr = vec![[0.; 4]; n]; b.grad(&v, &nb, &pl, s, m, &mut gr); let o = v[4*s+m]; let h = 1e-4; let e = r.near(1., u1); let t = (1.-e[0]*e[0]).sqrt(); let e = [0., e[1]/t, e[2]/t, e[3]/t];
            v[4*s+m] = unit([o[0]+h*mul(e, o)[0], o[1]+h*mul(e, o)[1], o[2]+h*mul(e, o)[2], o[3]+h*mul(e, o)[3]]); let up = tot(&v); v[4*s+m] = unit([o[0]-h*mul(e, o)[0], o[1]-h*mul(e, o)[1], o[2]-h*mul(e, o)[2], o[3]-h*mul(e, o)[3]]); let dn = tot(&v);
            for a in 0..n { println!("{:16} exact {:10.5} difference {:10.5}", b.names[a], dot(gr[a], mul(e, o)), (up[a]-dn[a])/(2.*h)) } }
        "fatgrad" => { let g = Geo::new(4); let nb = g.nb(); let mut r = Rng::new(3); let mut v: Vec<V4> = (0..4*g.v).map(|_| r.haar(u1)).collect(); let i = 150; let o = v[i]; for f in fats() { let gr = f.grad(&v, &nb)[i]; let e = r.near(1., u1); let t = (1.-e[0]*e[0]).sqrt(); let t = mul([0., e[1]/t, e[2]/t, e[3]/t], o);
            let h = 1e-5; let mut w = [0.; 2]; for (k, z) in [h, -h].iter().enumerate() { let mut q = o; addto(&mut q, t, *z); v[i] = unit(q); w[k] = f.val(&v, &nb) } v[i] = o; println!("{:18} exact {:10.5} difference {:10.5}", f.name(), dot(gr, t), (w[0]-w[1])/(2.*h)) } }
        "plaq" => { let l = a.u("l", 16); let n = a.u("n", 500); let mut s = Sim::new(l, 0, 0, beta, p, c, u1, seed); s.classes(vec![(loops(4).into_values().next().unwrap(), 1)]);
            for _ in 0..a.u("therm", 300) { s.sweep(0, 3, false) } let t = Instant::now(); let mut x = vec![]; for _ in 0..n { s.sweep(0, 3, false); x.push(s.measure(0)[0]) } let (m, e) = stat(&x);
            println!("gpu plaq group={} l={l} beta={beta} n={n}: {m:.6} +- {e:.6}   {:.2} ms per pass", if u1 {"u1"} else {"su2"}, t.elapsed().as_secs_f64()*250./n as f64); }
        "cpuplaq" => { let mut s = refc(4, beta, p, c, u1, seed); for _ in 0..500 { s.sweep(a.f("step", 0.4), false); } let mut x = vec![]; for _ in 0..a.u("n", 20000) { s.sweep(a.f("step", 0.4), false); x.push(s.plaq()) } let (m, e) = stat(&x); println!("cpu plaq u1={u1} 4^4 beta={beta}: {m:.6} +- {e:.6}"); }
        // forces with V fixed, 4^4 -> 2^4, two programs
        "cpucon" | "gpucon" => { let mut s = refc(4, beta, p, c, u1, 7); let mut r = Rng::new(99); for x in s.v.iter_mut() { *x = r.near(a.f("rough", 0.5), u1) } for (i, m) in s.m.iter_mut().enumerate() { *m = i%9 != 4 }
            let n = a.u("n", 4000); let mut rows: Vec<Vec<f64>> = vec![vec![]; 257];
            let mut put = |v: &[V4], q: &mut dyn FnMut(usize) -> V4, pl: f64| { for l in 0..64 { let w = mul(q(l), dag(v[l])); for k in 0..4 { rows[4*l+k].push(w[k]) } } rows[256].push(pl) };
            if cmd == "cpucon" { s.r = Rng::new(seed as u64); for _ in 0..200 { s.sweep(a.f("step", 0.3), true); } for _ in 0..n { s.sweep(a.f("step", 0.3), true); let v = s.v.clone(); put(&v, &mut |l| s.q(l/4, l%4), s.plaq()) } }
            else { let mut g = Sim::new(4, 1, 1, beta, p, c, u1, seed); g.classes(vec![(loops(4).into_values().next().unwrap(), 1)]); let v = s.v.clone(); g.put(1, &v); let m: Vec<f32> = s.m.iter().map(|b| *b as u32 as f32).collect(); g.mask(1, &m); g.block(0); for _ in 0..200 { g.sweep(0, 2, true) } for i in 0..n { g.sweep(0, 2, true); if i%50 == 0 { g.block(0) } let q = g.qs(1); let pl = g.measure(0)[0]; put(&v, &mut |l| q[l], pl) } }
            for r in &rows { let (m, e) = stat(r); println!("{m:.7} {e:.7}") } }
        // the constrained update must leave the joint law of (U,V) or (U,V,W) unchanged
        "joint" => { let lev = a.u("levels", 1); let l = a.u("l", 16); let mut s = Sim::new(l, lev, 1, beta, p, c, u1, seed); s.classes(vec![(loops(4).into_values().next().unwrap(), 1)]); let (mut x, mut y): (Vec<Vec<f64>>, Vec<Vec<f64>>) = (vec![vec![]; 6], vec![vec![]; 6]);
            for _ in 0..300 { s.sweep(0, 3, false) }
            for _ in 0..a.u("n", 200) { for _ in 0..5 { s.sweep(0, 3, false) } for i in 0..lev { s.block(i); s.draw(i, true) } joint(&mut s, lev, &mut x); for _ in 0..a.u("inner", 20) { s.sweep(0, 2, true); if lev == 2 { s.sweep(1, 2, true) } } joint(&mut s, lev, &mut y); }
            for i in 0..3*lev+1 { let d: Vec<f64> = x[i].iter().zip(&y[i]).map(|(a, b)| b-a).collect(); let (m, e) = stat(&x[i]); let (dm, de) = stat(&d); println!("{:12} before {m:.6} +- {e:.6}  change {dm:+.6} +- {de:.6}  ({:+.1} sigma)", ["plaq U", "V.Q", "|Q|", "plaq V", "W.Q2", "|Q2|", "plaq W"][i], dm/de) } }
        _ => runs::run(&cmd, &a, beta, p, c, u1, seed) } }
fn joint(s: &mut Sim, lev: usize, x: &mut Vec<Vec<f64>>) { if x.len() < 7 { x.resize(7, vec![]) } x[0].push(s.measure(0)[0]); for i in 1..=lev { let (v, q) = (s.links(i), s.qs(i)); let n = v.len() as f64; x[3*i-2].push(v.iter().zip(&q).map(|(a, b)| dot(*a, *b)).sum::<f64>()/n); x[3*i-1].push(q.iter().map(|a| dot(*a, *a).sqrt()).sum::<f64>()/n); x[3*i].push(s.measure(i)[0]) } }
fn refc(l: usize, beta: f64, p: f64, c: f64, u1: bool, seed: u32) -> cpu::Cpu { let (f, g) = (Geo::new(l), Geo::new(l/2)); let mut r = Rng::new(seed as u64); let u = (0..4*f.v).map(|_| r.near(0.3, u1)).collect(); cpu::Cpu { u, v: vec![[1., 0., 0., 0.]; 4*g.v], m: vec![true; 4*g.v], fine: f, co: g, beta, p, c, u1, r } }
