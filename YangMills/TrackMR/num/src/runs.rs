// Production runs. Every mode prints plain text; analysis in analyse.py.
use crate::{lat::*, sim::Sim, Args}; use std::{fmt::Write as _, io::Write as _, time::Instant};
const NT: usize = 3;
pub fn par<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> { let k = std::sync::atomic::AtomicUsize::new(0); let out = std::sync::Mutex::new(Vec::with_capacity(n));
    std::thread::scope(|s| { for _ in 0..NT { s.spawn(|| loop { let i = k.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break } let r = f(i); out.lock().unwrap().push((i, r)); }); } });
    let mut o = out.into_inner().unwrap(); o.sort_by_key(|x| x.0); o.into_iter().map(|x| x.1).collect() }
fn solve(a: &[Vec<f64>], b: &[f64]) -> Vec<f64> { let n = b.len(); let mut m: Vec<Vec<f64>> = (0..n).map(|i| { let mut r = a[i].clone(); r.push(b[i]); r }).collect();
    for i in 0..n { let p = (i..n).max_by(|&x, &y| m[x][i].abs().total_cmp(&m[y][i].abs())).unwrap(); m.swap(i, p); for j in 0..n { if j != i { let f = m[j][i]/m[i][i]; let ri = m[i].clone(); for k in i..=n { m[j][k] -= f*ri[k] } } } } (0..n).map(|i| m[i][n]/m[i][i]).collect() }

/// normal equations of the force fit for one group of links
#[derive(Clone)] pub struct Ne { a: Vec<Vec<f64>>, b: Vec<f64>, s: f64, n: f64, noise: f64, vg: Vec<f64> }
impl Ne { fn new(n: usize) -> Ne { Ne { a: vec![vec![0.; n]; n], b: vec![0.; n], s: 0., n: 0., noise: 0., vg: vec![0.; n] } }
    fn add(&mut self, o: &Ne, w: f64) { for i in 0..self.b.len() { self.vg[i] += w*o.vg[i]; self.b[i] += w*o.b[i]; for j in 0..self.b.len() { self.a[i][j] += w*o.a[i][j] } } self.s += w*o.s; self.n += w*o.n; self.noise += w*o.noise }
    fn fit(&self, set: &[usize]) -> Vec<f64> { solve(&set.iter().map(|&i| set.iter().map(|&j| self.a[i][j]).collect()).collect::<Vec<_>>(), &set.iter().map(|&i| self.b[i]).collect::<Vec<_>>()) }
    /// noise-free squared residual over squared force, b holds the mean of the two halves
    fn res(&self, set: &[usize], k: &[f64]) -> f64 { let mut r = self.s; for (x, &i) in set.iter().enumerate() { r -= 2.*k[x]*self.b[i]; for (y, &j) in set.iter().enumerate() { r += k[x]*k[y]*self.a[i][j] } } r/self.s } }
fn sgn(x: f64) -> f64 { x.signum()*x.abs().sqrt() }

pub fn make_v(s: &mut Sim, kind: &str, r: &mut Rng, geo: &Geo) -> Vec<V4> { // typical V from a thermal U, then changed
    let t = s.top(); for i in 0..t { s.block(i); s.draw(i, true) } let mut v = s.links(t); let u1 = s.u1;
    match kind { "typ" => {}
        "haar" => for x in v.iter_mut() { *x = r.haar(u1) },
        "flip" => for x in v.iter_mut() { if r.u() < 0.1 { *x = sc(*x, -1.) } },
        "noise" => for x in v.iter_mut() { *x = mul(r.near(0.5, u1), *x) },
        "cold" => for x in v.iter_mut() { *x = [1., 0., 0., 0.] },
        // abelian field with plaquette angle pi/2 in the planes (0,1) and (2,3)
        "flux" => for i in 0..geo.v { let x = geo.x(i); let h = std::f64::consts::FRAC_PI_2; let a = [0., h*x[0] as f64, 0., h*x[2] as f64]; for m in 0..4 { v[4*i+m] = [a[m].cos(), 0., 0., a[m].sin()] } },
        _ => panic!() }
    s.put(t, &v); v }

pub fn run(cmd: &str, a: &Args, beta: f64, p: f64, c: f64, u1: bool, seed: u32) {
    let l = a.u("l", 16); let or = a.u("or", 2); let t0 = Instant::now(); let mut rng = Rng::new(1000+seed as u64); let kind = a.s("kind", "typ"); let therm = a.u("therm", 400);
    let tag = format!("group={} beta={beta} p={p} c={c} l={l} seed={seed} kind={kind}", if u1 {"u1"} else {"su2"});
    match cmd {
    // (A) force of the blocked action and its fit
    "force" => { let st = a.u("steps", 1); let mut s = Sim::new(l, st, 2, beta, p, c, u1, seed); let g = Geo::new(l >> st); let nb = g.nb(); let mut bs = Basis::new(a.u("maxlen", 8)); let nb0 = bs.n(); let fs = if a.u("fat", 0) == 1 { fats() } else { vec![] }; for f in &fs { bs.names.push(f.name()) } let nop = bs.n(); let (nv, n) = (a.u("nv", 4), a.u("n", 100)); let sub = a.f("sub", 1.);
        let sm = a.s("save", ""); let mut groups: Vec<Ne> = vec![]; let mut mf = [0.; 2]; for _ in 0..therm { s.sweep(0, 3, false) }
        for iv in 0..nv { for _ in 0..a.u("gap", 40) { s.sweep(0, 3, false) } let keep = s.links(0); let kd = if kind == "mix" { ["typ", "haar", "flip", "noise"][iv%4] } else { &kind }; let v = make_v(&mut s, kd, &mut rng, &g);
            for h in 0..2 { s.clear(h); for _ in 0..if kd == "typ" { a.u("eq", 40) } else { 300 } { s.csweep(or) } for i in 0..n { s.csweep(or); s.acc(h); if i%64 == 63 { s.refresh() } } s.g.submit(); }
            let (f1, f2) = (s.slot(0), s.slot(1)); let pl = Basis::plaq(&v, &nb); mf[0] += pl.iter().sum::<f64>()/pl.len() as f64; mf[1] += f1.iter().map(|x| x[0]).sum::<f64>()/(n*f1.len()) as f64;
            let fg = par(fs.len(), |i| fs[i].grad(&v, &nb)); let mut pick = Rng::new(5); let ls: Vec<usize> = (0..f1.len()).filter(|_| pick.u() < sub).collect(); let nblk = 8;
            groups.extend(par(nblk, |b| { let mut e = Ne::new(nop); let mut gr = vec![[0.; 4]; nop]; let mut t = vec![[0.; 3]; nop]; for &i in &ls[b*ls.len()/nblk..(b+1)*ls.len()/nblk] { bs.grad(&v, &nb, &pl, i/4, i%4, &mut gr[..nb0]); for (k, f) in fg.iter().enumerate() { gr[nb0+k] = f[i] } let vd = dag(v[i]);
                for x in 0..nop { let w = mul(gr[x], vd); t[x] = [w[1], w[2], w[3]]; e.vg[x] += w[0] } let nn = 1./n as f64;
                for k in 0..3 { let (x, y) = (f1[i][k+1]*nn, f2[i][k+1]*nn); e.s += x*y; e.noise += (x-y)*(x-y)/4.; for i in 0..nop { e.b[i] += t[i][k]*(x+y)/2.; for j in 0..=i { e.a[i][j] += t[i][k]*t[j][k] } } } e.n += 1.; }
                for i in 0..nop { for j in 0..i { e.a[j][i] = e.a[i][j] } } e }));
            s.put(0, &keep); }
        let mut tot = Ne::new(nop); for g in &groups { tot.add(g, 1.) }
        println!("# force steps={st} {tag} nv={nv} n={n} links={} coarse_plaq={:.4} p<VQ>={:.3} rms_force={:.4} noise={:.4} time={:.0}s", tot.n, mf[0]/nv as f64, mf[1]/nv as f64, (tot.s/tot.n).sqrt(), (tot.noise/tot.n).sqrt(), t0.elapsed().as_secs_f64());
        if kind == "typ" { let ng = groups.len() as f64; let w = if u1 {1.} else {3.}; println!("Schwinger-Dyson <g.F>/<{w} V.g>-1 for loops: {}", (0..bs.nl).map(|x| { let r = |t: &Ne| t.b[x]/(w*t.vg[x])-1.; let j: Vec<f64> = groups.iter().map(|g| { let mut t = tot.clone(); t.add(g, -1.); r(&t) }).collect(); let m = j.iter().sum::<f64>()/ng; format!("{:+.4}({:.4})", r(&tot), ((ng-1.)/ng*j.iter().map(|x| (x-m).powi(2)).sum::<f64>()).sqrt()) }).collect::<Vec<_>>().join(" ")) }
        if u1 { return u1fit(&tot, &bs, &groups) }
        let kf = a.s("load", ""); if kf != "" { for line in std::fs::read_to_string(&kf).unwrap().lines() { let w: Vec<&str> = line.split_whitespace().collect(); if w[0] != "K" { continue } let set: Vec<usize> = w[2].split(',').map(|x| x.parse().unwrap()).collect(); let k: Vec<f64> = w[3].split(',').map(|x| x.parse().unwrap()).collect();
            println!("fixed n={:2} rho={:.4}", set.len(), sgn(tot.res(&set, &k))) } }
        report(&tot, &bs, &groups, &sm) }
    // (A) law of single coarse links along geodesics
    "osc" => { let nd = a.u("nt", 12); let mut s = Sim::new(l, 1, 2, beta, p, c, u1, seed); let g = Geo::new(l/2); let nb = g.nb(); let bs = Basis::new(8); let nop = bs.n(); let n = a.u("n", 300); let st = a.u("step", 4);
        for _ in 0..therm { s.sweep(0, 3, false) } let v0 = make_v(&mut s, &kind, &mut rng, &g); let mu = a.u("mu", 0);
        let ls: Vec<usize> = (0..g.v).filter(|&i| g.x(i).iter().all(|x| x%st == 0)).map(|i| 4*i+mu).collect();
        let sets: Vec<(Vec<usize>, Vec<f64>)> = std::fs::read_to_string(a.s("load", "")).unwrap().lines().filter(|l| l.starts_with("K ")).map(|l| { let w: Vec<&str> = l.split_whitespace().collect(); (w[2].split(',').map(|x| x.parse().unwrap()).collect(), w[3].split(',').map(|x| x.parse().unwrap()).collect()) }).collect();
        // start at the top of the model density: V0 along the plaquette staple
        let base: Vec<V4> = ls.iter().map(|&i| { let mut j = [0.; 4]; bs.staples(&v0, &nb, i/4, i%4, &mut |_, len, r| if len == 4 { addto(&mut j, r, 1.) }); unit(j) }).collect();
        let dir: Vec<V4> = ls.iter().map(|_| { let h = rng.haar(false); let t = (1.-h[0]*h[0]).sqrt(); if u1 { [0., 0., 0., 1.] } else { [0., h[1]/t, h[2]/t, h[3]/t] } }).collect();
        println!("# osc {tag} links={} nt={nd} n={n} models={:?}", ls.len(), sets.iter().map(|s| s.0.len()).collect::<Vec<_>>());
        for k in 0..=nd { let t = std::f64::consts::PI*k as f64/nd as f64; let mut v = v0.clone(); for (x, &i) in ls.iter().enumerate() { v[i] = mul([t.cos(), t.sin()*dir[x][1], t.sin()*dir[x][2], t.sin()*dir[x][3]], base[x]) } s.put(1, &v);
            for h in 0..2 { s.clear(h); s.block(0); for _ in 0..a.u("eq", 60) { s.sweep(0, or, true) } for i in 0..n { s.sweep(0, or, true); s.acc(h); if i%64 == 63 { s.block(0) } } s.g.submit() }
            let (f1, f2) = (s.slot(0), s.slot(1)); let pl = Basis::plaq(&v, &nb);
            for (x, &i) in ls.iter().enumerate() { let d = dir[x]; let pr = |q: V4| q[1]*d[1]+q[2]*d[2]+q[3]*d[3]; let mut gr = vec![[0.; 4]; nop]; bs.grad(&v, &nb, &pl, i/4, i%4, &mut gr);
                let gp: Vec<f64> = gr.iter().map(|q| pr(mul(*q, dag(v[i])))).collect(); let mut o = format!("O {x} {t:.4} {:.5} {:.5}", pr(f1[i])/n as f64, pr(f2[i])/n as f64);
                for (st, kk) in &sets { write!(o, " {:.5}", st.iter().zip(kk).map(|(&a, k)| gp[a]*k).sum::<f64>()).unwrap() } println!("{o}") } }
        println!("# time {:.0}s", t0.elapsed().as_secs_f64()) }
    // range of the blocked action: Cov(G_l, G_m | V)
    "hess" => { let sp = a.u("steps", 1); let mut s = Sim::new(l, sp, 1, beta, p, c, u1, seed); let g = Geo::new(l >> sp); let n = a.u("n", 2000); for _ in 0..therm { s.sweep(0, 3, false) } let v = make_v(&mut s, &kind, &mut rng, &g); for _ in 0..if kind == "typ" {40} else {300} { s.csweep(or) }
        let nl = 4*g.v; let st = a.u("step", 4); let ls: Vec<usize> = (0..g.v).filter(|&i| g.x(i).iter().all(|x| x%st == 0)).flat_map(|i| (0..4).map(move |m| 4*i+m)).take(a.u("nl", 64)).collect(); let nc = if u1 {1} else {3}; let off = if u1 {3} else {1};
        let nb = 2; let mut cov = vec![vec![0f64; nl*nc*nc*ls.len()]; nb]; let mut mean = vec![vec![0f64; nl*nc]; nb]; let per = n/nb;
        for b in 0..nb { for i in 0..per { s.csweep(or); if i%64 == 63 { s.refresh() } let q = s.qs(sp); let gg: Vec<f64> = (0..nl).flat_map(|i| { let w = mul(q[i], dag(v[i])); (0..nc).map(move |k| p*w[k+off]) }).collect();
                for (m, x) in mean[b].iter_mut().zip(&gg) { *m += x/per as f64 } let ch = nl*nc*nc; let cb = std::sync::Mutex::new(cov[b].chunks_mut(ch).enumerate().collect::<Vec<_>>());
                std::thread::scope(|t| { for _ in 0..NT { t.spawn(|| loop { let Some((x, r)) = cb.lock().unwrap().pop() else { break }; for k in 0..nc { let y = gg[ls[x]*nc+k]/per as f64; for (o, z) in r[k*nl*nc..(k+1)*nl*nc].iter_mut().zip(&gg) { *o += y*z } } }); } }); } }
        let mut h = std::collections::BTreeMap::<(usize, usize), (f64, f64, f64)>::new(); let lc = l >> sp; let half = lc/2;
        let get = |b: usize, x: usize, k: usize, j: usize| cov[b][x*nl*nc*nc+k*nl*nc+j]-mean[b][ls[x]*nc+k]*mean[b][j];
        for x in 0..ls.len() { let (y0, m0) = (g.x(ls[x]/4), ls[x]%4); for m in 0..nl { let y = g.x(m/4); let mut d = [0i64; 4]; for k in 0..4 { d[k] = (2*((y[k]+lc-y0[k])%lc) as i64 + (m%4 == k) as i64 - (m0 == k) as i64 + 2*half as i64).rem_euclid(2*lc as i64)-2*half as i64 }
            if m == ls[x] { continue } let (mut ab, mut na) = (0., 0.); for k in 0..nc { for e in 0..nc { let (u, w) = (get(0, x, k, m*nc+e), get(1, x, k, m*nc+e)); ab += u*w; na += (u-w)*(u-w)/4.; } }
            let r2 = d.iter().map(|a| (a*a) as usize).sum::<usize>(); let e = h.entry((r2, (m%4 == m0) as usize)).or_default(); e.0 += 1.; e.1 += ab; e.2 += na; } }
        println!("# hess steps={sp} {tag} n={n} base links={} : distance (between link centres), parallel, pairs per link, rms Hessian entry (Frobenius), its noise", ls.len()); for ((r2, pa), (k, ab, na)) in h { println!("H {:.3} {pa} {:.1} {:.5} {:.5}", (r2 as f64).sqrt()/2., k/ls.len() as f64, sgn(ab/k), (na/k).sqrt()/k.sqrt().sqrt()) } println!("# time {:.0}s", t0.elapsed().as_secs_f64()) }
    // (B1) operators on all levels
    "mcrg" => { let lev = a.u("levels", 3); let mut s = Sim::new(l, lev, 1, beta, p, c, u1, seed); let all: Vec<(Vec<u8>, Vec<Vec<u8>>)> = [4, 6, 8].iter().flat_map(|&n| loops(n)).collect(); let f = |c: &[u8]| all.iter().find(|x| x.0 == c).unwrap().1.clone();
        let (pq, r, ch, be) = (f(&[0,1,4,5]), f(&[0,0,1,4,4,5]), f(&[0,1,2,4,5,6]), f(&[0,1,2,4,6,5]));
        s.classes(vec![(pq.clone(), 1), (r.clone(), 1), (ch, 1), (be, 1), (pq.clone(), 2), (pq, 3), (f(&[0,0,1,1,4,4,5,5]), 1), (r, 2), (f(&[0,0,0,1,4,4,4,5]), 1), (f(&[0,1,2,3,4,5,6,7]), 1)]); let (n, nbin) = (a.u("n", 10000), 40); let no = 10;
        for _ in 0..therm { s.sweep(0, 3, false) } println!("# mcrg {tag} levels={lev} n={n} bins={nbin}: bin, level, then means (10), cov same level (10x10), cov with level-1 (10x10, first index coarse)"); let sep = a.u("sep", 2);
        let vol: Vec<f64> = (0..=lev).map(|i| s.l[i].pow(4) as f64).collect();
        for b in 0..nbin { let nn = n/nbin; let mut x: Vec<Vec<Vec<f64>>> = vec![vec![]; lev+1]; for _ in 0..nn { for _ in 0..sep { s.sweep(0, 3, false) } for i in 0..=lev { if i > 0 { s.block(i-1); s.draw(i-1, true) } let m = s.measure(i); x[i].push(m) } }
            for i in 0..=lev { let m: Vec<Vec<f64>> = x.iter().map(|y| (0..no).map(|k| y.iter().map(|z| z[k]).sum::<f64>()/nn as f64).collect()).collect(); let cv = |i: usize, j: usize, k: usize, e: usize| x[i].iter().zip(&x[j]).map(|(u, w)| (u[k]-m[i][k])*(w[e]-m[j][e])).sum::<f64>()/(nn-1) as f64*vol[j];
                let mut o = format!("M {b} {i}"); for k in 0..no { write!(o, " {:.8e}", m[i][k]).unwrap() } for k in 0..no { for e in 0..no { write!(o, " {:.5e}", cv(i, i, k, e)).unwrap() } } for k in 0..no { for e in 0..no { write!(o, " {:.5e}", if i > 0 { cv(i, i-1, k, e) } else { 0. }).unwrap() } } println!("{o}"); } std::io::stdout().flush().unwrap() }
        println!("# time {:.0}s", t0.elapsed().as_secs_f64()) }
    // (B) one-step gain in the rms-force norm: dS'(V) = E[dS(U)|V], so its force on V_l is Cov(dS, G_l | V)
    "gain" => { let mut s = Sim::new(l, 1, 1, beta, p, c, u1, seed); let (gf, gc) = (Geo::new(l), Geo::new(l/2)); let nbf = gf.nb(); let bs = Basis::new(8); let (nc, off) = if u1 {(1, 3)} else {(3, 1)}; let (n, nv) = (a.u("n", 40000), a.u("nv", 6));
        let nm = ["L4:xyXY", "L6:xxyXXY", "L6:xyzXYZ", "L6:xyzXZY", "P^2", "P^3", "L8:xxyyXXYY", "R^2 (6-loops)", "L8:xxxyXXXY", "L8:xyztXYZT"]; let ix: Vec<usize> = nm.iter().map(|x| bs.names.iter().position(|y| y == x).unwrap()).collect(); let no = 10;
        let all: Vec<(Vec<u8>, Vec<Vec<u8>>)> = [4, 6, 8].iter().flat_map(|&n| loops(n)).collect(); let nml = |x: &str| { let k = bs.names.iter().position(|y| y == x).unwrap(); let cs: Vec<Vec<u8>> = { let b8 = x[3..].bytes().map(|b| b"xyztXYZT".iter().position(|q| *q == b).unwrap() as u8).collect::<Vec<u8>>(); vec![b8] }; let _ = k; all.iter().find(|y| y.0 == cs[0]).unwrap().1.clone() };
        let cl: Vec<(Vec<Vec<u8>>, usize)> = nm.iter().map(|x| match *x { "P^2" => (nml("L4:xyXY"), 2), "P^3" => (nml("L4:xyXY"), 3), "R^2 (6-loops)" => ([nml("L6:xxyXXY"), nml("L6:xyzXYZ"), nml("L6:xyzXZY")].concat(), 2), y => (nml(y), 1) }).collect(); let cnt: Vec<f64> = cl.iter().map(|x| (x.0.len()*gf.v) as f64).collect(); s.classes(cl);
        println!("# gain {tag} n={n} nv={nv}: config, then fine matrix (10x10), coarse matrix (10x10), its noise (diagonal)"); for _ in 0..therm { s.sweep(0, 3, false) }
        for iv in 0..nv { for _ in 0..200 { s.sweep(0, 3, false) } let u = s.links(0); let pl = Basis::plaq(&u, &nbf); let mut fm = vec![0.; no*no];
            for q in par(16, |b| { let mut o = vec![0.; no*no]; let mut gr = vec![[0.; 4]; bs.n()]; for i in b*4*gf.v/16..(b+1)*4*gf.v/16 { bs.grad(&u, &nbf, &pl, i/4, i%4, &mut gr); let t: Vec<V4> = ix.iter().map(|&x| mul(gr[x], dag(u[i]))).collect(); for x in 0..no { for y in 0..no { for k in off..off+nc { o[x*no+y] += t[x][k]*t[y][k]/(4*gf.v) as f64 } } } } o }) { for (a, b) in fm.iter_mut().zip(&q) { *a += b } }
            let v = make_v(&mut s, &kind, &mut rng, &gc); let nl = v.len(); let per = n/2; let mut cv = vec![vec![0f64; no*nl*nc]; 2]; for _ in 0..100 { s.csweep(or) }
            for h in 0..2 { let mut sm = vec![0.; no]; let mut gm = vec![0.; nl*nc]; let mut s0: Vec<f64> = vec![]; let _ = nl;
                for i in 0..per { s.csweep(or); if i%64 == 63 { s.refresh() } let q = s.qs(1); let m: Vec<f64> = s.measure(0).iter().zip(&cnt).map(|(a, b)| a*b).collect(); if i == 0 { s0 = m.clone() }
                    let g: Vec<f64> = (0..nl).flat_map(|i| { let w = mul(q[i], dag(v[i])); (0..nc).map(move |k| p*w[k+off]) }).collect(); for x in 0..no { let d = (m[x]-s0[x])/per as f64; sm[x] += d; for (o, y) in cv[h][x*nl*nc..(x+1)*nl*nc].iter_mut().zip(&g) { *o += d*y } } for (o, y) in gm.iter_mut().zip(&g) { *o += y/per as f64 } }
                for x in 0..no { for j in 0..nl*nc { cv[h][x*nl*nc+j] -= sm[x]*gm[j] } } }
            let mut o = format!("G {iv}"); for x in fm { write!(o, " {x:.6e}").unwrap() } for x in 0..no { for y in 0..no { let r = |x: usize| x*nl*nc..(x+1)*nl*nc; let t = cv[0][r(x)].iter().zip(&cv[1][r(y)]).map(|(a, b)| a*b).sum::<f64>() + cv[1][r(x)].iter().zip(&cv[0][r(y)]).map(|(a, b)| a*b).sum::<f64>(); write!(o, " {:.6e}", t/2./nl as f64).unwrap() } }
            for x in 0..no { let r = x*nl*nc..(x+1)*nl*nc; write!(o, " {:.4e}", cv[0][r.clone()].iter().zip(&cv[1][r]).map(|(a, b)| (a-b)*(a-b)/4.).sum::<f64>()/nl as f64).unwrap() } println!("{o}"); std::io::stdout().flush().unwrap(); s.put(0, &u) }
        println!("# time {:.0}s", t0.elapsed().as_secs_f64()) }
    // (B2) influence of outside coarse links on the plaquettes of a box of free coarse links
    "infl" => { let mut s = Sim::new(l, 1, 1, beta, p, c, u1, seed); let lc = l/2; let g = Geo::new(lc); let nbt = g.nb(); let nbox = a.u("box", 4); let n = a.u("n", 2000); let nv = a.u("nv", 4); let nc = if u1 {1} else {3}; let off = if u1 {3} else {1};
        let inb = |i: usize| { let x = g.x(i/4); x.iter().all(|&c| c < nbox) }; // a link belongs to its base site
        let m: Vec<f32> = (0..4*g.v).map(|i| if inb(i) {0.} else {1.}).collect(); for _ in 0..therm { s.sweep(0, 3, false) }
        // outside links at distance one of the box
        let near = |i: usize| { let x = g.x(i/4); !inb(i) && x.iter().all(|&c| c <= nbox || c == lc-1) }; let ys: Vec<usize> = (0..4*g.v).filter(|&i| near(i)).collect();
        // plaquettes with at least one free link
        let mut ps = vec![]; for i in 0..g.v { let mut k = 0; for x in 0..4 { for y in x+1..4 { let e = [4*i+x, 4*i+y, 4*nbt[8*i+x] as usize+y, 4*nbt[8*i+y] as usize+x]; if e.iter().any(|&q| inb(q)) { ps.push((6*i+k, i, x, y)) } k += 1; } } }
        println!("# infl {tag} box={nbox} n={n} nv={nv} outside links={} plaquettes={}", ys.len(), ps.len());
        for iv in 0..nv { s.mask(1, &vec![1f32; 4*g.v]); for _ in 0..a.u("gap", 40) { s.sweep(0, 3, false) } let keep = s.links(0); let v = make_v(&mut s, &kind, &mut rng, &g); s.mask(1, &m); s.block(0); for _ in 0..if kind == "typ" {40} else {300} { s.sweep(0, or, true) }
            let (np, ny) = (ps.len(), ys.len()*nc); let per = n/2; let mut cov = vec![vec![0f32; np*ny]; 2]; let mut mz = vec![vec![0f64; np]; 2]; let mut z2 = vec![0f64; np]; let mut my = vec![vec![0f64; ny]; 2]; let mut cur = 0.; let mut vg = 0.;
            for h in 0..2 { let mut bz: Vec<Vec<f32>> = vec![]; let mut by: Vec<Vec<f32>> = vec![];
                for i in 0..per { s.sweep(0, or, true); if i%64 == 63 { s.block(0) } s.draw(0, false); let w = s.links(1); let q = s.qs(1); let pl = Basis::plaq(&w, &nbt); let z: Vec<f32> = ps.iter().map(|x| pl[x.0] as f32).collect();
                    let y: Vec<f32> = ys.iter().flat_map(|&i| { let w = mul(q[i], dag(v[i])); cur += p*w[0]; (0..nc).map(move |k| (p*w[k+off]) as f32) }).collect();
                    for (a, b) in mz[h].iter_mut().zip(&z) { *a += *b as f64/per as f64 } for (a, b) in z2.iter_mut().zip(&z) { *a += (*b as f64).powi(2)/n as f64 } for (a, b) in my[h].iter_mut().zip(&y) { *a += *b as f64/per as f64; vg += (*b as f64).powi(2) } bz.push(z); by.push(y); }
                // subtract means, then the product
                for r in 0..per { for (a, b) in bz[r].iter_mut().zip(&mz[h]) { *a -= *b as f32 } for (a, b) in by[r].iter_mut().zip(&my[h]) { *a -= *b as f32 } }
                let cb = std::sync::Mutex::new(cov[h].chunks_mut(ny).enumerate().collect::<Vec<_>>()); std::thread::scope(|t| { for _ in 0..NT { t.spawn(|| loop { let Some((x, r)) = cb.lock().unwrap().pop() else { break }; for k in 0..per { let f = bz[k][x]/per as f32; for (o, e) in r.iter_mut().zip(&by[k]) { *o += f*e } } }); } }); }
            let ncov = (n*ys.len()) as f64; let mg = my[0].iter().zip(&my[1]).map(|(a, b)| a*b).sum::<f64>()/ys.len() as f64; let curv = cur/ncov-(vg/ncov-mg)/nc as f64; let mv = 1./curv.max(0.1).sqrt(); // typical move of a coarse link
            // cells z: the largest normalized shift over its plaquettes, squared by the product of halves
            let mut acc = std::collections::BTreeMap::<usize, (f64, f64, f64)>::new(); let mut chi = vec![0.; ys.len()]; let mut tot = 0.;
            let r2 = |i: usize, j: usize| { let (x, y) = (g.x(i), g.x(j)); (0..4).map(|k| { let d = (x[k] as i64-y[k] as i64).rem_euclid(lc as i64); d.min(lc as i64-d).pow(2) as usize }).sum::<usize>() };
            let mut byc: std::collections::BTreeMap<usize, Vec<usize>> = Default::default(); for (k, x) in ps.iter().enumerate() { if x.1 < g.v && g.x(x.1).iter().all(|&c| c < nbox) { byc.entry(x.1).or_default().push(k) } }
            for (yi, &y) in ys.iter().enumerate() { for (&z, pk) in &byc { let (mut best, mut no) = (0f64, 0f64); for &k in pk { let var = z2[k]-(0.5*(mz[0][k]+mz[1][k])).powi(2); let (mut u, mut w) = (0., 0.); for e in 0..nc { let (a, b) = (cov[0][k*ny+yi*nc+e] as f64, cov[1][k*ny+yi*nc+e] as f64); u += a*b; w += (a-b)*(a-b)/4.; } best += mv*mv*u/var/pk.len() as f64; no += mv*mv*w/var/pk.len() as f64; }
                let e = acc.entry(r2(y/4, z)).or_default(); e.0 += 1.; e.1 += best; e.2 += no; chi[yi] += 0.; tot += best } }
            println!("V {iv} move={mv:.3} curvature={curv:.3} sum_of_squares={:.5}", tot/ys.len() as f64); for (d, (k, x, no)) in acc { println!("I {iv} {d} {:.2} {:.6} {:.6}", k/ys.len() as f64, x/k, no/k) } s.put(0, &keep); std::io::stdout().flush().unwrap() }
        println!("# time {:.0}s", t0.elapsed().as_secs_f64()) }
    _ => panic!("{cmd}") } }
fn report(tot: &Ne, bs: &Basis, groups: &[Ne], save: &str) { let nop = bs.n(); let mut set: Vec<usize> = vec![]; let mut out = String::new(); let ng = groups.len() as f64;
    while set.len() < nop { let best = (0..nop).filter(|i| !set.contains(i)).map(|i| { let mut s = set.clone(); s.push(i); let k = tot.fit(&s); (tot.res(&s, &k), i) }).filter(|x| x.0.is_finite()).min_by(|a, b| a.0.total_cmp(&b.0)); let Some((r, i)) = best else { break }; set.push(i); let k = tot.fit(&set);
        let jk: Vec<f64> = groups.iter().map(|g| { let mut t = tot.clone(); t.add(g, -1.); sgn(t.res(&set, &t.fit(&set))) }).collect(); let m = jk.iter().sum::<f64>()/ng; let e = ((ng-1.)/ng*jk.iter().map(|x| (x-m).powi(2)).sum::<f64>()).sqrt();
        if set.len() <= 12 || set.len()%4 == 0 || set.len() == nop { println!("n={:2} +{:14} rho={:.4} +- {:.4}", set.len(), bs.names[i], sgn(r), e) }
        if [1, 2, 3, 4, 7, 12, 20, 30, 40, nop].contains(&set.len()) { writeln!(out, "K {} {} {}", set.len(), set.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","), k.iter().map(|x| format!("{x:.6}")).collect::<Vec<_>>().join(",")).unwrap(); } }
    let k = tot.fit(&set[..7.min(set.len())]); println!("couplings(7) {}", set.iter().zip(&k).map(|(i, k)| format!("{}={k:.4}", bs.names[*i])).collect::<Vec<_>>().join(" ")); if save != "" { std::fs::write(save, out).unwrap() } }
fn u1fit(tot: &Ne, bs: &Basis, groups: &[Ne]) { report(tot, bs, groups, "") }
