// Pilot 2: one matrix element <s|M|s'> on the 2^3 slice with both ends fixed. Order: gap x=0->1, sheet 1, gap x=1->0, sheet 0. Finished links must carry the label of s.
include!("net.rs"); include!("small.rs");
fn elem(g: &Graph, fc: &Fac, order: &[usize], c: &[f64], u: &[f64], s1: Key, s0: Key, thr: f64) -> (f64, f64, usize) {
    let np = order.len(); let mut left = vec![0; g.nl]; for &p in order { for &l in &g.plinks[p] { left[l] += 1; } } let mut v: Sh = vec![(s0, 1.0)]; let (mut e, mut mx) = (0.0, 0);
    let f2: f64 = c.iter().map(|x| x * x).sum(); let nrm = f2.powi(2) * if s1 == 0 { 1.0 } else { 4.0 }; let lx = |l: usize| coords(g.lpos[l], &g.dims)[0];
    for (i, &p) in order.iter().enumerate() { let _ = np;
        for &l in &g.plinks[p] { left[l] -= 1; }
        // flux on sheet 1 that the gap 1->0 still has to carry away costs u per unit beyond what s needs. Valid only when all sheet 1 plaquettes are done (i >= 11): before that they can remove flux themselves
        let open1: Vec<(usize, i32)> = if i >= 11 { (0..g.nl).filter(|&l| g.ldir[l] != 0 && lx(l) == 1 && left[l] > 0).map(|l| (l, g.get(s1, l))).collect() } else { vec![] };
        let wt = |k: Key| -> f64 { let mut f = 1.0; for &(l, n) in &open1 { let d = (g.get(k, l) - n).abs(); if d > 0 { f *= u[d as usize]; } } f };
        let r = weight_w(g, fc, p, v, c, thr, &wt); v = r.0; e += r.1 * nrm; mx = mx.max(v.len());
        let done: Vec<(usize, i32)> = g.plinks[p].iter().filter(|&&l| left[l] == 0).map(|&l| (l, g.get(s1, l))).collect(); v.retain(|x| done.iter().all(|&(l, n)| g.get(x.0, l) == n));
    }
    (v.iter().filter(|x| x.0 == s1).map(|x| x.1).sum(), e, mx)
}
fn main() {
    let fc = Fac::new(); let g = Graph::new(&[2, 2, 2], &[true; 3]);
    let mut order: Vec<usize> = (0..g.plaq.len()).collect(); order.sort_by_key(|&p| { let c = coords(g.ppos[p], &g.dims); let t = g.ptype[p]; let gap = t.0 == 0; let st = match (gap, c[0]) { (true, 0) => 0, (false, 1) => 1, (true, 1) => 2, _ => 3 }; (st, if gap { (t.1, c[1] + 2 * c[2]) } else { (0, c[1] + 2 * c[2]) }) });
    let unit = |ls: &[usize]| -> Vec<Key> { let mut l = vec![0i32; g.nl]; for &x in ls { l[x] += 1; } enumerate_fixed(&g, &l) };
    let pz = |a: usize, b: usize, x: usize| (0..g.plaq.len()).find(|&p| g.ptype[p] == (a, b) && g.ppos[p] == x).unwrap();
    for (b, exact) in [(0.8, 1.01068649), (0.94, 1.02121255)] { let u: Vec<f64> = (0..8).map(|k| uu(k, b)).collect(); let c: Vec<f64> = (0..8).map(|k| (k + 1) as f64 * u[k]).collect();
        for thr in [1e-5, 1e-6, 1e-7, 3e-8] { let t = std::time::Instant::now(); let r = elem(&g, &fc, &order, &c, &u, 0, 0, thr); println!("beta {b} thr {thr:.0e} <0|M|0> {:.8} true error {:.1e} bound {:.1e} peak {} {:.2}s", r.0, r.0 - exact, r.1, r.2, t.elapsed().as_secs_f64());
            if thr < 5e-6 && thr > 5e-7 { for (nm, ls) in [("plaquette yz", g.plinks[pz(1, 2, 0)].to_vec()), ("plaquette xy", g.plinks[pz(0, 1, 0)].to_vec()), ("two loops y", vec![g.link[0][1], g.link[2][1], g.link[4][1], g.link[6][1]])] {
                for k in unit(&ls) { let t = std::time::Instant::now(); let r = elem(&g, &fc, &order, &c, &u, k, 0, thr); println!("    <{nm}|M|0> {:.8} bound {:.1e} peak {} {:.2}s", r.0, r.1, r.2, t.elapsed().as_secs_f64()); } } } } }
}
fn enumerate_fixed(g: &Graph, l: &[i32]) -> Vec<Key> { // all networks with given link labels
    let mut out = vec![]; let mut x = vec![0i32; g.ne]; x[..g.nl].copy_from_slice(l);
    fn rec(g: &Graph, e: usize, x: &mut Vec<i32>, out: &mut Vec<Key>) { if e == g.ne { if g.tri.iter().all(|t| { let (a, b, d) = (x[t[0]], x[t[1]], x[t[2]]); (a + b + d) % 2 == 0 && a + b >= d && a + d >= b && b + d >= a }) { out.push(g.pack(x)); } return; }
        let (p, q) = g.vpair[e - g.nl]; let (a, b) = (x[p], x[q]); let mut n = (a - b).abs(); while n <= a + b { x[e] = n; rec(g, e + 1, x, out); n += 2; } }
    rec(g, g.nl, &mut x, &mut out); out }
