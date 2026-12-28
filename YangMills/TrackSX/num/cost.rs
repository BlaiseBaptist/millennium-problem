include!("net.rs"); include!("vec.rs");
fn main() {
    let a: Vec<f64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (b, thr, ecut) = (a[0], a[1], a[2] as i32);
    let g = Graph::new(&[2, 2, 2], &[true; 3]); let fc = Fac::new(); let c: Vec<f64> = (0..8).map(|n| (n + 1) as f64 * uu(n, b)).collect();
    // order: gap x=0->1, sheet x=1, gap x=1->0, sheet x=0; inside a gap by position, so that links finish early
    let np = g.plaq.len(); let mut order: Vec<usize> = (0..np).collect();
    order.sort_by_key(|&p| { let c = coords(g.ppos[p], &g.dims); let t = g.ptype[p]; let gap = t.0 == 0; let stage = match (gap, c[0]) { (true, 0) => 0, (false, 1) => 1, (true, 1) => 2, _ => 3 }; (stage, if gap { (t.1, c[1] + 2 * c[2]) } else { (0, c[1] + 2 * c[2]) }) });
    let th = a[3]; let ut: Vec<f64> = (0..8).map(|n| uu(n, b).powf(th / 2.0)).collect(); let uh: Vec<f64> = (0..8).map(|n| uu(n, b).sqrt()).collect(); let base = (g.nl * 3 + (g.ne - g.nl) * 2) as u32; let pl = |t: (usize, usize)| match t { (0, 1) => 0, (0, 2) => 1, _ => 2 };
    let mut left = vec![4i32; g.nl]; let mut v = SV::unit(0); let mut err = 0.0; let t0 = std::time::Instant::now(); let mut mx = 0;
    for (i, &p) in order.iter().enumerate() {
        let t = g.ptype[p]; let cc = coords(g.ppos[p], &g.dims); let tag = if cc[t.0] == 0 && cc[t.1] == 0 { 1u128 << (base + pl(t)) } else { 0 };
        let open: Vec<usize> = (0..g.nl).filter(|&l| left[l] > if g.plinks[p].contains(&l) { 1 } else { 0 }).collect(); let wt = |k: Key| -> f64 { let mut f = 1.0; for &l in &open { f *= ut[g.get(k, l) as usize]; } f };
        let (mut w, e) = weight_vec(&g, &fc, p, v, &c, tag, thr, &wt); err += e; for &l in &g.plinks[p] { left[l] -= 1; }
        let fin: Vec<usize> = (0..g.nl).filter(|&l| left[l] == 0).collect(); let newf: Vec<usize> = fin.iter().cloned().filter(|l| g.plinks[p].contains(l)).collect(); let n0 = w.len();
        w.s = par(NS, |s| { let mut x = w.s[s].clone(); for q in x.iter_mut() { let mut f = 1.0; for &l in &newf { f *= uh[g.get(q.0, l) as usize]; } q.1 *= f; } x.retain(|q| q.1.abs() * wt(q.0) >= thr); x.retain(|&(k, _)| fin.iter().map(|&l| g.get(k, l)).sum::<i32>() <= ecut); x });
        if a.len() > 4 || i == 23 || w.len() > 3000000 { println!("step {i:2} plaq {:?} finished links {:2} states {n0} -> {} norm2 {:.4} err {err:.1e} {:.1}s", g.ptype[p], fin.len(), w.len(), w.norm2(), t0.elapsed().as_secs_f64()); } mx = mx.max(n0); v = w;
    }
    println!("thr {thr:.0e} theta {th} peak states {mx} time {:.1}", t0.elapsed().as_secs_f64());
    let mut by = vec![(0usize, 0.0, 0.0); ecut as usize + 1]; let m = (1u128 << base) - 1; let mut tot: HashMap<Key, f64> = HashMap::new(); for s in &v.s { for &(k, x) in s { *tot.entry(k & m).or_insert(0.0) += x; } }
    for (&k, &x) in &tot { let e = (0..g.nl).map(|l| g.get(k, l)).sum::<i32>() as usize; let kk: f64 = (0..g.nl).map(|l| uu(g.get(k, l) as usize, b)).product(); by[e].0 += 1; by[e].1 += x * x / kk; by[e].2 += x * x; }
    for (e, x) in by.iter().enumerate() { if x.0 > 0 { println!("E={e}: states {} sum M^2 {:.8} sum k M^2 {:.8e}", x.0, x.1, x.2); } }
}
