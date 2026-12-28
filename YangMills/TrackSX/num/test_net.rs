include!("net.rs");
type V = HashMap<Key, f64>;
fn ap(g: &Graph, f: &Fac, p: usize, v: &V) -> V { let mut o = V::new(); for (&k, &a) in v { chi(g, f, p, k, &mut |l, x| { *o.entry(l).or_insert(0.0) += a * x; }); } o.retain(|_, x| x.abs() > 1e-13); o }
fn sub(a: &V, b: &V) -> f64 { let mut s = 0.0; for (k, x) in a { let y = b.get(k).unwrap_or(&0.0); s += (x - y) * (x - y); } for (k, y) in b { if !a.contains_key(k) { s += y * y; } } s.sqrt() }
fn dot(a: &V, b: &V) -> f64 { a.iter().map(|(k, x)| x * b.get(k).unwrap_or(&0.0)).sum() }
fn main() {
    let f = Fac::new(); let mut r = 88172645463325252u64; let mut rnd = |m: usize| { r ^= r << 13; r ^= r >> 7; r ^= r << 17; (r >> 20) as usize % m };
    for (n, per) in [(vec![2, 2], vec![true, true]), (vec![4, 2], vec![true, true]), (vec![2, 4], vec![false, true]), (vec![2, 2, 2], vec![false; 3]), (vec![2, 2, 2], vec![true; 3]), (vec![2, 2, 3], vec![true; 3].into_iter().enumerate().map(|(i, _)| i != 0).collect()), (vec![2, 2], vec![false; 2])] {
        let g = Graph::new(&n, &per); let np = g.plaq.len(); println!("{n:?} {per:?}: links {} edges {} plaquettes {}", g.nl, g.ne, np);
        let (mut worst, mut wn) = (0.0f64, 0.0f64);
        for _ in 0..40 { let mut v = V::from([(0u128, 1.0)]); for _ in 0..4 { v = ap(&g, &f, rnd(np), &v); }
            let (p, q) = (rnd(np), rnd(np)); let a = ap(&g, &f, p, &ap(&g, &f, q, &v)); let b = ap(&g, &f, q, &ap(&g, &f, p, &v)); let nv = dot(&v, &v).sqrt();
            worst = worst.max(sub(&a, &b) / nv); wn = wn.max(dot(&ap(&g, &f, p, &v), &ap(&g, &f, p, &v)).sqrt() / nv);
            let w = V::from([(0u128, 1.0)]); let x = dot(&ap(&g, &f, p, &v), &w); let y = dot(&v, &ap(&g, &f, p, &w)); worst = worst.max((x - y).abs()); }
        println!("  commutator and symmetry defect {worst:.1e}, largest |chi v|/|v| {wn:.4} (<= 2)");
        // closed surfaces: sheet of one plane, and a 3-cube
        if n.len() >= 2 && per[0] && per[1] { let ps: Vec<usize> = (0..np).filter(|&p| g.ptype[p] == (0, 1) && g.ppos[p] < n[0] * n[1]).collect(); let mut v = V::from([(0u128, 1.0)]); for &p in &ps { v = ap(&g, &f, p, &v); } println!("  sheet of {} plaquettes: {:.12} = 2^{:.6}", ps.len(), v.get(&0).unwrap_or(&0.0), v.get(&0).unwrap_or(&1.0).log2()); }
        if n.len() == 3 { let c = |a: [usize; 3]| index(&a, &n); let want = [(c([0, 0, 0]), (0, 1)), (c([0, 0, 1]), (0, 1)), (c([0, 0, 0]), (0, 2)), (c([0, 1, 0]), (0, 2)), (c([0, 0, 0]), (1, 2)), (c([1, 0, 0]), (1, 2))];
            let mut v = V::from([(0u128, 1.0)]); for (x, t) in want { let p = (0..np).find(|&p| g.ppos[p] == x && g.ptype[p] == t).unwrap(); v = ap(&g, &f, p, &v); } println!("  cube: {:.12} (1/16 = 0.0625)", v[&0]); }
    }
}
