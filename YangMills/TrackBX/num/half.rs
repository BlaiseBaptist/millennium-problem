// Track BX. Matrix elements <s|M|s'> on the 2^3 slice by halves. After net.rs, core.rs.
// side 0: gap x=0->1 and sheet x=1 act on s; side 1: gap x=1->0 and sheet x=0 act on s'. Links of the gap end with the labels of the other state.
pub struct Slice { pub g: Graph, pub ord: [Vec<usize>; 2], pub tag: Vec<Key>, pub xl: [Vec<usize>; 2] }
pub fn slice() -> Slice { let g = Graph::new(&[2, 2, 2], &[true; 3]); let np = g.plaq.len(); let f = |t: (usize, usize), c: [usize; 3]| (0..np).find(|&p| g.ptype[p] == t && g.ppos[p] == index(&c, &g.dims)).unwrap();
    let side = |x: usize| -> Vec<usize> { vec![f((0, 1), [x, 0, 0]), f((0, 1), [x, 1, 0]), f((0, 2), [x, 0, 0]), f((0, 2), [x, 0, 1]), f((0, 2), [x, 1, 0]), f((0, 2), [x, 1, 1]), f((0, 1), [x, 0, 1]), f((0, 1), [x, 1, 1]),
        f((1, 2), [1 - x, 0, 0]), f((1, 2), [1 - x, 1, 0]), f((1, 2), [1 - x, 0, 1]), f((1, 2), [1 - x, 1, 1])] };
    let tag = (0..np).map(|p| { let c = coords(g.ppos[p], &g.dims); let (a, b) = g.ptype[p]; if c[a] == 0 && c[b] == 0 { 1u128 << (a + b - 1) } else { 0 } }).collect(); // bit 0: plane 01, bit 1: 02, bit 2: 12
    let xl = [0, 1].map(|x| (0..g.nl).filter(|&l| g.ldir[l] == 0 && coords(g.lpos[l], &g.dims)[0] == x).collect()); let ord = [side(0), side(1)]; Slice { g, ord, tag, xl } }
pub struct Half { pub v: Vecb, pub err: f64, pub nrm: f64, pub peak: usize }
pub struct Tabs { gap: Vec<Tab>, sh: Vec<Tab>, w: Wt }
pub fn tabs(w: &Wt) -> Tabs { let wh: Vec<f64> = (0..NTH).map(|i| w.whole(0, 2.0 * theta(i))).collect(); let s0 = w.whole(0, 0.0);
    Tabs { gap: (0..8).map(|i| tab(w, 2.0, &(0..NTH).map(|q| wh[q].powi(7 - i) * s0.powi(4) * UP).collect::<Vec<_>>())).collect(), sh: (0..4).map(|i| tab(w, 0.0, &vec![s0.powi(3 - i) * UP; NTH])).collect(), w: w.clone() } }
pub fn half(sl: &Slice, fc: &Fac, tb: &Tabs, side: usize, s: Key, target: &[i32], thr: f64) -> Half {
    let g = &sl.g; let mut left = vec![0; g.nl]; for &p in &sl.ord[side][..8] { for &l in &g.plinks[p] { left[l] += 1; } } let mut open: Vec<(usize, i32)> = sl.xl[side].iter().cloned().zip(target.iter().cloned()).collect();
    let mut v: Vecb = vec![Ent { k: s, a: 1.0, r: 0.0 }]; let (mut err, mut peak) = (0.0, 0);
    for i in 0..12 { let p = sl.ord[side][i]; let t = if i < 8 { &tb.gap[i] } else { &tb.sh[i - 8] }; let r = act(g, fc, p, v, &tb.w, t, &open, sl.tag[p], thr); v = r.0; err += r.1; peak = peak.max(v.len());
        if i < 8 { for &l in &g.plinks[p] { left[l] -= 1; } let fin: Vec<(usize, i32)> = open.iter().cloned().filter(|x| left[x.0] == 0).collect(); if !fin.is_empty() { v.retain(|x| fin.iter().all(|&(l, n)| g.get(x.k, l) == n)); open.retain(|x| left[x.0] > 0); } } }
    let nrm = norm(&v); err += radn(&v); Half { nrm, err, peak, v } }
// all eight twisted elements: M_m = sum over tags (-1)^(m.tag) <A_ta|B_tb>. Returns values and one common error bound.
pub fn join(a: &Half, b: &Half) -> ([f64; 8], f64) { let (x, y) = (&a.v, &b.v); let (mut i, mut j) = (0, 0); let mut t = [0.0; 8]; let mut n = 0.0;
    while i < x.len() && j < y.len() { let (p, q) = (x[i].k >> 3, y[j].k >> 3); if p < q { i += 1; } else if q < p { j += 1; } else { let mut i2 = i; while i2 < x.len() && x[i2].k >> 3 == p { i2 += 1; } let mut j2 = j; while j2 < y.len() && y[j2].k >> 3 == p { j2 += 1; }
        for u in i..i2 { for w in j..j2 { t[((x[u].k ^ y[w].k) & 7) as usize] += x[u].a * y[w].a; n += 1.0; } } i = i2; j = j2; } }
    let mut m = [0.0; 8]; for z in 0..8usize { for q in 0..8usize { m[z] += if (z & q).count_ones() % 2 == 1 { -t[q] } else { t[q] }; } }
    // rounding: every product and partial sum is bounded by 8 |A||B|
    (m, ((a.err * b.nrm + a.nrm * b.err + a.err * b.err) + (n + 100.0) * EPS * 8.0 * a.nrm * b.nrm) * UP) }
pub fn labels(g: &Graph, k: Key, ls: &[usize]) -> Vec<i32> { ls.iter().map(|&l| g.get(k, l)).collect() }
pub fn elem(sl: &Slice, fc: &Fac, tb: &Tabs, s: Key, s2: Key, thr: f64) -> ([f64; 8], f64, usize) { let a = half(sl, fc, tb, 0, s, &labels(&sl.g, s2, &sl.xl[0]), thr); let b = half(sl, fc, tb, 1, s2, &labels(&sl.g, s, &sl.xl[1]), thr); let r = join(&a, &b); (r.0, r.1, a.peak.max(b.peak)) }
