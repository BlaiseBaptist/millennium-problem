// Exact values of W(j) = \int prod_l dU_l prod_p chi_{j_p}(U_p) for SU(2) on small cubical complexes.
// Spins are stored as n = 2j. Rationals over i128; overflow aborts the configuration (counted as skipped).
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;
type R<T> = Option<T>;
#[derive(Clone, Copy, PartialEq, Debug)]
struct Q(i128, i128);
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t } a }
impl Q {
    fn new(a: i128, b: i128) -> Q { let g = gcd(a, b).max(1); let s = if b < 0 { -1 } else { 1 }; Q(s * a / g, s * b / g) }
    fn mul(self, o: Q) -> R<Q> { let g = gcd(self.0, o.1).max(1); let h = gcd(o.0, self.1).max(1);
        Some(Q((self.0 / g).checked_mul(o.0 / h)?, (self.1 / h).checked_mul(o.1 / g)?)) }
    fn add(self, o: Q) -> R<Q> { let g = gcd(self.1, o.1); let d = self.1.checked_mul(o.1 / g)?;
        Some(Q::new(self.0.checked_mul(o.1 / g)?.checked_add(o.0.checked_mul(self.1 / g)?)?, d)) }
    fn inv(self) -> Q { Q::new(self.1, self.0) }
    fn neg(self) -> Q { Q(-self.0, self.1) }
    fn f(self) -> f64 { self.0 as f64 / self.1 as f64 }
}
const Z: Q = Q(0, 1);
const O: Q = Q(1, 1);
struct Rng(u64);
impl Rng { fn n(&mut self, k: usize) -> usize { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; ((self.0 >> 11) % k as u64) as usize }
    fn u(&mut self) -> f64 { self.n(1 << 40) as f64 / (1u64 << 40) as f64 } }

// ---------- invariants. leg = (n, forward). forward: D(U); backward: D(U)^{-T}
type Inv = Rc<(Vec<Vec<(Vec<u8>, Q)>>, Vec<Vec<(Vec<u8>, Q)>>)>; // (v_i for the start, G^{-1} w for the end)
fn null(rows: Vec<Vec<Q>>, nc: usize) -> R<Vec<Vec<Q>>> {
    let mut m = rows; let mut piv = vec![]; let mut r = 0;
    for c in 0..nc { let p = match (r..m.len()).find(|&i| m[i][c].0 != 0) { Some(p) => p, None => continue }; m.swap(r, p);
        let iv = m[r][c].inv(); for k in 0..nc { m[r][k] = m[r][k].mul(iv)? }
        for i in 0..m.len() { if i != r && m[i][c].0 != 0 { let f = m[i][c].neg(); for k in 0..nc { let t = m[r][k].mul(f)?; m[i][k] = m[i][k].add(t)? } } }
        piv.push(c); r += 1; }
    let mut out = vec![];
    for c in 0..nc { if piv.contains(&c) { continue } let mut v = vec![Z; nc]; v[c] = O; for (i, &p) in piv.iter().enumerate() { v[p] = m[i][c].neg() } out.push(v) }
    Some(out)
}
fn invs(legs: &[(u8, bool)]) -> R<Vec<Vec<(Vec<u8>, Q)>>> {
    // weight-zero states, annihilated by E
    let mut st: Vec<Vec<u8>> = vec![vec![]];
    for &(n, _) in legs { st = st.into_iter().flat_map(|s| (0..=n).map(move |m| { let mut t = s.clone(); t.push(m); t })).collect() }
    let wt = |s: &Vec<u8>| -> i32 { s.iter().zip(legs).map(|(&m, &(n, f))| { let w = n as i32 - 2 * m as i32; if f { w } else { -w } }).sum() };
    let st: Vec<Vec<u8>> = st.into_iter().filter(|s| wt(s) == 0).collect();
    if st.is_empty() { return Some(vec![]) }
    let mut rows: HashMap<Vec<u8>, Vec<Q>> = HashMap::new();
    for (c, s) in st.iter().enumerate() { for (i, &(n, f)) in legs.iter().enumerate() {
        let m = s[i]; let mut t = s.clone();
        // E e_m = m e_{m-1};  -E^T e_m = -(m+1) e_{m+1}
        let a = if f { if m == 0 { continue } t[i] = m - 1; m as i128 } else { if m == n { continue } t[i] = m + 1; -(m as i128 + 1) };
        let r = rows.entry(t).or_insert_with(|| vec![Z; st.len()]); r[c] = r[c].add(Q(a, 1))?; } }
    let ns = null(rows.into_values().collect(), st.len())?;
    Some(ns.into_iter().map(|v| v.into_iter().enumerate().filter(|x| x.1 .0 != 0).map(|(i, q)| (st[i].clone(), q)).collect()).collect())
}
fn invariants(legs: &[(u8, bool)], cache: &mut HashMap<Vec<(u8, bool)>, Inv>) -> R<Inv> {
    if let Some(x) = cache.get(legs) { return Some(x.clone()) }
    let v = invs(legs)?; let dl: Vec<(u8, bool)> = legs.iter().map(|&(n, f)| (n, !f)).collect(); let w = invs(&dl)?;
    let k = v.len(); assert_eq!(k, w.len());
    // g[a][b] = <w_a, v_b>; P = sum_{ij} v_i (g^{-1})_{ij} w_j
    let mut m = vec![vec![Z; 2 * k]; k];
    for a in 0..k { let h: HashMap<&Vec<u8>, Q> = w[a].iter().map(|x| (&x.0, x.1)).collect();
        for b in 0..k { for (s, q) in &v[b] { if let Some(r) = h.get(s) { m[a][b] = m[a][b].add(q.mul(*r)?)? } } } m[a][k + a] = O; }
    for c in 0..k { let p = (c..k).find(|&i| m[i][c].0 != 0).expect("gram"); m.swap(c, p); let iv = m[c][c].inv(); for j in 0..2 * k { m[c][j] = m[c][j].mul(iv)? }
        for i in 0..k { if i != c && m[i][c].0 != 0 { let f = m[i][c].neg(); for j in 0..2 * k { let t = m[c][j].mul(f)?; m[i][j] = m[i][j].add(t)? } } } }
    let mut e = vec![]; for i in 0..k { let mut h: HashMap<Vec<u8>, Q> = HashMap::new();
        for j in 0..k { for (s, q) in &w[j] { let t = q.mul(m[i][k + j])?; let x = h.entry(s.clone()).or_insert(Z); *x = x.add(t)? } }
        e.push(h.into_iter().filter(|x| x.1 .0 != 0).collect()) }
    let r = Rc::new((v, e)); cache.insert(legs.to_vec(), r.clone()); Some(r)
}
// ---------- sparse tensors
struct T { lab: Vec<usize>, d: HashMap<Vec<u8>, Q> }
fn contract(a: &T, b: &T, cap: usize) -> R<T> {
    let com: Vec<(usize, usize)> = a.lab.iter().enumerate().filter_map(|(i, l)| b.lab.iter().position(|m| m == l).map(|j| (i, j))).collect();
    let fa: Vec<usize> = (0..a.lab.len()).filter(|i| !com.iter().any(|c| c.0 == *i)).collect();
    let fb: Vec<usize> = (0..b.lab.len()).filter(|i| !com.iter().any(|c| c.1 == *i)).collect();
    let mut ix: HashMap<Vec<u8>, Vec<(Vec<u8>, Q)>> = HashMap::new();
    for (k, q) in &b.d { ix.entry(com.iter().map(|c| k[c.1]).collect()).or_default().push((fb.iter().map(|&i| k[i]).collect(), *q)) }
    let mut d: HashMap<Vec<u8>, Q> = HashMap::new();
    for (k, q) in &a.d { let key: Vec<u8> = com.iter().map(|c| k[c.0]).collect();
        if let Some(l) = ix.get(&key) { let p: Vec<u8> = fa.iter().map(|&i| k[i]).collect();
            for (s, r) in l { let mut t = p.clone(); t.extend(s); let v = q.mul(*r)?; let x = d.entry(t).or_insert(Z); *x = x.add(v)?; } if d.len() > cap { return None } } }
    d.retain(|_, q| q.0 != 0);
    Some(T { lab: fa.iter().map(|&i| a.lab[i]).chain(fb.iter().map(|&i| b.lab[i])).collect(), d })
}
// ---------- complexes
struct Cx { sites: Vec<Vec<usize>>, links: Vec<(usize, usize)>, pl: Vec<([(usize, bool); 4], [usize; 4])>, cubes: Vec<Vec<usize>>, planes: Vec<Vec<usize>>, lp: Vec<Vec<(usize, bool)>>, name: Vec<(Vec<usize>, usize, usize)> }
fn build(dims: &[usize], per: bool) -> Cx {
    let d = dims.len(); let ext: Vec<usize> = dims.iter().map(|&n| if per { n } else { n + 1 }).collect();
    let tot: usize = ext.iter().product();
    let co = |mut i: usize| -> Vec<usize> { ext.iter().map(|&e| { let r = i % e; i /= e; r }).collect() };
    let id = |x: &[usize]| -> usize { let mut r = 0; for k in (0..d).rev() { r = r * ext[k] + x[k] } r };
    let up = |x: &[usize], k: usize| -> Option<Vec<usize>> { let mut y = x.to_vec(); y[k] += 1; if y[k] == ext[k] { if per { y[k] = 0 } else { return None } } Some(y) };
    let sites: Vec<Vec<usize>> = (0..tot).map(co).collect();
    let mut links = vec![]; let mut li = HashMap::new();
    for (s, x) in sites.iter().enumerate() { for k in 0..d { if let Some(y) = up(x, k) { li.insert((s, k), links.len()); links.push((s, id(&y))) } } }
    let mut pl = vec![]; let mut pi = HashMap::new(); let mut name = vec![];
    for (s, x) in sites.iter().enumerate() { for a in 0..d { for b in a + 1..d {
        if let (Some(xa), Some(xb)) = (up(x, a), up(x, b)) { let xab = up(&xa, b).unwrap();
            pi.insert((s, a, b), pl.len()); name.push((x.clone(), a, b));
            pl.push(([(li[&(s, a)], true), (li[&(id(&xa), b)], true), (li[&(id(&xb), a)], false), (li[&(s, b)], false)], [s, id(&xa), id(&xab), id(&xb)])) } } } }
    let mut cubes = vec![];
    for (s, x) in sites.iter().enumerate() { for a in 0..d { for b in a + 1..d { for c in b + 1..d {
        if let (Some(xa), Some(xb), Some(xc)) = (up(x, a), up(x, b), up(x, c)) {
            cubes.push(vec![pi[&(s, a, b)], pi[&(id(&xc), a, b)], pi[&(s, a, c)], pi[&(id(&xb), a, c)], pi[&(s, b, c)], pi[&(id(&xa), b, c)]]) } } } } }
    let mut planes = vec![]; if per { for a in 0..d { for b in a + 1..d { for (_, x) in sites.iter().enumerate() { if x[a] == 0 && x[b] == 0 {
        planes.push(name.iter().enumerate().filter(|(_, n)| n.1 == a && n.2 == b && (0..d).all(|k| k == a || k == b || n.0[k] == x[k])).map(|t| t.0).collect()) } } } } }
    let mut lp = vec![vec![]; links.len()]; for (i, p) in pl.iter().enumerate() { for &(l, f) in &p.0 { lp[l].push((i, f)) } }
    Cx { sites, links, pl, cubes, planes, lp, name }
}
type Cache = HashMap<Vec<(u8, bool)>, Inv>;
fn legs(c: &Cx, n: &[u8], l: usize) -> Vec<(u8, bool)> { c.lp[l].iter().filter(|x| n[x.0] > 0).map(|x| (n[x.0], x.1)).collect() }
fn amp(c: &Cx, n: &[u8], ca: &mut Cache, cap: usize) -> R<Q> {
    let mut vt: Vec<T> = vec![];
    for s in 0..c.sites.len() {
        let mut ts: Vec<T> = vec![];
        for (l, &(a, b)) in c.links.iter().enumerate() { if a != s && b != s { continue }
            let lg = legs(c, n, l); if lg.is_empty() { continue }
            let iv = invariants(&lg, ca)?; if iv.0.is_empty() { return Some(Z) }
            let side = if a == s { &iv.0 } else { &iv.1 };
            // labels: plaquette corner at s = plaquette id; intertwiner = 10^6 + link
            let mut lab: Vec<usize> = c.lp[l].iter().filter(|x| n[x.0] > 0).map(|x| x.0).collect(); lab.push(1_000_000 + l);
            let mut d = HashMap::new(); for (i, v) in side.iter().enumerate() { for (k, q) in v { let mut k = k.clone(); k.push(i as u8); d.insert(k, *q); } }
            ts.push(T { lab, d }); }
        if ts.is_empty() { continue }
        vt.push(red(ts, cap)?); }
    if vt.is_empty() { return Some(O) }
    let t = red(vt, cap)?; assert!(t.lab.is_empty()); Some(*t.d.values().next().unwrap_or(&Z))
}
fn red(mut ts: Vec<T>, cap: usize) -> R<T> {
    let mut cur = ts.swap_remove(0);
    while !ts.is_empty() { let (i, _) = ts.iter().enumerate().max_by_key(|(_, t)| { let c = t.lab.iter().filter(|l| cur.lab.contains(l)).count() as i64; 3 * c - t.lab.len() as i64 }).unwrap();
        let t = ts.swap_remove(i); cur = contract(&cur, &t, cap)?; }
    Some(cur)
}
fn show(c: &Cx, n: &[u8]) -> String { (0..n.len()).filter(|&i| n[i] > 0).map(|i| format!("{}{}{}:{}", c.name[i].0.iter().map(|x| x.to_string()).collect::<String>(), ["x", "y", "z", "t"][c.name[i].1], ["x", "y", "z", "t"][c.name[i].2], n[i])).collect::<Vec<_>>().join(" ") }
// spin-1/2 surface: (max link degree, Euler number with one vertex per link circle, F)
fn euler(c: &Cx, on: &[u8]) -> (usize, i64, usize) {
    let mut e = 0; let mut mx = 0; for l in 0..c.links.len() { let k = c.lp[l].iter().filter(|x| on[x.0] > 0).count(); mx = mx.max(k); if k > 0 { e += 1 } }
    let f = on.iter().filter(|&&x| x > 0).count(); if mx > 2 { return (mx, 0, f) }
    let mut v = 0i64; let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; c.sites.len()];
    for (p, q) in c.pl.iter().enumerate() { if on[p] > 0 { for i in 0..4 { adj[q.1[i]].push((q.0[(i + 3) % 4].0, q.0[i].0)) } } }
    for a in &adj { let mut rest = a.clone(); while let Some((s, mut x)) = rest.pop() { while x != s { let i = rest.iter().position(|r| r.0 == x || r.1 == x).unwrap(); let r = rest.swap_remove(i); x = if r.0 == x { r.1 } else { r.0 } } v += 1; } }
    (mx, v - e as i64 + f as i64, f)
}
fn main() {
    let mut ca: Cache = HashMap::new(); let cap = 3_000_000;
    println!("== checks");
    let c = build(&[1, 1, 1], false); for n in 1..=3u8 { println!("cube 2j={n}: {:?}  expected 1/{}", amp(&c, &[n; 6], &mut ca, cap), (n as i128 + 1).pow(4)) }
    let c = build(&[2, 1, 1], false); let sh = c.cubes[0].iter().find(|p| c.cubes[1].contains(p)).unwrap();
    for (a, b, s) in [(1u8, 1u8, 2u8), (2, 2, 2), (1, 2, 1), (1, 1, 1)] { let mut n = vec![0; c.pl.len()]; for &p in &c.cubes[0] { n[p] = a } for &p in &c.cubes[1] { n[p] = b } n[*sh] = s;
        println!("two cubes {a} {b} shared {s}: {:?} expected 1/{} (0 if not admissible)", amp(&c, &n, &mut ca, cap), ((a as i128 + 1) * (b as i128 + 1)).pow(4)) }
    let c = build(&[2, 2], true); for n in 1..=3u8 { println!("flat torus 2x2 2j={n}: {:?} expected 1/{}", amp(&c, &[n; 4], &mut ca, cap), (n as i128 + 1).pow(4)) }

    if std::env::args().nth(1).is_none() { println!("== 1. spin-1/2 surfaces in 4D boxes, at most two plaquettes per link");
    for dims in [[1usize, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1, 1]] { let c = build(&dims, false); // all of them, Gray code over independent cubes
        let mut ind: Vec<usize> = vec![]; let mut bas: Vec<(u64, u64)> = vec![]; assert!(c.pl.len() <= 128);
        let mask = |q: &Vec<usize>| { let mut m = (0u64, 0u64); for &p in q { if p < 64 { m.0 |= 1 << p } else { m.1 |= 1 << (p - 64) } } m };
        let lead = |m: (u64, u64)| if m.1 != 0 { 127 - m.1.leading_zeros() } else { 63 - m.0.leading_zeros() };
        for (i, q) in c.cubes.iter().enumerate() { let mut m = mask(q); loop { if m == (0, 0) { break } match bas.iter().find(|b| lead(**b) == lead(m)) { Some(b) => { m.0 ^= b.0; m.1 ^= b.1 } None => { bas.push(m); ind.push(i); break } } } }
        let mut on = vec![0u8; c.pl.len()]; let mut deg = vec![0i32; c.links.len()]; let mut bad = 0i32; let (mut odd, mut ok) = (0u64, 0u64); let mut best = (999, vec![]);
        for g in 1u64..1 << ind.len() { for &p in &c.cubes[ind[g.trailing_zeros() as usize]] { on[p] ^= 1; let s = if on[p] > 0 { 1 } else { -1 };
                for &(l, _) in &c.pl[p].0 { if deg[l] > 2 { bad -= 1 } deg[l] += s; if deg[l] > 2 { bad += 1 } } }
            if bad == 0 { ok += 1; let (_, x, f) = euler(&c, &on); if x % 2 != 0 { odd += 1; if f < best.0 { best = (f, on.clone()) } } } }
        println!("box {:?}: all 2^{} surfaces, {} with degree <= 2, {} with odd Euler number", dims, ind.len(), ok, odd);
        if odd > 0 { println!("  smallest F={} W={:?}: {}", best.0, amp(&c, &best.1, &mut ca, cap), show(&c, &best.1)) } }
    let mut r = Rng(88172645463325252);
    for dims in [[2usize, 2, 2, 1], [2, 2, 2, 2]] { let c = build(&dims, false); let t0 = Instant::now(); let mut best = (999usize, vec![], 0i64);
        while t0.elapsed().as_secs_f64() < 12.0 { let mut on = vec![0u8; c.pl.len()]; let mut e0 = 0.0;
            for st in 0..6000 { let temp = 2.5 * (1.0 - st as f64 / 6000.0) + 0.15; let q = &c.cubes[r.n(c.cubes.len())]; for &p in q { on[p] ^= 1 }
                let mut e = 0.0; for l in 0..c.links.len() { let k = c.lp[l].iter().filter(|x| on[x.0] > 0).count(); if k > 2 { e += 1.5 * (k - 2) as f64 } } e += 0.25 * on.iter().map(|&x| x as f64).sum::<f64>();
                let (mx, x, _) = euler(&c, &on); if mx <= 2 && x % 2 == 0 { e += 3.0 }
                if r.u() < ((e0 - e) / temp).exp() { e0 = e; if mx <= 2 && x % 2 != 0 { let f = on.iter().filter(|&&x| x > 0).count(); if f < best.0 { best = (f, on.clone(), x) } } } else { for &p in q { on[p] ^= 1 } } } }
        if best.0 < 999 { println!("box {:?}, annealing: odd surface F={} chi={} W={:?}\n  {}", dims, best.0, best.2, amp(&c, &best.1, &mut ca, cap), show(&c, &best.1)) } else { println!("box {:?}, annealing: none found", dims) } }

    }
    let mut r = Rng(88172645463325252);
    println!("== 2. random admissible spins (2j <= max); signs of W; smallest negative by number of plaquettes");
    let only = std::env::args().nth(1).is_some(); // any argument: integer spins only
    let jobs: Vec<(&str, Vec<usize>, bool)> = vec![("cube", vec![1, 1, 1], false), ("box 2x1x1", vec![2, 1, 1], false), ("box 2x2x1", vec![2, 2, 1], false), ("box 2x2x2", vec![2, 2, 2], false),
        ("torus 2x2x2", vec![2, 2, 2], true), ("torus 2x2x3", vec![2, 2, 3], true), ("hypercube", vec![1, 1, 1, 1], false), ("two hypercubes", vec![2, 1, 1, 1], false)];
    for (nm, dims, per) in jobs { let c = build(&dims, per); for (mxs, secs) in if only { [(2u8, 3.0), (4, 5.0)].to_vec() } else { [(1u8, 2.0), (2, 5.0), (3, 4.0)].to_vec() } {
        let t0 = Instant::now(); let mut n = vec![0u8; c.pl.len()]; let (mut p, mut m, mut z, mut sk) = (0, 0, 0, 0); let mut best: (usize, Vec<u8>, Q) = (999, vec![], Z); let mut seen = HashSet::new(); let mut it = 0u64;
        while t0.elapsed().as_secs_f64() < secs && it < 3_000_000 { it += 1; let old = n.clone();
            let set: &Vec<usize> = if per && r.n(6) == 0 { &c.planes[r.n(c.planes.len())] } else { &c.cubes[r.n(c.cubes.len())] };
            let k = if only { 2 } else { 1 + r.n(2.min(mxs as usize)) as i32 }; let mut ok = true;
            for &q in set { let a = n[q] as i32; let lo = (a - k).abs(); let ch = (a.min(k) + 1) as usize; let v = lo + 2 * r.n(ch) as i32; if v > mxs as i32 { ok = false; break } n[q] = v as u8 }
            if ok { let ls: HashSet<usize> = set.iter().flat_map(|&q| c.pl[q].0.iter().map(|x| x.0)).collect(); for l in ls { let lg = legs(&c, &n, l); if !lg.is_empty() { match invariants(&lg, &mut ca) { Some(i) if !i.0.is_empty() => {} _ => { ok = false; break } } } } }
            if !ok { n = old; continue } if !seen.insert(n.clone()) { continue }
            match amp(&c, &n, &mut ca, 100_000) { None => sk += 1, Some(w) => if w.0 > 0 { p += 1 } else if w.0 == 0 { z += 1 } else { m += 1; let f = n.iter().filter(|&&x| x > 0).count(); if f < best.0 { best = (f, n.clone(), w) } } } }
        println!("{nm}, 2j<={mxs}: distinct {} positive {p} zero {z} NEGATIVE {m} skipped {sk}", seen.len());
        if m > 0 { println!("  F={} W={}/{} = {:.3e}: {}", best.0, best.2 .0, best.2 .1, best.2.f(), show(&c, &best.1)) } } }
}
