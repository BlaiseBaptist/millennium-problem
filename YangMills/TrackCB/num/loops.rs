// Track CB: loop equations and Gram matrices for SU(2) Wilson loops on Z^4 (or Z^d).
// W(C) = <1/2 tr U_C>, averaged over the hypercubic group. Action beta sum_p (1/2 tr U_p).
// A path is a list of steps +-1..+-4. usage: loops DIM LEVELS MAXLEN OUT  (text output, read by sdp.py)
use std::collections::HashMap;
use std::io::Write;
type P = Vec<i8>;
fn red(p: &[i8]) -> P {
    let mut o: P = Vec::with_capacity(p.len());
    for &s in p { if o.last() == Some(&-s) { o.pop(); } else { o.push(s) } }
    o
}
fn inv(p: &[i8]) -> P { p.iter().rev().map(|s| -s).collect() }
fn cat(a: &[i8], b: &[i8]) -> P { let mut c = a.to_vec(); c.extend_from_slice(b); c }
/// canonical closed loop up to cyclic shift, reversal and signed permutations of the axes
pub fn canon(p: &[i8]) -> P {
    let mut q = red(p);
    let (mut i, mut j) = (0, q.len());
    while j - i >= 2 && q[i] == -q[j - 1] { i += 1; j -= 1; }
    q = q[i..j].to_vec();
    let n = q.len();
    if n == 0 { return q; }
    let r = inv(&q);
    let mut best: P = vec![];
    for w in [&q, &r] {
        for st in 0..n {
            let mut map = [0i8; 5]; let mut nx = 1i8; let mut c: P = Vec::with_capacity(n);
            for k in 0..n {
                let s = w[(st + k) % n]; let a = s.unsigned_abs() as usize;
                if map[a] == 0 { map[a] = nx * s.signum(); nx += 1; }
                c.push(map[a] * s.signum());
            }
            if best.is_empty() || c < best { best = c; }
        }
    }
    best
}
#[derive(Default)]
struct Tab { id: HashMap<P, usize>, list: Vec<P>, memo: HashMap<P, usize> }
impl Tab {
    fn get(&mut self, p: &[i8]) -> usize {
        let r = red(p);
        if let Some(&i) = self.memo.get(&r) { return i; }
        let c = canon(&r);
        let n = self.list.len();
        let i = *self.id.entry(c.clone()).or_insert(n);
        if i == n { self.list.push(c); }
        self.memo.insert(r, i); i
    }
}
fn extent(p: &[i8]) -> i32 {
    let (mut x, mut lo, mut hi) = ([0i32; 5], [0i32; 5], [0i32; 5]);
    for s in p { let a = s.unsigned_abs() as usize; x[a] += s.signum() as i32; lo[a] = lo[a].min(x[a]); hi[a] = hi[a].max(x[a]); }
    (0..5).map(|a| hi[a] - lo[a]).max().unwrap()
}
/// Schwinger-Dyson equation of the loop c at the edge of its step k. (const terms, beta terms)
/// sum const*W + beta*sum bterm*W = 0
fn sd(c: &[i8], k: usize, dim: i8) -> (Vec<(P, f64)>, Vec<(P, f64)>) {
    let n = c.len();
    // rotate so that step k is first and forward
    let c: P = (0..n).map(|i| c[(k + i) % n]).collect();
    let e = c[0]; let a = e.unsigned_abs() as usize;
    let mut pos = vec![[0i32; 5]]; for s in &c { let mut x = *pos.last().unwrap(); x[s.unsigned_abs() as usize] += s.signum() as i32; pos.push(x); }
    let (p0, p1) = (pos[0], pos[1]); let _ = a;
    // insertion points: forward traversal: after the step, sign +; backward: before the step, sign -
    let mut ins: Vec<(usize, f64)> = vec![];
    for i in 0..n {
        if pos[i] == p0 && pos[i + 1] == p1 { ins.push((i + 1, 1.0)); }
        if pos[i] == p1 && pos[i + 1] == p0 { ins.push((i, -1.0)); }
    }
    let (mut t0, mut t1) = (vec![], vec![]);
    t0.push((c.clone(), -3.0 * ins.len() as f64));
    for x in 0..ins.len() { for y in x + 1..ins.len() {
        let (i, si) = ins[x]; let (j, sj) = ins[y];
        let aa = c[i..j].to_vec(); let bb = cat(&c[j..], &c[..i]);
        // 2 * sum_a 1/2 tr(A is_a B is_a) = -(2 W(AB) + 4 W(A B^-1))
        t0.push((cat(&aa, &bb), -2.0 * si * sj)); t0.push((cat(&aa, &inv(&bb)), -4.0 * si * sj));
    } }
    for m in 1..=dim { if m == e.abs() { continue; } for s in [m, -m] {
        // plaquette based at p1 whose last step is the edge: from p1 go s, -e, -s, e
        let pl = [s, -e, -s, e];
        for &(i, si) in &ins {
            let f = cat(&c[i..], &c[..i]);
            t1.push((cat(&f, &pl), -0.5 * si)); t1.push((cat(&f, &inv(&pl)), 0.5 * si));
        }
    } }
    (t0, t1)
}
fn grow(a: &[i8], dim: i8) -> Vec<P> {
    // replace one edge U by staple S or by U S^-1 U
    let mut o = vec![];
    for i in 0..a.len() { let e = a[i]; for m in 1..=dim { if m == e.abs() { continue; } for s in [m, -m] {
        let st = [s, e, -s];
        o.push(red(&cat(&cat(&a[..i], &st), &a[i + 1..])));
        let mut d = a[..=i].to_vec(); d.extend(inv(&st)); d.extend(&a[i..]); o.push(red(&d));
    } } }
    o
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dim: i8 = a[1].parse().unwrap(); let lev: usize = a[2].parse().unwrap();
    let maxlen: usize = a[3].parse().unwrap();
    let mut out = std::io::BufWriter::new(std::fs::File::create(&a[4]).unwrap());
    let mut t = Tab::default(); t.get(&[]);
    let plaq = t.get(&[1, 2, -1, -2]); assert_eq!(plaq, 1);
    // edge family
    let mut set: HashMap<P, usize> = HashMap::new(); let mut fam: Vec<(P, usize)> = vec![(vec![1], 0)]; set.insert(vec![1], 0);
    let mut i0 = 0;
    for l in 1..=lev { let i1 = fam.len(); for i in i0..i1 { for g in grow(&fam[i].0.clone(), dim) {
        if g.len() <= maxlen && !set.contains_key(&g) { set.insert(g.clone(), fam.len()); fam.push((g, l)); } } } i0 = i1; }
    let n = fam.len();
    writeln!(out, "FAM {}", n).unwrap();
    for (p, l) in &fam { writeln!(out, "{} {}", l, p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap(); }
    // group: signed permutations of transverse axes, times reversal
    let tr: Vec<i8> = (2..=dim).collect(); let k = tr.len();
    let mut perms: Vec<Vec<i8>> = vec![vec![]];
    for _ in 0..k { perms = perms.iter().flat_map(|p| tr.iter().filter(|x| !p.iter().any(|y| y.abs() == **x)).flat_map(|x| [*x, -*x]).map(|x| { let mut q = p.clone(); q.push(x); q }).collect::<Vec<_>>()).collect(); }
    writeln!(out, "GRP {}", perms.len() * 2).unwrap();
    for rev in [false, true] { for g in &perms {
        let act = |p: &P| -> P { let mut q: P = p.iter().map(|&s| if s.abs() == 1 { s } else { g[(s.abs() - 2) as usize] * s.signum() }).collect();
            if rev { q = q.iter().rev().map(|&s| if s.abs() == 1 { s } else { -s }).collect(); } q };
        writeln!(out, "{}", fam.iter().map(|(p, _)| set[&act(p)].to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    } }
    writeln!(out, "GRAM").unwrap();
    for i in 0..n { let mut s = String::new(); for j in 0..n { let id = if j == i { 0 } else { t.get(&cat(&fam[i].0, &inv(&fam[j].0))) }; s.push_str(&id.to_string()); s.push(' '); } writeln!(out, "{}", s).unwrap(); }
    // loop equations with all loops known
    let nv = t.list.len(); let mut ne = 0;
    writeln!(out, "EQS").unwrap();
    for v in 1..nv { let c = t.list[v].clone(); let mut seen: Vec<Vec<(usize, i64, i64)>> = vec![];
        if extent(&c) > 3 { continue; }
        for k in 0..c.len() { let (t0, t1) = sd(&c, k, dim);
            if t0.iter().chain(&t1).any(|(p, _)| extent(p) > 3) { continue; }
            let mut m: HashMap<usize, (f64, f64)> = HashMap::new(); let mut ok = true;
            for (p, x) in t0.iter() { match t.id.get(&canon(p)) { Some(&i) if i < nv => m.entry(i).or_default().0 += x, _ => { ok = false; break } } }
            if ok { for (p, x) in t1.iter() { match t.id.get(&canon(p)) { Some(&i) if i < nv => m.entry(i).or_default().1 += x, _ => { ok = false; break } } } }
            if !ok { continue; }
            let mut r: Vec<(usize, i64, i64)> = m.into_iter().map(|(i, (a, b))| (i, (2.0 * a) as i64, (2.0 * b) as i64)).filter(|x| x.1 != 0 || x.2 != 0).collect(); r.sort();
            if r.is_empty() || seen.contains(&r) { continue; }
            writeln!(out, "{}", r.iter().map(|x| format!("{} {} {}", x.0, x.1, x.2)).collect::<Vec<_>>().join(" ")).unwrap(); ne += 1; seen.push(r);
        } }
    writeln!(out, "VARS {}", nv).unwrap();
    for p in &t.list[..nv] { writeln!(out, "{}", p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap(); }
    eprintln!("family {} loops {} equations {}", n, nv, ne);
}
