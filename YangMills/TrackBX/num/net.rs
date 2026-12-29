// Track BX, copy of TrackSX/num/net.rs with a label width and three tag bits. Spin network engine for SU(2) lattice gauge fields on small slices (any dimension 1..3, each direction open or periodic).
// States: labels n = 2j on links and on the inner edges of a trivalent splitting of each vertex. Orthonormal in L2(SU(2)^links / gauge).
// chi_half(plaquette) acts by recoupling: product over the trivalent vertices on the loop of a closed 6j factor.
// Included by the programs of this track with include!("net.rs").
use std::collections::HashMap;
pub type Key = u128;
#[derive(Clone, Copy, Debug)] pub struct Step { a: usize, b: usize, c: usize, flip: bool } // from edge a to edge b, spectator c (NONE = trivial), flip: spectator side of the next edge
pub const NONE: usize = usize::MAX;
#[derive(Clone)] pub struct Graph { pub nl: usize, pub ne: usize, pub tri: Vec<[usize; 3]>, pub plaq: Vec<Vec<Step>>, pub ptype: Vec<(usize, usize)>, pub plinks: Vec<[usize; 4]>,
    pub vpair: Vec<(usize, usize)>, pub ldir: Vec<usize>, pub lpos: Vec<usize>, pub ppos: Vec<usize>, pub dims: Vec<usize>, pub per: Vec<bool>, pub link: Vec<Vec<usize>>, pub shift: Vec<u32>, pub mask: Vec<u128> }
pub fn coords(mut i: usize, n: &[usize]) -> Vec<usize> { n.iter().map(|&k| { let r = i % k; i /= k; r }).collect() }
pub fn index(c: &[usize], n: &[usize]) -> usize { let mut s = 0; for k in (0..n.len()).rev() { s = s * n[k] + c[k]; } s }
impl Graph {
    pub fn new(n: &[usize], per: &[bool]) -> Graph { Graph::wide(n, per, 3) }
    pub fn wide(n: &[usize], per: &[bool], lb: u32) -> Graph {
        let d = n.len(); let nv: usize = n.iter().product();
        let nb = |v: usize, m: usize| -> Option<usize> { let mut c = coords(v, n); c[m] += 1; if c[m] == n[m] { if per[m] { c[m] = 0 } else { return None } } Some(index(&c, n)) };
        let mut link = vec![vec![NONE; d]; nv]; let mut ldir = vec![]; let mut lpos = vec![];
        for v in 0..nv { for m in 0..d { if nb(v, m).is_some() { link[v][m] = ldir.len(); ldir.push(m); lpos.push(v); } } }
        let nl = ldir.len(); let mut ne = nl; let mut tri: Vec<[usize; 3]> = vec![]; let mut vpair = vec![];
        // at each vertex: path tables leg -> leg
        let mut paths: Vec<HashMap<(usize, usize), Vec<(usize, usize, usize, bool)>>> = vec![]; // (in, out, spectator, side)
        for v in 0..nv {
            let mut br: Vec<(usize, Option<usize>)> = vec![]; // branch edge, trivalent vertex joining two legs
            for m in 0..d {
                let p = link[v][m]; let mut c = coords(v, n); let q = if c[m] > 0 { c[m] -= 1; link[index(&c, n)][m] } else if per[m] { c[m] = n[m] - 1; link[index(&c, n)][m] } else { NONE };
                match (p != NONE, q != NONE) { (true, true) => { vpair.push((p, q)); tri.push([p, q, ne]); br.push((ne, Some(tri.len() - 1))); ne += 1; }
                    (true, false) => br.push((p, None)), (false, true) => br.push((q, None)), _ => {} }
            }
            let mut pt: HashMap<(usize, usize), Vec<(usize, usize, usize, bool)>> = HashMap::new();
            let mut center = None;
            if br.len() == 3 { tri.push([br[0].0, br[1].0, br[2].0]); center = Some(tri.len() - 1); }
            if br.len() == 2 { // identify the two branch edges
                match (br[0].1, br[1].1) {
                    (Some(_), Some(t1)) => { assert_eq!(tri[t1][2], ne - 1); ne -= 1; vpair.pop(); tri[t1][2] = br[0].0; br[1].0 = br[0].0; }
                    (None, Some(t1)) => { assert_eq!(tri[t1][2], ne - 1); ne -= 1; vpair.pop(); tri[t1][2] = br[0].0; br[1].0 = br[0].0; }
                    (Some(t0), None) => { assert_eq!(tri[t0][2], ne - 1); ne -= 1; vpair.pop(); tri[t0][2] = br[1].0; br[0].0 = br[1].0; }
                    (None, None) => {} // two-valent vertex, labels equal: trivial spectator
                } }
            assert!(br.len() >= 2);
            let legs = |b: &(usize, Option<usize>)| -> Vec<usize> { match b.1 { Some(t) => vec![tri[t][0], tri[t][1]], None => vec![b.0] } };
            let hop = |t: usize, i: usize, j: usize| -> (usize, usize, usize, bool) { let a = tri[t].iter().position(|&x| x == i).unwrap(); let b = tri[t].iter().position(|&x| x == j).unwrap(); (i, j, tri[t][3 - a - b], b == (a + 1) % 3) };
            for x in 0..br.len() { for y in 0..br.len() { if x != y { for &l in &legs(&br[x]) { for &k in &legs(&br[y]) {
                let mut w = vec![];
                if let Some(t) = br[x].1 { w.push(hop(t, l, br[x].0)); }
                if let Some(t) = center { w.push(hop(t, br[x].0, br[y].0)); } else if br[x].1.is_none() && br[y].1.is_none() { w.push((l, k, NONE, true)); }
                if let Some(t) = br[y].1 { w.push(hop(t, br[y].0, k)); }
                pt.insert((l, k), w);
            } } } } }
            paths.push(pt);
        }
        let (mut plaq, mut ptype, mut plinks, mut ppos) = (vec![], vec![], vec![], vec![]);
        for v in 0..nv { for m in 0..d { for r in m + 1..d {
            let (Some(vm), Some(vr)) = (nb(v, m), nb(v, r)) else { continue }; let vmr = nb(vm, r).unwrap();
            let l = [link[v][m], link[vm][r], link[vr][m], link[v][r]];
            let mut hops: Vec<(usize, usize, usize, bool)> = vec![];
            for (x, i, j) in [(vm, 0, 1), (vmr, 1, 2), (vr, 2, 3), (v, 3, 0)] { hops.extend(paths[x][&(l[i], l[j])].iter()); }
            let k = hops.len(); let st: Vec<Step> = (0..k).map(|i| { let nx = hops[(i + 1) % k]; assert_eq!(hops[i].1, nx.0); Step { a: hops[i].0, b: hops[i].1, c: hops[i].2, flip: hops[i].3 != nx.3 } }).collect();
            plaq.push(st); ptype.push((m, r)); plinks.push(l); ppos.push(v);
        } } }
        let mut shift = vec![]; let mut mask = vec![]; let mut s = 3; for e in 0..ne { shift.push(s); if e < nl { mask.push((1u128 << lb) - 1); s += lb } else { mask.push((1u128 << (lb - 1)) - 1); s += lb - 1 } } assert!(s <= 128, "{s}");
        Graph { nl, ne, tri, plaq, ptype, plinks, vpair, ldir, lpos, ppos, dims: n.to_vec(), per: per.to_vec(), link, shift, mask }
    }
    #[inline] pub fn get(&self, k: Key, e: usize) -> i32 { let x = ((k >> self.shift[e]) & self.mask[e]) as i32; if e < self.nl { x } else { let (p, q) = self.vpair[e - self.nl]; let par = ((k >> self.shift[p]) ^ (k >> self.shift[q])) as i32 & 1; 2 * x + par } }
    pub fn pack(&self, l: &[i32]) -> Key { let mut k = 0u128; for e in 0..self.ne { let x = if e < self.nl { l[e] } else { l[e] >> 1 }; assert!(x >= 0 && x as u128 <= self.mask[e]); k |= (x as u128) << self.shift[e]; } k }
}
// factor of one trivalent vertex: spectator n=c, edge a: s -> s', edge b: t -> t' (all doubled)
#[inline] fn vfac(c: i32, a: i32, up_a: bool, b: i32, up_b: bool) -> f64 {
    let s = (a + b + c) / 2; let (na, nb) = (if up_a { a + 1 } else { a - 1 }, if up_b { b + 1 } else { b - 1 });
    let num = match (up_a, up_b) { (true, true) => (s + 2) * (s + 1 - c), (false, false) => (s + 1) * (s - c), (true, false) => (s - a) * (s - b + 1), (false, true) => (s - b) * (s - a + 1) };
    if num <= 0 { return 0.0; }
    let den = ((a + 1) * (na + 1) * (b + 1) * (nb + 1)) as f64; (num as f64 / den.sqrt()).sqrt()
}
pub const LMAX: usize = 9;
pub struct Fac { t: Vec<f64> }
impl Fac { pub fn new() -> Fac { let m = LMAX + 8; let mut t = vec![0.0; m * m * m * 4]; for c in 0..m { for a in 0..m { for b in 0..m { if (a + b + c) % 2 == 0 && a + b >= c && a + c >= b && b + c >= a { for u in 0..4 {
        let (ua, ub) = (u & 1 == 1, u & 2 == 2); if (a == 0 && !ua) || (b == 0 && !ub) { continue; } t[((c * m + a) * m + b) * 4 + u] = vfac(c as i32, a as i32, ua, b as i32, ub); } } } } } Fac { t } }
    #[inline] fn g(&self, c: i32, a: i32, b: i32, u: usize) -> f64 { let m = LMAX + 8; self.t[((c as usize * m + a as usize) * m + b as usize) * 4 + u] } }
// chi_half on plaquette p applied to one basis state; calls out(key, amplitude)
pub fn chi(g: &Graph, fc: &Fac, p: usize, k: Key, out: &mut dyn FnMut(Key, f64)) -> bool {
    let st = &g.plaq[p]; let n = st.len(); let mut lab = [0i32; 16]; let mut sp = [0i32; 16];
    for i in 0..n { lab[i] = g.get(k, st[i].a); sp[i] = if st[i].c == NONE { 0 } else { g.get(k, st[i].c) }; }
    thread_local! { static BUF: std::cell::RefCell<(Vec<(f64, u32)>, Vec<(f64, u32)>)> = std::cell::RefCell::new((vec![(0.0, 0); 8192], vec![(0.0, 0); 8192])); }
    BUF.with(|bf| { let mut bf = bf.borrow_mut(); let (cur, nxt) = &mut *bf; let mut over = false;
    for first in 0..2usize { if first == 0 && lab[0] == 0 { continue; } // direction of the first edge
        let mut m = 1; cur[0] = (1.0, first as u32);
        for i in 0..n { let last = i == n - 1; let bl = if last { lab[0] } else { lab[i + 1] }; let mut w = 0;
            for z in 0..m { let (amp, bits) = cur[z]; let ua = (bits >> i & 1) as usize;
                for ub in 0..2usize { if (last && ub != first) || (ub == 0 && bl == 0) { continue; }
                    let mut f = fc.g(sp[i], lab[i], bl, ua | (ub << 1)); if f == 0.0 { continue; }
                    if ua == 0 && ub == 1 { f = -f; } if st[i].flip && ub == 0 { f = -f; }
                    nxt[w] = (amp * f, if last { bits } else { bits | (ub as u32) << (i + 1) }); w += 1; } }
            std::mem::swap(cur, nxt); m = w; }
        for z in 0..m { let (amp, bits) = cur[z]; let mut l = k; let mut bad = false;
            for q in 0..n { let e = st[q].a; let v = if bits >> q & 1 == 1 { lab[q] + 1 } else { lab[q] - 1 }; let x = if e < g.nl { v } else { v >> 1 } as u128; if x > g.mask[e] { bad = true; break; } l = (l & !(g.mask[e] << g.shift[e])) | (x << g.shift[e]); }
            if bad { over = true; } else { out(l, amp); } }
    }
    over })
}
pub fn bessel(nu: i32, x: f64) -> f64 { let mut t = 1.0; for k in 1..=nu { t *= x / 2.0 / k as f64; } let mut s = 0.0; let mut k = 0.0; while t > s * 1e-18 { s += t; k += 1.0; t *= x * x / 4.0 / (k * (k + nu as f64)); } s }
pub fn uu(n: usize, b: f64) -> f64 { bessel(n as i32 + 1, b) / bessel(1, b) } // u_n, weight f/c0 = sum (n+1) u_n chi_n
