// Track CAP. Certified brackets for the defect of 4D SU(2) Wilson theory on the slice 1^3 (three links, one site).
// T = e^{-bV/2} K e^{-bV/2}, V = sum of 3 commutator plaquettes 2|a x b|^2, K = heat kernel of the time plaquettes, diagonal
// in electric labels n = 2j. Z(t) = Tr T^t = |e^{-bV/2} K^{1/2}|_{S^{2t}}^{2t} (Schatten norm).
// Errors kept: (1) electric cutoff E > ec, bound tau = Tr(Q K); (2) Chebyshev tail; (3) leakage out of the work space E <= ew,
// measured a posteriori; (4) rounding, a priori bound with generous constants (not interval arithmetic).
// Build: rustc -O -C target-cpu=native cell.rs     Run: nice ./cell
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn fact(n: i64) -> f64 { (1..=n).map(|x| x as f64).product() }
fn tri(a: i64, b: i64, c: i64) -> f64 { fact(a + b - c) * fact(a - b + c) * fact(-a + b + c) / fact(a + b + c + 1) }
fn ok(a: i64, b: i64, c: i64) -> bool { a + b >= c && a + c >= b && b + c >= a }
fn sixj(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> f64 {
    if !(ok(a, b, c) && ok(a, e, f) && ok(d, b, f) && ok(d, e, c)) { return 0.0; }
    let p = (tri(a, b, c) * tri(a, e, f) * tri(d, b, f) * tri(d, e, c)).sqrt();
    let lo = (a + b + c).max(a + e + f).max(d + b + f).max(d + e + c);
    let hi = (a + b + d + e).min(b + c + e + f).min(a + c + d + f);
    let mut s = 0.0;
    for t in lo..=hi {
        let g = fact(t + 1) / (fact(t - a - b - c) * fact(t - a - e - f) * fact(t - d - b - f) * fact(t - d - e - c)
            * fact(a + b + d + e - t) * fact(b + c + e + f - t) * fact(a + c + d + f - t));
        s += if t % 2 == 0 { g } else { -g };
    }
    p * s
}
// (a b c; 0 0 0)
fn threej0(a: i64, b: i64, c: i64) -> f64 {
    let j = a + b + c;
    if j % 2 != 0 || !ok(a, b, c) { return 0.0; }
    let g = j / 2;
    let v = tri(a, b, c).sqrt() * fact(g) / (fact(g - a) * fact(g - b) * fact(g - c));
    if g % 2 == 0 { v } else { -v }
}
fn red(lp: i64, l: i64) -> f64 { // <l'||C2||l>
    let s = if lp % 2 == 0 { 1.0 } else { -1.0 };
    s * (((2 * lp + 1) * (2 * l + 1)) as f64).sqrt() * threej0(lp, 2, l)
}
fn bessel(nu: i32, x: f64) -> f64 { // power series, positive terms
    let mut t = 1.0; for k in 1..=nu { t *= x / 2.0 / k as f64; }
    let mut s = 0.0; let mut k = 0.0;
    while t > s * 1e-18 { s += t; k += 1.0; t *= x * x / 4.0 / (k * (k + nu as f64)); }
    s
}
const LM: usize = 48;
struct Tab { rad: Vec<f64>, ang: HashMap<(i64, i64, i64, i64, i64), f64> }
fn ix(n: usize, l: usize, np: usize, lp: usize) -> usize { ((n * LM + l) * LM + np) * LM + lp }
fn tables(nm: usize) -> Tab {
    // hyperspherical radial functions sin^l C^{l+1}_{n-l}(cos), exact Gauss-Chebyshev quadrature
    let m = 2 * nm + 8;
    let pi = std::f64::consts::PI;
    let mut f = vec![vec![vec![]; nm + 1]; nm + 1];
    let w: Vec<f64> = (1..=m).map(|k| { let c = pi * k as f64 / (m + 1) as f64; pi / (m + 1) as f64 * c.sin().powi(2) }).collect();
    for l in 0..=nm { for n in l..=nm {
        let mut v: Vec<f64> = (1..=m).map(|k| {
            let c = pi * k as f64 / (m + 1) as f64; let x = c.cos(); let a = (l + 1) as f64;
            let (mut p0, mut p1) = (1.0, 2.0 * a * x);
            let g = if n == l { p0 } else { for j in 2..=(n - l) { let jf = j as f64;
                let p2 = (2.0 * x * (jf + a - 1.0) * p1 - (jf + 2.0 * a - 2.0) * p0) / jf; p0 = p1; p1 = p2; } p1 };
            g * c.sin().powi(l as i32) }).collect();
        let nn: f64 = v.iter().zip(&w).map(|(a, w)| a * a * w).sum::<f64>().sqrt();
        for a in v.iter_mut() { *a /= nn; }
        f[n][l] = v;
    } }
    let mut rad = vec![0.0; LM * LM * LM * LM];
    for n in 0..=nm { for l in 0..=n { for np in 0..=nm { for lp in 0..=np {
        if (n + np) % 2 == 0 && (l + lp) % 2 == 0 && (n as i64 - np as i64).abs() <= 2 && (l as i64 - lp as i64).abs() <= 2 {
            rad[ix(n, l, np, lp)] = (0..m).map(|k| { let c = pi * (k + 1) as f64 / (m + 1) as f64;
                w[k] * c.sin().powi(2) * f[n][l][k] * f[np][lp][k] }).sum();
        } } } } }
    let mut ang = HashMap::new();
    let q = nm as i64;
    for l1 in 0..=q { for l2 in 0..=q { for k in (l1 - l2).abs()..=(l1 + l2).min(q) {
        for a in [l1 - 2, l1, l1 + 2] { for b in [l2 - 2, l2, l2 + 2] { if a >= 0 && b >= 0 && a <= q && b <= q && ok(a, b, k) {
            let s = if (l1 + b + k) % 2 == 0 { 1.0 } else { -1.0 };
            ang.insert((a, b, l1, l2, k), s * sixj(k, b, a, 2, l1, l2) * red(a, l1) * red(b, l2));
        } } } } } }
    Tab { rad, ang }
}
type St = [usize; 6]; // n1 n2 n3 l1 l2 l3
fn states(pn: [usize; 3], pl: [usize; 3], emax: usize) -> Vec<St> {
    let mut v = vec![];
    for n1 in (pn[0]..=emax).step_by(2) { for n2 in (pn[1]..=emax).step_by(2) { for n3 in (pn[2]..=emax).step_by(2) {
        if n1 + n2 + n3 > emax { continue; }
        for l1 in (pl[0]..=n1).step_by(2) { for l2 in (pl[1]..=n2).step_by(2) { for l3 in (pl[2]..=n3).step_by(2) {
            if ok(l1 as i64, l2 as i64, l3 as i64) { v.push([n1, n2, n3, l1, l2, l3]); } } } } } } }
    v.sort_by_key(|s| s[0] + s[1] + s[2]);
    v
}
// result of one sector: Tr M^t for t=1,2,4,8, |Z0|_HS^2, error of Y in HS, dimension
struct Out { tr: [f64; 4], err: f64, dim: usize }
fn sector(tb: &Tab, pn: [usize; 3], pl: [usize; 3], b: f64, ec: usize, ew: usize) -> Out {
    let big = states(pn, pl, ew + 4);
    let e = |s: &St| s[0] + s[1] + s[2];
    let d = big.iter().filter(|s| e(s) <= ec).count();
    let dw = big.iter().filter(|s| e(s) <= ew).count();
    if d == 0 { return Out { tr: [0.0; 4], err: 0.0, dim: 0 }; }
    let id: HashMap<St, usize> = big.iter().enumerate().map(|(i, s)| (*s, i)).collect();
    // rows in E <= ew+4, columns in E <= ew
    let mut rows: Vec<Vec<(usize, f64)>> = vec![vec![]; big.len()];
    for (c, s) in big.iter().enumerate().take(dw) {
        for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
            for dn in 0..9 { for dl in 0..9 {
                let g = |x: usize, a: usize| -> Option<usize> { let v = x as i64 + 2 * (a as i64 - 1); if v < 0 { None } else { Some(v as usize) } };
                let (Some(a), Some(bb), Some(la), Some(lb)) = (g(s[i], dn % 3), g(s[j], dn / 3), g(s[3 + i], dl % 3), g(s[3 + j], dl / 3)) else { continue };
                if la > a || lb > bb { continue; }
                let mut t = *s; t[i] = a; t[j] = bb; t[3 + i] = la; t[3 + j] = lb;
                let Some(&r) = id.get(&t) else { continue };
                let rr = tb.rad[ix(s[i], s[3 + i], a, la)] * tb.rad[ix(s[j], s[3 + j], bb, lb)];
                let sc = if la == s[3 + i] && lb == s[3 + j] { 1.0 } else { 0.0 };
                let an = tb.ang.get(&(la as i64, lb as i64, s[3 + i] as i64, s[3 + j] as i64, s[3 + k] as i64)).copied().unwrap_or(0.0);
                let v = 4.0 / 3.0 * rr * (sc - an);
                if v != 0.0 { rows[r].push((c, v)); }
            } }
        }
    }
    let lam: Vec<f64> = (0..=ec).map(|n| (-b).exp() * 2.0 / b * bessel(n as i32 + 1, b)).collect();
    let kh: Vec<f64> = big[..d].iter().map(|s| (lam[s[0]] * lam[s[1]] * lam[s[2]]).sqrt()).collect();
    let hs0 = kh.iter().map(|x| x * x).sum::<f64>().sqrt();
    // Y = e^{-xV} K^{1/2} P, x = b/2, spectrum of V in [0,6]
    let x = b / 2.0; let z = 3.0 * x; let deg = (z + 14.0 + 6.0 * z.sqrt()) as usize;
    let cf: Vec<f64> = (0..=deg).map(|j| { let c = (-z).exp() * bessel(j as i32, z); (if j == 0 { c } else { 2.0 * c }) * if j % 2 == 0 { 1.0 } else { -1.0 } }).collect();
    let tail: f64 = (deg + 1..deg + 40).map(|j| 2.0 * (-z).exp() * bessel(j as i32, z)).sum();
    let mul = |t: &Vec<f64>| -> (Vec<f64>, f64) { // returns ((V-3)/3 t on E<=ew, HS norm of the part outside)
        let mut o = vec![0.0; dw * d]; let mut out = 0.0; let mut tmp = vec![0.0; d];
        for r in 0..big.len() {
            let tgt: &mut [f64] = if r < dw { &mut o[r * d..(r + 1) * d] } else { for v in tmp.iter_mut() { *v = 0.0; } &mut tmp };
            for &(c, v) in &rows[r] { let v = v / 3.0; for (p, q) in tgt.iter_mut().zip(&t[c * d..(c + 1) * d]) { *p += v * q; } }
            if r < dw { for (p, q) in tgt.iter_mut().zip(&t[r * d..(r + 1) * d]) { *p -= q; } } else { out += tgt.iter().map(|v| v * v).sum::<f64>(); }
        }
        (o, out.sqrt())
    };
    let mut t0 = vec![0.0; dw * d]; for i in 0..d { t0[i * d + i] = kh[i]; }
    let mut y: Vec<f64> = t0.iter().map(|v| v * cf[0]).collect();
    let mut leaks = vec![];
    let (mut t1, l) = mul(&t0); leaks.push(l);
    for j in 1..=deg {
        for (a, q) in y.iter_mut().zip(&t1) { *a += cf[j] * q; }
        if j == deg { break; }
        let (mut t2, l) = mul(&t1); leaks.push(2.0 * l);
        for (a, q) in t2.iter_mut().zip(&t0) { *a = 2.0 * *a - q; }
        t0 = t1; t1 = t2;
    }
    let mut leak = 0.0; // T_j has error sum_i U_{j-1-i} r_i
    for j in 1..=deg { for i in 0..j { leak += cf[j].abs() * (j - i) as f64 * leaks[i]; } }
    let round = (deg * deg) as f64 * 64.0 * 90.0 * 1.2e-16 * hs0;
    // M = Y^T Y
    let sym = |a: &Vec<f64>, r: usize| -> Vec<f64> { // A^T A, A is r x d
        let mut m = vec![0.0; d * d];
        for k in 0..r { let row = &a[k * d..(k + 1) * d]; for i in 0..d { let v = row[i]; if v != 0.0 { for (p, q) in m[i * d..(i + 1) * d].iter_mut().zip(row) { *p += v * q; } } } }
        m };
    let m = sym(&y, dw); let m2 = sym(&m, d); let m4 = sym(&m2, d);
    let dot = |a: &Vec<f64>| a.iter().map(|v| v * v).sum::<f64>();
    let t1 = (0..d).map(|i| m[i * d + i]).sum::<f64>();
    Out { tr: [t1, dot(&m), dot(&m2), dot(&m4)], err: leak + tail * hs0 + round, dim: d }
}
fn run(tb: &Tab, b: f64, ec: usize, ew: usize) -> ([(f64, f64); 4], usize, usize, f64, f64) {
    // sectors up to permutation of the three links
    let mut secs: Vec<([usize; 4], f64)> = vec![];
    for a in 0..4 { for c in a..4 { for e in c..4 { let m = if a == c && c == e { 1.0 } else if a == c || c == e { 3.0 } else { 6.0 }; secs.push(([a, c, e, 0], m)); } } }
    let next = AtomicUsize::new(0); let res = Mutex::new(vec![]);
    std::thread::scope(|sc| { for _ in 0..3 { sc.spawn(|| loop {
        let i = next.fetch_add(1, Ordering::SeqCst); if i >= secs.len() { break; }
        let s = secs[i].0;
        let o = sector(tb, [s[0] % 2, s[1] % 2, s[2] % 2], [s[0] / 2, s[1] / 2, s[2] / 2], b, ec, ew);
        res.lock().unwrap().push((secs[i].1, o));
    }); } });
    let res = res.into_inner().unwrap();
    let (mut tr, mut e2, mut dim, mut dmax) = ([0.0; 4], 0.0, 0usize, 0usize);
    for (m, o) in &res { for k in 0..4 { tr[k] += m * o.tr[k]; } e2 += m * o.err * o.err; dim += *m as usize * o.dim; dmax = dmax.max(o.dim); }
    let err = e2.sqrt();
    // tau = Tr(QK) = Tr K - Tr PK, multiplicity of (n1,n2,n3) = number of l-triples
    let nm = 40usize; let lam: Vec<f64> = (0..=nm).map(|n| (-b).exp() * 2.0 / b * bessel(n as i32 + 1, b)).collect();
    let mut tau = 0.0;
    for a in 0..=nm { for c in 0..=nm { for e in 0..=nm { if a + c + e > ec {
        let w = lam[a] * lam[c] * lam[e]; if w < 1e-30 { continue; }
        let mut n = 0u64; for l in 0..=a { for k in 0..=c { let lo = l.abs_diff(k); let hi = (l + k).min(e); if hi >= lo { n += (hi - lo + 1) as u64; } } }
        tau += w * n as f64; } } } }
    tau += 1e-18; // omitted: fewer than 41^6 < 5e9 states with w < 1e-30, and n > 40, where lam_n < 1e-30 for b <= 6
    let mut z = [(0.0, 0.0); 4];
    for (k, t) in [1i32, 2, 4, 8].iter().enumerate() {
        let r = tr[k].powf(0.5 / *t as f64);
        let lo = (r - err).max(0.0).powi(2 * t);
        let hp = (r + err).powi(2 * t);
        let top = hp.powf(1.0 / *t as f64);
        z[k] = (lo, hp + (top + tau).powi(*t) - top.powi(*t));
    }
    (z, dim, dmax, err, tau)
}
fn mc(b: f64, t: usize, n: u64) -> (f64, f64) { // plain sampling of Z(t) on t x 1^3, check only
    let mut s = 88172645463325252u64;
    let mut u = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s >> 11) as f64 / (1u64 << 53) as f64 };
    type Q = [f64; 4];
    let mu = |a: Q, b: Q| -> Q { [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]] };
    let cj = |a: Q| -> Q { [a[0], -a[1], -a[2], -a[3]] };
    let (mut m, mut m2) = (0.0, 0.0);
    for _ in 0..n {
        let mut l = vec![[[0.0; 4]; 4]; t];
        for x in l.iter_mut() { for q in x.iter_mut() { let (a, b1, c) = (u(), u() * 6.283185307179586, u() * 6.283185307179586);
            *q = [a.sqrt() * b1.cos(), a.sqrt() * b1.sin(), (1.0 - a).sqrt() * c.cos(), (1.0 - a).sqrt() * c.sin()]; } }
        let mut act = 0.0;
        for x in 0..t { let y = (x + 1) % t; for i in 0..3 {
            act += 1.0 - mu(mu(l[x][3], l[y][i]), mu(cj(l[x][3]), cj(l[x][i])))[0];
            for j in 0..i { act += 1.0 - mu(mu(l[x][i], l[x][j]), mu(cj(l[x][i]), cj(l[x][j])))[0]; } } }
        let w = (-b * act).exp(); m += w; m2 += w * w;
    }
    let a = m / n as f64; (a, ((m2 / n as f64 - a * a) / n as f64).sqrt())
}
fn main() {
    let tb = tables(40);
    println!("# check against plain sampling (statistical errors): beta t  sampled  err  lower  upper");
    for (b, t, k) in [(1.0, 1, 0), (1.0, 2, 1), (2.0, 1, 0), (2.0, 2, 1)] {
        let (z, ..) = run(&tb, b, 10, 18); let (m, e) = mc(b, t, 4_000_000);
        println!("{b} {t}  {m:.6} {e:.6}  {:.6} {:.6}", z[k].0, z[k].1);
    }
    if std::env::args().nth(1).as_deref() == Some("need") {
        println!("# smallest cut with a certified D(2) bracket narrower than 0.058: beta cut work states work_states maxblock width states^(1/6)");
        for b in [0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0] {
            'f: for ec in (2..=20).step_by(2) { for g in [6, 10, 14] { let ew = ec + g; if ew > 32 { continue; }
                let (z, dim, dm, ..) = run(&tb, b, ec, ew);
                let w = 2.0 * z[1].1.ln() - z[2].0.ln() - (2.0 * z[1].0.ln() - z[2].1.ln());
                if w < 0.058 { let mut dw = 0; for a in 0..8 { for c in 0..8 { dw += states([a & 1, a >> 1 & 1, a >> 2], [c & 1, c >> 1 & 1, c >> 2], ew).len(); } }
                    println!("{b} {ec} {ew} {dim} {dw} {dm} {w:.4} {:.2}", (dim as f64).powf(1.0 / 6.0)); break 'f; }
            } }
        }
        return;
    }
    println!("# beta cut work states maxblock errY tau | D(1) lo hi | D(2) lo hi | D(4) lo hi | seconds");
    for b in [0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0] {
        for (ec, ew) in [(4, 14), (6, 16), (8, 18), (12, 22), (16, 26)] {
            let c = std::time::Instant::now();
            let (z, dim, dm, err, tau) = run(&tb, b, ec, ew);
            let d = |k: usize| (2.0 * z[k].0.ln() - z[k + 1].1.ln(), 2.0 * z[k].1.ln() - z[k + 1].0.ln());
            println!("{b} {ec} {ew} {dim} {dm} {err:.1e} {tau:.1e} | {:.5} {:.5} | {:.5} {:.5} | {:.5} {:.5} | {:.1}",
                d(0).0, d(0).1, d(1).0, d(1).1, d(2).0, d(2).1, c.elapsed().as_secs_f64());
        }
        // controls with the same cell: no spatial term
        let u1 = |t: i32| { let s: f64 = (-40i32..=40).map(|n| ((-b).exp() * bessel(n.abs(), b)).powi(t)).sum(); 3.0 * s.ln() };
        let z2 = |t: i32| 3.0 * (((1.0 + (-2.0 * b).exp()) / 2.0).powi(t) + ((1.0 - (-2.0 * b).exp()) / 2.0).powi(t)).ln();
        println!("#   controls beta {b}: U(1) D(1),D(2),D(4) = {:.5} {:.5} {:.5}   Z2 = {:.5} {:.5} {:.5}", 2.0 * u1(1) - u1(2), 2.0 * u1(2) - u1(4),
            2.0 * u1(4) - u1(8), 2.0 * z2(1) - z2(2), 2.0 * z2(2) - z2(4), 2.0 * z2(4) - z2(8));
    }
}
