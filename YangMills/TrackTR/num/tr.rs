// Track TR: rigorous symmetric tensor renormalization for 2D spin models. rustc -O -C target-cpu=native tr.rs
// tr run model kind par Lmax eta chi tols [threads]    model: o4 o3 o2 is; kind: w (exp(par s.s')), m (decimated: exp(2 par s.s') convolved twice), t (1 + par K_1, for check.rs)
// tr test                                              checks of the 6j algebra and of the first tile
// Conventions: v(a,b,c) = unit invariant (3j symbol); a 4-leg tensor in channel (a b|c d) is sum_K t^K d_K sum_M v(a,b,K_M) v(c,d,K_M);
// so composition of tensors = product of blocks and HS norm^2 = sum_K d_K |t^K|^2. A 3-leg tensor (a b|K) is t sqrt(d_K) v(a,b,K).
// `err` is always an upper bound for the HS distance to the exact object.
use std::arch::aarch64::*;
use std::sync::{atomic::{AtomicUsize, Ordering}, Arc, OnceLock};
use std::time::Instant;

const U: f64 = 1.2e-16; // a little above 2^-53
static NT: AtomicUsize = AtomicUsize::new(3);
static CLK: [AtomicUsize; 4] = [AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0)];
fn tick(i: usize, t: Instant) { CLK[i].fetch_add(t.elapsed().as_micros() as usize, Ordering::Relaxed); }

#[link(name = "Accelerate", kind = "framework")]
extern "C" {
    fn dsyevd_(j: *const u8, u: *const u8, n: *const i32, a: *mut f64, lda: *const i32, w: *mut f64, work: *mut f64, lw: *const i32, iw: *mut i32, liw: *const i32, info: *mut i32);
}
/// eigenvalues ascending; on return row i of a is eigenvector i. Not trusted.
fn eig(n: usize, a: &mut Vec<f64>) -> Vec<f64> {
    let mut w = vec![0.0; n];
    if n == 0 { return w }
    let (ni, mut info) = (n as i32, 0);
    let (mut wq, mut iq) = ([0.0f64], [0i32]);
    unsafe {
        dsyevd_(b"V".as_ptr(), b"U".as_ptr(), &ni, a.as_mut_ptr(), &ni, w.as_mut_ptr(), wq.as_mut_ptr(), &-1, iq.as_mut_ptr(), &-1, &mut info);
        let (lw, liw) = (wq[0] as i32 + 1, iq[0] + 1);
        let (mut wk, mut iw) = (vec![0.0; lw as usize], vec![0i32; liw as usize]);
        dsyevd_(b"V".as_ptr(), b"U".as_ptr(), &ni, a.as_mut_ptr(), &ni, w.as_mut_ptr(), wk.as_mut_ptr(), &lw, iw.as_mut_ptr(), &liw, &mut info);
    }
    assert_eq!(info, 0);
    w
}

// ---------- groups: irreps are self-dual and of real type
#[derive(Clone, Copy, PartialEq, Debug)]
enum G { O4, O3, O2, Z2 }
static GR: OnceLock<G> = OnceLock::new();
fn g() -> G { *GR.get().unwrap() }
const B: usize = 64; // O4, O3: id = 2j1*B + 2j2
const NID: usize = B * B;
#[inline] fn dim(a: usize) -> f64 {
    match g() { G::O4 | G::O3 => ((a / B + 1) * (a % B + 1)) as f64, G::O2 => if a < 2 { 1.0 } else { 2.0 }, G::Z2 => 1.0 }
}
/// sign of v under an odd permutation
#[inline] fn sgn(a: usize, b: usize, c: usize) -> f64 {
    match g() {
        G::O4 | G::O3 => { let s = (a / B + b / B + c / B) / 2 + (a % B + b % B + c % B) / 2; if s % 2 == 0 { 1.0 } else { -1.0 } }
        G::O2 => if (a == 1) as u8 + (b == 1) as u8 + (c == 1) as u8 == 1 { -1.0 } else { 1.0 },
        G::Z2 => 1.0,
    }
}
fn chan(a: usize, b: usize) -> Vec<usize> {
    let mut v = vec![];
    match g() {
        G::O4 | G::O3 => {
            let (a1, a2, b1, b2) = (a / B, a % B, b / B, b % B);
            let mut x = a1.abs_diff(b1);
            while x <= a1 + b1 { let mut y = a2.abs_diff(b2); while y <= a2 + b2 { v.push(x * B + y); y += 2 } x += 2 }
        }
        G::O2 => {
            if a < 2 && b < 2 { v.push(if a == b { 0 } else { 1 }) } else if a < 2 { v.push(b) } else if b < 2 { v.push(a) } else {
                let (x, y) = (a - 1, b - 1);
                if x == y { v.push(0); v.push(1) } else { v.push(x.abs_diff(y) + 1) }
                v.push(x + y + 1)
            }
        }
        G::Z2 => v.push(a ^ b),
    }
    v.sort();
    v
}
fn fact(n: usize) -> f64 { (1..=n).map(|x| x as f64).product() }
/// SU(2) 6j {a b c; d e f}, doubled spins; the alternating sum is exact integer arithmetic
fn six(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize) -> f64 {
    let tri = |x: usize, y: usize, z: usize| (x + y + z) % 2 == 0 && x + y >= z && y + z >= x && z + x >= y;
    if !(tri(a, b, c) && tri(a, e, f) && tri(d, b, f) && tri(d, e, c)) { return 0.0 }
    let del = |x: usize, y: usize, z: usize| fact((x + y - z) / 2) * fact((x + z - y) / 2) * fact((y + z - x) / 2) / fact((x + y + z) / 2 + 1);
    let lo = [(a + b + c) / 2, (a + e + f) / 2, (d + b + f) / 2, (d + e + c) / 2];
    let hi = [(a + b + d + e) / 2, (b + c + e + f) / 2, (a + c + d + f) / 2];
    let (t0, t1) = (*lo.iter().max().unwrap(), *hi.iter().min().unwrap());
    let mut s = 0i128;
    for t in t0..=t1 {
        // (t+1) * multinomial(t; t-lo.., hi-t..), built from binomials
        let mut m = (t + 1) as i128;
        let mut n = t as i128;
        for &p in lo.iter().map(|x| t - x).chain(hi.iter().map(|x| x - t)).collect::<Vec<_>>().iter() {
            for i in 1..=p as i128 { m = m.checked_mul(n).unwrap() / i; n -= 1 }
        }
        s += if t % 2 == 0 { m } else { -m };
    }
    (del(a, b, c) * del(a, e, f) * del(d, b, f) * del(d, e, c)).sqrt() * s as f64
}
struct Tab { k0: usize, j0: usize, nj: usize, v: Vec<f64> }
/// one SU(2) factor of the coefficient K -> J of the recoupling (a b|c d) -> (a c|b d): (K+1) s(cdK) s(bdJ) {a b K; d c J}
fn su2tab(a: usize, b: usize, c: usize, d: usize) -> &'static Tab {
    static T: OnceLock<Vec<OnceLock<Tab>>> = OnceLock::new();
    const M: usize = 40;
    assert!(a < M && b < M && c < M && d < M);
    T.get_or_init(|| (0..M * M * M * M).map(|_| OnceLock::new()).collect())[((a * M + b) * M + c) * M + d].get_or_init(|| {
        let (k0, k1, j0, j1) = (a.abs_diff(b).max(c.abs_diff(d)), (a + b).min(c + d), a.abs_diff(c).max(b.abs_diff(d)), (a + c).min(b + d));
        if k1 < k0 || j1 < j0 || (a + b + c + d) % 2 == 1 { return Tab { k0, j0, nj: 0, v: vec![] } }
        let (nk, nj) = ((k1 - k0) / 2 + 1, (j1 - j0) / 2 + 1);
        let mut v = vec![0.0; nk * nj];
        for x in 0..nk { for y in 0..nj {
            let (k, j) = (k0 + 2 * x, j0 + 2 * y);
            let s = if ((c + d + k) / 2 + (b + d + j) / 2) % 2 == 0 { 1.0 } else { -1.0 };
            v[x * nj + y] = (k + 1) as f64 * s * six(a, b, k, d, c, j);
        } }
        Tab { k0, j0, nj, v }
    })
}
/// O(2): explicit unit invariant in a real basis
fn v2(a: usize, b: usize, c: usize, i: usize, j: usize, k: usize) -> f64 {
    let ids = [a, b, c]; let ix = [i, j, k];
    if ids.contains(&1) || ids.contains(&0) {
        let p = if let Some(p) = ids.iter().position(|&x| x == 1) { p } else { ids.iter().position(|&x| x == 0).unwrap() };
        let (x, y) = ((p + 1) % 3, (p + 2) % 3);
        if ids[x] < 2 { return 1.0 }
        return 0.5f64.sqrt() * if ids[p] == 0 { if ix[x] == ix[y] { 1.0 } else { 0.0 } } else { [[0.0, 1.0], [-1.0, 0.0]][ix[x]][ix[y]] };
    }
    let p = (0..3).max_by_key(|&x| ids[x]).unwrap(); // Re(z1 z2 conj z3)/2
    let (x, y) = (ix[(p + 1) % 3], ix[(p + 2) % 3]);
    0.5 * match (x, y, ix[p]) { (0, 0, 0) => 1.0, (1, 1, 0) => -1.0, (1, 0, 1) | (0, 1, 1) => 1.0, _ => 0.0 }
}
fn coef(a: usize, b: usize, c: usize, d: usize, ks: &[usize], js: &[usize], out: &mut Vec<f64>) {
    out.clear();
    match g() {
        G::O4 | G::O3 => {
            let (t1, t2) = (su2tab(a / B, b / B, c / B, d / B), su2tab(a % B, b % B, c % B, d % B));
            for &k in ks { for &j in js {
                out.push(t1.v[(k / B - t1.k0) / 2 * t1.nj + (j / B - t1.j0) / 2] * t2.v[(k % B - t2.k0) / 2 * t2.nj + (j % B - t2.j0) / 2]);
            } }
        }
        G::Z2 => for _ in 0..ks.len() * js.len() { out.push(1.0) },
        G::O2 => for &k in ks { for &j in js {
            let n = |x| dim(x) as usize;
            let mut s = 0.0;
            for ia in 0..n(a) { for ib in 0..n(b) { for ic in 0..n(c) { for id in 0..n(d) { for m in 0..n(k) { for q in 0..n(j) {
                s += v2(a, b, k, ia, ib, m) * v2(c, d, k, ic, id, m) * v2(a, c, j, ia, ic, q) * v2(b, d, j, ib, id, q);
            } } } } } }
            out.push(dim(k) * s)
        } },
    }
}

// ---------- legs, bases, tensors
#[derive(Clone)]
struct Leg { irr: Vec<usize>, sig: Vec<Vec<f64>> }
impl Leg {
    fn n(&self, i: usize) -> usize { self.sig[i].len() }
    fn chi(&self) -> usize { self.sig.iter().map(|x| x.len()).sum() }
    fn full(&self) -> f64 { (0..self.irr.len()).map(|i| self.n(i) as f64 * dim(self.irr[i])).sum() }
}
/// basis of a pair of legs (or of one leg): for each channel the blocks (ia, ib) and their offsets
struct Pb { a: Leg, b: Option<Leg>, dims: Vec<usize>, off: Vec<Vec<Vec<(usize, usize)>>> } // off[ia][ib] = [(K, offset)]
fn pb(a: &Leg, b: &Leg) -> Arc<Pb> {
    let mut dims = vec![0; NID];
    let off = (0..a.irr.len()).map(|i| (0..b.irr.len()).map(|j| chan(a.irr[i], b.irr[j]).into_iter().map(|k| { let o = dims[k]; dims[k] += a.n(i) * b.n(j); (k, o) }).collect()).collect()).collect();
    Arc::new(Pb { a: a.clone(), b: Some(b.clone()), dims, off })
}
fn ps(a: &Leg) -> Arc<Pb> {
    let mut dims = vec![0; NID];
    let off = (0..a.irr.len()).map(|i| { let k = a.irr[i]; assert_eq!(dims[k], 0); dims[k] = a.n(i); vec![vec![(k, 0)]] }).collect();
    Arc::new(Pb { a: a.clone(), b: None, dims, off })
}
trait El: Copy + Send + Sync + 'static { const E: f64; fn g(self) -> f64; fn f(x: f64) -> Self; }
impl El for f64 { const E: f64 = 0.0; #[inline(always)] fn g(self) -> f64 { self } #[inline(always)] fn f(x: f64) -> f64 { x } }
impl El for f32 { const E: f64 = 6.0e-8; #[inline(always)] fn g(self) -> f64 { self as f64 } #[inline(always)] fn f(x: f64) -> f32 { x as f32 } }
/// E = storage type; all arithmetic is in f64, E::E is the relative error of storing
struct Ten<E: El = f64> { p: Arc<Pb>, q: Arc<Pb>, ks: Vec<usize>, m: Vec<Vec<E>>, at: Vec<usize>, err: f64, by: usize }
/// large blocks straight from the system and back to it when freed (the default allocator keeps freed blocks, which counts as memory in use)
struct Big;
extern "C" { fn mmap(a: *mut u8, n: usize, p: i32, f: i32, fd: i32, o: i64) -> *mut u8; fn munmap(a: *mut u8, n: usize) -> i32; }
const LARGE: usize = 1 << 22;
unsafe impl std::alloc::GlobalAlloc for Big {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 { if l.size() < LARGE { return std::alloc::System.alloc(l) }
        let p = mmap(std::ptr::null_mut(), l.size(), 3, 0x1002, -1, 0); if p as isize == -1 { std::ptr::null_mut() } else { p } }
    unsafe fn alloc_zeroed(&self, l: std::alloc::Layout) -> *mut u8 { if l.size() < LARGE { std::alloc::System.alloc_zeroed(l) } else { self.alloc(l) } } // fresh pages are zero
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) { if l.size() < LARGE { std::alloc::System.dealloc(p, l) } else { munmap(p, l.size()); } }
}
#[global_allocator] static BIG: Big = Big;
extern "C" { fn proc_pid_rusage(pid: i32, flavor: i32, buf: *mut u64) -> i32; }
/// stop before allocating `by` bytes if the memory now in use by the process plus `by` would pass the cap
fn room(by: usize) { if by < 30_000_000 { return }
    let mut b = [0u64; 64]; unsafe { proc_pid_rusage(std::process::id() as i32, 0, b.as_mut_ptr()); }
    let now = b[8].max(b[9]) as usize; // resident size, footprint
    if by > 300_000_000 && std::env::var("TRM").is_ok() { println!("        alloc {:.2} GB: in use {:.2}, live tensors {:.2}", by as f64 / 1e9, now as f64 / 1e9, LIVE.load(Ordering::Relaxed) as f64 / 1e9) }
    if now + by > 5_700_000_000 { println!("STOPPED before allocating {:.2} GB: {:.2} GB in use", by as f64 / 1e9, now as f64 / 1e9); std::process::exit(3) } }
static LIVE: AtomicUsize = AtomicUsize::new(0);
impl<E: El> Drop for Ten<E> { fn drop(&mut self) { LIVE.fetch_sub(self.by, Ordering::Relaxed); } }
impl<E: El> Ten<E> {
    fn new(p: &Arc<Pb>, q: &Arc<Pb>) -> Ten<E> {
        let ks: Vec<usize> = (0..NID).filter(|&k| p.dims[k] > 0 && q.dims[k] > 0).collect();
        let mut at = vec![usize::MAX; NID];
        for (i, &k) in ks.iter().enumerate() { at[k] = i }
        // refuse before allocating if all live tensors together would pass the cap
        let by = ks.iter().map(|&k| p.dims[k] * q.dims[k]).sum::<usize>() * std::mem::size_of::<E>();
        let live = LIVE.fetch_add(by, Ordering::Relaxed) + by;
        if live > 5_500_000_000 { println!("STOPPED before allocating {:.2} GB: live tensors would be {:.2} GB", by as f64 / 1e9, live as f64 / 1e9); std::process::exit(3) }
        room(by);
        Ten { by, m: ks.iter().map(|&k| vec![E::f(0.0); p.dims[k] * q.dims[k]]).collect(), p: p.clone(), q: q.clone(), ks, at, err: 0.0 }
    }
    fn n2(&self) -> f64 { self.ks.iter().zip(&self.m).map(|(&k, m)| dim(k) * m.chunks(4096).map(|c| c.iter().map(|x| x.g() * x.g()).sum::<f64>()).sum::<f64>()).sum() }
    /// upper bound of the HS norm of the exact object
    fn nu(&self) -> f64 { self.n2().sqrt() * (1.0 + 1e-10) + self.err }
    fn tr(&self) -> Ten<E> {
        let mut t = Ten::<E>::new(&self.q, &self.p);
        for (i, &k) in self.ks.iter().enumerate() {
            let (r, c) = (self.p.dims[k], self.q.dims[k]);
            for x in 0..r { for y in 0..c { t.m[i][y * r + x] = self.m[i][x * c + y] } }
        }
        t.err = self.err; t
    }
}
struct Ptr<E>(*mut E);
unsafe impl<E> Sync for Ptr<E> {}
unsafe impl<E> Send for Ptr<E> {}
fn par(n: usize, f: &(dyn Fn(usize) + Sync)) {
    let c = AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..NT.load(Ordering::Relaxed).min(n) { s.spawn(|| loop { let i = c.fetch_add(1, Ordering::Relaxed); if i >= n { break } f(i) }); });
}

// ---------- matrix product (own code, plain fused multiply-add, so the standard error bound applies)
const MR: usize = 4; const NR: usize = 12; const KC: usize = 256; const MC: usize = 192;
#[inline(always)]
unsafe fn kern(k: usize, mut a: *const f64, mut b: *const f64, c: &mut [f64; MR * NR]) {
    let mut r = [vdupq_n_f64(0.0); 24];
    for _ in 0..k {
        let bb = [vld1q_f64(b), vld1q_f64(b.add(2)), vld1q_f64(b.add(4)), vld1q_f64(b.add(6)), vld1q_f64(b.add(8)), vld1q_f64(b.add(10))];
        let (a0, a1) = (vld1q_f64(a), vld1q_f64(a.add(2)));
        macro_rules! row { ($o:expr, $l:expr, $v:expr) => { for j in 0..6 { r[$o + j] = vfmaq_laneq_f64::<$l>(r[$o + j], bb[j], $v) } } }
        row!(0, 0, a0); row!(6, 1, a0); row!(12, 0, a1); row!(18, 1, a1);
        a = a.add(MR); b = b.add(NR);
    }
    for i in 0..24 { vst1q_f64(c.as_mut_ptr().add(2 * i), r[i]) }
}
/// C[m x n] += op(A) op(B); element (i,p) of op(A) is a[i*ra + p*ca], and so on
unsafe fn gemm<A: El, C: El>(m: usize, n: usize, k: usize, a: *const A, ra: usize, ca: usize, b: *const f64, rb: usize, cb: usize, c: *mut C, ldc: usize) {
    let mut pa = vec![0.0; MC * KC]; let mut bufb = vec![0.0; KC * (n + NR)];
    let mut p0 = 0;
    while p0 < k {
        let kc = KC.min(k - p0);
        let mut j = 0; let mut o = 0;
        while j < n {
            let w = NR.min(n - j);
            for p in 0..kc { for x in 0..w { bufb[o + p * NR + x] = *b.add((p0 + p) * rb + (j + x) * cb) } for x in w..NR { bufb[o + p * NR + x] = 0.0 } }
            j += NR; o += NR * kc;
        }
        let mut i0 = 0;
        while i0 < m {
            let mc = MC.min(m - i0);
            let mut i = 0; let mut o = 0;
            while i < mc {
                let w = MR.min(mc - i);
                for p in 0..kc { for x in 0..w { pa[o + p * MR + x] = (*a.add((i0 + i + x) * ra + (p0 + p) * ca)).g() } for x in w..MR { pa[o + p * MR + x] = 0.0 } }
                i += MR; o += MR * kc;
            }
            let mut t = [0.0; MR * NR];
            let mut j = 0; let mut oj = 0;
            while j < n {
                let nw = NR.min(n - j);
                let mut i = 0; let mut oi = 0;
                while i < mc {
                    let mw = MR.min(mc - i);
                    kern(kc, pa.as_ptr().add(oi), bufb.as_ptr().add(oj), &mut t);
                    for x in 0..mw { let r = c.add((i0 + i + x) * ldc + j); for y in 0..nw { *r.add(y) = C::f((*r.add(y)).g() + t[x * NR + y]) } }
                    i += MR; oi += MR * kc;
                }
                j += NR; oj += NR * kc;
            }
            i0 += MC;
        }
        p0 += KC;
    }
}
/// C += op(A) op(B), block by block
fn mul<A: El, C: El>(c: &mut Ten<C>, a: &Ten<A>, ta: bool, b: &Ten, tb: bool) { mul_(c, a, ta, b, tb, f64::INFINITY) }
/// pmax: bound for the norm of every partial product (sum over a part of the inner index), if better than |a| |b|
fn mul_<A: El, C: El>(c: &mut Ten<C>, a: &Ten<A>, ta: bool, b: &Ten, tb: bool, pmax: f64) {
    let t0 = Instant::now();
    let mut jobs = vec![]; let mut kmax = 0;
    let ad = |k: usize| if ta { (a.q.dims[k], a.p.dims[k]) } else { (a.p.dims[k], a.q.dims[k]) };
    let bd = |k: usize| if tb { (b.q.dims[k], b.p.dims[k]) } else { (b.p.dims[k], b.q.dims[k]) };
    for (i, &k) in c.ks.iter().enumerate() {
        if a.at[k] == usize::MAX || b.at[k] == usize::MAX || c.at[k] == usize::MAX { continue }
        let ((m, l), (l2, n)) = (ad(k), bd(k));
        assert!(l == l2 && m == c.p.dims[k] && n == c.q.dims[k]);
        kmax = kmax.max(l); CLK[3].fetch_add(2 * m * n * l / 1000 * 1, Ordering::Relaxed);
        let mut x = 0; while x < m { jobs.push((i, k, x, (m - x).min(2 * MC), n, l)); x += 2 * MC }
    }
    jobs.sort_by_key(|j| std::cmp::Reverse(j.3 * j.4 * j.5));
    let cp: Vec<Ptr<C>> = c.m.iter_mut().map(|m| Ptr(m.as_mut_ptr())).collect();
    par(jobs.len(), &|j| {
        let (i, k, x, m, n, l) = jobs[j];
        let (ra, ca) = if ta { (1, a.q.dims[k]) } else { (a.q.dims[k], 1) };
        let (rb, cb) = if tb { (1, b.q.dims[k]) } else { (b.q.dims[k], 1) };
        unsafe { gemm(m, n, l, a.m[a.at[k]].as_ptr().add(x * ra), ra, ca, b.m[b.at[k]].as_ptr(), rb, cb, cp[i].0.add(x * n), n) }
    });
    let (na, nb) = (a.nu(), b.nu());
    if C::E > 0.0 { c.err += (kmax / KC + 1) as f64 * C::E * 2.0 * ((na * nb).min(pmax) + c.nu()) }
    // exact - float: propagated + rounding of the products and of the additions to c
    c.err += na * b.err + a.err * nb + (kmax + 40) as f64 * U * na * nb * 1.01;
    tick(0, t0);
}
/// recoupling (a b|c d) -> (a c|b d)
fn cross<E: El>(t: &Ten<E>) -> Ten<E> {
    let t0 = Instant::now();
    let (a, b, c, d) = (&t.p.a, t.p.b.as_ref().unwrap(), &t.q.a, t.q.b.as_ref().unwrap());
    let (p, q) = (pb(a, c), pb(b, d));
    let mut o = Ten::<E>::new(&p, &q);
    let op: Vec<Ptr<E>> = o.m.iter_mut().map(|m| Ptr(m.as_mut_ptr())).collect();
    let (oat, tq) = (&o.at, &t.q);
    let nj_ = a.irr.len() * c.irr.len();
    let mch = AtomicUsize::new(1);
    par(nj_, &|job| {
        let (ia, ic) = (job / c.irr.len(), job % c.irr.len());
        let (na, nc) = (a.n(ia), c.n(ic));
        let (mut ks, mut js, mut ko, mut jo, mut cf, mut buf, mut acc) = (vec![], vec![], vec![], vec![], vec![], vec![], vec![]);
        for ib in 0..b.irr.len() { for id in 0..d.irr.len() {
            let (nb, nd) = (b.n(ib), d.n(id));
            ks.clear(); ko.clear(); js.clear(); jo.clear();
            let (x, y) = (&t.p.off[ia][ib], &tq.off[ic][id]);
            let (mut i, mut j) = (0, 0);
            while i < x.len() && j < y.len() { if x[i].0 < y[j].0 { i += 1 } else if x[i].0 > y[j].0 { j += 1 } else { ks.push(x[i].0); ko.push((x[i].1, y[j].1)); i += 1; j += 1 } }
            if ks.is_empty() { continue }
            let (x, y) = (&p.off[ia][ic], &q.off[ib][id]);
            let (mut i, mut j) = (0, 0);
            while i < x.len() && j < y.len() { if x[i].0 < y[j].0 { i += 1 } else if x[i].0 > y[j].0 { j += 1 } else { js.push(x[i].0); jo.push((x[i].1, y[j].1)); i += 1; j += 1 } }
            if js.is_empty() { continue }
            mch.fetch_max(ks.len().max(js.len()), Ordering::Relaxed);
            coef(a.irr[ia], b.irr[ib], c.irr[ic], d.irr[id], &ks, &js, &mut cf);
            let (r, s) = (na * nb, nc * nd); let n = r * s;
            buf.clear();
            for (z, &k) in ks.iter().enumerate() {
                let m = &t.m[t.at[k]]; let ld = tq.dims[k];
                for x in 0..r { let o = (ko[z].0 + x) * ld + ko[z].1; for x in &m[o..o + s] { buf.push(x.g()) } }
            }
            for (w, &jj) in js.iter().enumerate() {
                acc.clear(); acc.resize(n, 0.0);
                for z in 0..ks.len() { let f = cf[z * js.len() + w]; if f != 0.0 { let src = &buf[z * n..(z + 1) * n]; for x in 0..n { acc[x] += f * src[x] } } }
                let (out, ld) = (&op[oat[jj]], q.dims[jj]);
                for xa in 0..na { for xb in 0..nb { for xc in 0..nc {
                    let s0 = ((xa * nb + xb) * nc + xc) * nd;
                    let d0 = (jo[w].0 + xa * nc + xc) * ld + jo[w].1 + xb * nd;
                    for z in 0..nd { unsafe { *out.0.add(d0 + z) = E::f(acc[s0 + z]) } }
                } } }
            }
        } }
    });
    // the exact map is orthogonal for the HS norm; |R| has norm <= sqrt(channels); each coefficient has relative error below 60 U
    let ch = mch.load(Ordering::Relaxed) as f64;
    o.err = t.err + ((ch + 62.0) * ch.sqrt() * U + 1.01 * E::E) * t.nu();
    tick(1, t0);
    o
}
/// swap the two row legs, with optional parity signs on the second (old first) row leg and on the last column leg
fn swap_rows<E: El>(t: &Ten<E>) -> Ten<E> {
    let (a, b) = (&t.p.a, t.p.b.as_ref().unwrap());
    let p = pb(b, a);
    let mut o = Ten::<E>::new(&p, &t.q); o.err = t.err;
    for ia in 0..a.irr.len() { for ib in 0..b.irr.len() { for (x, &(k, of)) in t.p.off[ia][ib].iter().enumerate() {
        if t.at[k] == usize::MAX { continue }
        let on = p.off[ib][ia][x]; assert_eq!(on.0, k);
        let (s, n, i) = (sgn(a.irr[ia], b.irr[ib], k), t.q.dims[k], t.at[k]);
        for xa in 0..a.n(ia) { for xb in 0..b.n(ib) {
            let (f, g) = ((of + xa * b.n(ib) + xb) * n, (on.1 + xb * a.n(ia) + xa) * n);
            for y in 0..n { o.m[i][g + y] = E::f(s * t.m[i][f + y].g()) }
        } }
    } } }
    o
}
/// multiply by the parity signs of the first row leg and the first column leg
fn signs(mut t: Ten) -> Ten {
    let sg = |p: &Pb| { let mut v: Vec<Vec<f64>> = p.dims.iter().map(|&d| vec![1.0; d]).collect(); let b = p.b.as_ref().unwrap();
        for ia in 0..p.a.irr.len() { for ib in 0..b.irr.len() { for &(k, o) in &p.off[ia][ib] { for x in 0..p.a.n(ia) { for y in 0..b.n(ib) { v[k][o + x * b.n(ib) + y] = p.a.sig[ia][x] } } } } } v };
    let (r, c) = (sg(&t.p), sg(&t.q));
    for i in 0..t.ks.len() { let k = t.ks[i]; let n = t.q.dims[k]; for x in 0..t.p.dims[k] { for y in 0..n { t.m[i][x * n + y] *= r[k][x] * c[k][y] } } }
    t
}
/// 3-leg tensor (a b|c): mode 1 -> (c b|a), mode 2 -> (b c|a), mode 3 -> (c a|b)
fn unfold(t: &Ten, mode: u8) -> Ten {
    let (a, b, c) = (&t.p.a, t.p.b.as_ref().unwrap(), &t.q.a);
    let (p, q) = match mode { 1 => (pb(c, b), ps(a)), 2 => (pb(b, c), ps(a)), _ => (pb(c, a), ps(b)) };
    let mut o = Ten::<f64>::new(&p, &q);
    for ic in 0..c.irr.len() { let k = c.irr[ic]; if t.at[k] == usize::MAX { continue } let nc = c.n(ic); let m = &t.m[t.at[k]];
        for ia in 0..a.irr.len() { for ib in 0..b.irr.len() { if let Some(&(_, of)) = t.p.off[ia][ib].iter().find(|x| x.0 == k) {
            let (na, nb, ka, kb) = (a.n(ia), b.n(ib), a.irr[ia], b.irr[ib]);
            let (list, z, f) = match mode { 1 => (&p.off[ic][ib], ka, sgn(ka, kb, k)), 2 => (&p.off[ib][ic], ka, 1.0), _ => (&p.off[ic][ia], kb, 1.0) };
            let on = list.iter().find(|x| x.0 == z).unwrap().1;
            let f = f * (dim(k) / dim(z)).sqrt(); let nz = q.dims[z]; let dst = &mut o.m[o.at[z]];
            for x in 0..na { for y in 0..nb { for w in 0..nc {
                let v = f * m[(of + x * nb + y) * nc + w];
                match mode { 1 => dst[(on + w * nb + y) * nz + x] = v, 2 => dst[(on + y * nc + w) * nz + x] = v, _ => dst[(on + w * na + x) * nz + y] = v }
            } } }
        } } }
    }
    o.err = t.err + 4.0 * U * t.nu();
    o
}

// ---------- weights: c_l / c_0 for f = sum c_l K_l (K_l reproducing kernel), and an upper bound of sum of c_l d_l beyond the cut
fn bessel(n: usize, x: f64) -> f64 { // I_n, positive series
    let mut t = 1.0; for i in 1..=n { t *= x / 2.0 / i as f64 }
    let (mut s, mut k) = (t, 1.0); while t > 1e-19 * s || k < x { t *= x * x / 4.0 / (k * (k + n as f64)); s += t; k += 1.0 } s
}
fn sbessel(l: usize, x: f64) -> f64 { // i_l
    let mut t = 1.0; for i in 1..=l { t *= x / (2 * i + 1) as f64 }
    let (mut s, mut k) = (t, 1.0); while t > 1e-19 * s || k < x { t *= x * x / 2.0 / (k * (2.0 * k + 2.0 * l as f64 + 1.0)); s += t; k += 1.0 } s
}
fn kdim(l: usize) -> f64 { match g() { G::O4 => ((l + 1) * (l + 1)) as f64, G::O3 => (2 * l + 1) as f64, G::O2 => if l == 0 { 1.0 } else { 2.0 }, G::Z2 => 1.0 } }
fn weights(kind: &str, beta: f64, tol: f64) -> (Vec<f64>, f64, f64, f64) { // c, tail, sup of f
    let one = |b: f64| -> Vec<f64> { (0..if g() == G::Z2 { 2 } else { 40 }).map(|l| match g() { G::O4 => 2.0 * bessel(l + 1, b) / b, G::O3 => sbessel(l, b), G::O2 => bessel(l, b), G::Z2 => if l == 0 { b.cosh() } else { b.sinh() } }).collect() };
    let mut c = match kind { "t" => vec![1.0, beta], "w" => one(beta), "m" => one(2.0 * beta).iter().map(|x| x * x).collect(), _ => panic!() };
    let c0 = c[0]; for x in c.iter_mut() { *x /= c0 }
    let sup: f64 = c.iter().enumerate().map(|(l, x)| x * kdim(l)).sum::<f64>() * (1.0 + 1e-14);
    let mut n = c.len(); let mut tail = if g() == G::Z2 { 0.0 } else { 1e-30 }; // beyond 40: below 1e-30 for beta <= 8
    while n > 1 && tail + c[n - 1] * kdim(n - 1) < tol * sup { n -= 1; tail += c[n] * kdim(n) }
    c.truncate(n); (c, tail * 1.0000001, sup, c0)
}
fn irr(l: usize) -> usize { match g() { G::O4 => l * B + l, G::O3 => 2 * l * B, G::O2 => if l == 0 { 0 } else { l + 1 }, G::Z2 => l } }
/// integral over a site of Y_a Y_b Y_c = gau v(a,b,c)
fn gau(a: usize, b: usize, c: usize) -> f64 {
    match g() {
        G::O4 => (((a + 1) * (b + 1) * (c + 1)) as f64).sqrt(),
        G::O3 => { let s = a + b + c; if s % 2 == 1 { return 0.0 } let h = s / 2; // sqrt(dimensions) times 3j(a b c; 0 0 0)
            let t = (fact(s - 2 * a) * fact(s - 2 * b) * fact(s - 2 * c) / fact(s + 1)).sqrt() * fact(h) / fact(h - a) / fact(h - b) / fact(h - c);
            t * (((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) as f64).sqrt() } // positive: the sign (-1)^h of the 3j symbol is absorbed by the real basis i^l Y_l
        G::O2 => if a + b + c == 0 { 1.0 } else { 2f64.sqrt() },
        G::Z2 => 1.0,
    }
}
fn tile(c: &[f64]) -> Ten {
    let leg = Leg { irr: (0..c.len()).map(irr).collect(), sig: vec![vec![1.0]; c.len()] };
    let p = pb(&leg, &leg);
    let mut t = Ten::<f64>::new(&p, &p);
    let label: Vec<usize> = { let mut v = vec![usize::MAX; NID]; for l in 0..64.min(if g() == G::O3 { 31 } else if g() == G::Z2 { 2 } else { 63 }) { v[irr(l)] = l } v };
    let mut e = 0.0;
    for a in 0..c.len() { for b in 0..c.len() { for &(k, o) in &p.off[a][b] { let j = label[k]; if j == usize::MAX { continue }
        for x in 0..c.len() { for y in 0..c.len() { if let Some(&(_, o2)) = p.off[x][y].iter().find(|z| z.0 == k) {
            // gau already contains the square roots of all three dimensions of the kernels
            let v = (c[a] * c[b] * c[x] * c[y]).sqrt() * gau(a, b, j) * gau(x, y, j) / dim(k);
            let i = t.at[k]; let n = p.dims[k]; t.m[i][o * n + o2] = v; e += dim(k) * v * v
        } } } } } }
    t.err = 200.0 * U * e.sqrt(); t
}

// ---------- one doubling
/// reduced state of a doubled leg, its best subspace P (isometry w), and theta = |Q rho Q|_HS
#[allow(clippy::type_complexity)]
fn reduce<E: El>(t: &Ten, qmax: f64, chimax: usize, ext: f64) -> (Ten, Option<Ten>, f64, f64, f64, f64, usize, Leg, f64, Vec<(usize, f64)>) {
    let ll = t.p.a.clone();
    // reduced state of a doubled leg
    let mut x = Ten::<f64>::new(&t.p, &t.p); mul(&mut x, t, false, t, true);
    let xc = cross(&x); drop(x);
    let mut r = Ten::<E>::new(&xc.p, &xc.p); mul(&mut r, &xc, false, &xc, true); drop(xc); let r = sig2(r);
    let mut rho = cross(&r); drop(r); peak("reduced state");
    // eigenvectors in the two parity sectors of the mirror (l1 l2) -> (l2 l1)
    let te = Instant::now();
    let nl = ll.irr.len();
    let mut tot = 0.0;
    let mut cand: Vec<(f64, usize, f64, Vec<f64>)> = vec![]; // (eigenvalue, L, parity, vector)
    let mut done: Vec<std::sync::Mutex<Vec<(f64, usize, f64, Vec<f64>)>>> = vec![];
    for _ in &rho.ks { done.push(std::sync::Mutex::new(vec![])) }
    let evs = std::sync::Mutex::new(Vec::<(f64, f64)>::new());
    let mut ord: Vec<usize> = (0..rho.ks.len()).collect(); ord.sort_by_key(|&i| std::cmp::Reverse(rho.p.dims[rho.ks[i]]));
    par(ord.len(), &|oi| {
        let i = ord[oi]; let k = rho.ks[i]; let n = rho.p.dims[k]; let m = &rho.m[i];
        let mut bas: [Vec<(usize, usize, f64)>; 2] = [vec![], vec![]];
        for ia in 0..nl { for ib in 0..=ia { if let Some(&(_, o)) = rho.p.off[ia][ib].iter().find(|z| z.0 == k) {
            let o2 = rho.p.off[ib][ia].iter().find(|z| z.0 == k).unwrap().1; let s = sgn(ll.irr[ia], ll.irr[ib], k);
            for x in 0..ll.n(ia) { for y in 0..ll.n(ib) {
                let (p, p2, e) = (o + x * ll.n(ib) + y, o2 + y * ll.n(ia) + x, s * ll.sig[ia][x] * ll.sig[ib][y]);
                if ia == ib && y > x { continue }
                if p == p2 { bas[if e > 0.0 { 0 } else { 1 }].push((p, p, 1.0)) } else { bas[0].push((p, p2, e)); bas[1].push((p, p2, -e)) }
            } }
        } } }
        for (h, bs) in bas.iter().enumerate() {
            let d = bs.len(); if d == 0 { continue }
            room(d * d * 24); let mut a = vec![0.0; d * d];
            let nr = |b: &(usize, usize, f64)| if b.0 == b.1 { 0.5 } else { 0.5f64.sqrt() };
            for x in 0..d { for y in 0..d { let (p, q) = (bs[x], bs[y]);
                a[x * d + y] = nr(&p) * nr(&q) * (m[p.0 * n + q.0].g() + p.2 * m[p.1 * n + q.0].g() + q.2 * m[p.0 * n + q.1].g() + p.2 * q.2 * m[p.1 * n + q.1].g()) } }
            for x in 0..d { for y in 0..x { let z = 0.5 * (a[x * d + y] + a[y * d + x]); a[x * d + y] = z; a[y * d + x] = z } }
            let w = eig(d, &mut a);
            { let mut x = evs.lock().unwrap(); for z in &w { x.push((z.max(0.0) * dim(k), dim(k))) } }
            let mut out = done[i].lock().unwrap();
            for z in d.saturating_sub((chimax as f64 * (1.0 + ext)) as usize)..d { if w[z] <= 1e-17 { continue }
                let mut v = vec![0.0; n];
                for (x, p) in bs.iter().enumerate() { let y = a[z * d + x]; if p.0 == p.1 { v[p.0] = y } else { v[p.0] = y * 0.5f64.sqrt(); v[p.1] = p.2 * y * 0.5f64.sqrt() } }
                out.push((w[z], k, if h == 0 { 1.0 } else { -1.0 }, v)) }
        }
    });
    for d in done { cand.append(&mut d.into_inner().unwrap()) }
    for (i, &k) in rho.ks.iter().enumerate() { let n = rho.p.dims[k]; for x in 0..n { tot += dim(k) * rho.m[i][x * n + x].g() } }
    cand.sort_by(|a, b| (b.0 * b.0 * dim(b.1)).total_cmp(&(a.0 * a.0 * dim(a.1))));
    let mut left = tot; let mut nk = 0; let mut l2: f64 = evs.lock().unwrap().iter().map(|x| x.0 * x.0 / x.1).sum();
    while nk < cand.len() && nk < chimax && l2.max(0.0).sqrt() > qmax * tot { left -= cand[nk].0 * dim(cand[nk].1); l2 -= cand[nk].0.powi(2) * dim(cand[nk].1); nk += 1 }
    let mut evs = evs.into_inner().unwrap(); evs.sort_by(|a, b| (b.0 * b.0 / b.1).total_cmp(&(a.0 * a.0 / a.1)));
    let ent: f64 = -evs.iter().map(|x| if x.0 > 0.0 { x.0 / tot * (x.0 / tot / x.1).ln() } else { 0.0 }).sum::<f64>();
    let mut tab = vec![]; { let mut rest = vec![0.0; evs.len() + 1]; for i in (0..evs.len()).rev() { rest[i] = rest[i + 1] + (evs[i].0 / tot).powi(2) / evs[i].1 } for n in [10, 20, 30, 40, 60, 80, 100, 150, 200, 300] { if n < evs.len() { tab.push((n, rest[n].sqrt())) } } }
    // states nk..nx form Q1; as many as the matrix of a column of two tiles (P P|Q1 Q1) allows
    let mut nx = cand.len().min(nk + (nk as f64 * ext) as usize);
    { let leg = |a: usize, b: usize| { let mut m = std::collections::BTreeMap::<usize, usize>::new(); for c in &cand[a..b] { *m.entry(c.1).or_insert(0) += 1 } Leg { irr: m.keys().cloned().collect(), sig: m.values().map(|&n| vec![1.0; n]).collect() } };
      let l = leg(0, nk); let dp = pb(&l, &l).dims.clone();
      while nx > nk { let q = leg(nk, nx); let dq = &pb(&q, &q).dims; let e: f64 = dp.iter().zip(dq).map(|(a, b)| *a as f64 * *b as f64).sum(); if e < 2.2e8 { break } nx = nk + (nx - nk) * 9 / 10 } }
    cand.truncate(nx);
    let mut cand: Vec<(f64, usize, f64, Vec<f64>, bool)> = cand.into_iter().enumerate().map(|(i, c)| (c.0, c.1, c.2, c.3, i < nk)).collect();
    cand.sort_by(|a, b| (a.1, b.0).partial_cmp(&(b.1, a.0)).unwrap());
    tick(2, te);
    let mkleg = |f: &dyn Fn(bool) -> bool| { let mut lw = Leg { irr: vec![], sig: vec![] };
        for c in &cand { if !f(c.4) { continue } if lw.irr.last() != Some(&c.1) { lw.irr.push(c.1); lw.sig.push(vec![]) } lw.sig.last_mut().unwrap().push(c.2) } lw };
    let lw = mkleg(&|_| true); let (lp, lq) = (mkleg(&|p| p), mkleg(&|p| !p));
    let psw = ps(&lw);
    let mut w = Ten::<f64>::new(&rho.p, &psw); // (l1 l2|L)
    let mut z = 0; let mut eta = 0.0f64;
    for (il, &k) in lw.irr.iter().enumerate() { let n = lw.n(il); let i = w.at[k];
        for x in 0..n { for (y, v) in cand[z + x].3.iter().enumerate() { w.m[i][y * n + x] = *v } }
        for x in 0..n { for y in 0..n { let s: f64 = cand[z + x].3.iter().zip(&cand[z + y].3).map(|(a, b)| a * b).sum(); eta += (s - if x == y { 1.0 } else { 0.0 }).powi(2) } }
        z += n }
    // distance (operator norm) of the stored W to an exact isometry with the same range
    let eta = eta.sqrt() + cand.iter().map(|c| c.3.len()).max().unwrap_or(1) as f64 * U * nx as f64;
    let part = |leg: &Leg, want: bool| { let mut o = Ten::<f64>::new(&rho.p, &ps(leg)); for (il, &k) in leg.irr.iter().enumerate() { let n = leg.n(il); let i = o.at[k];
        for (x, c) in cand.iter().filter(|c| c.1 == k && c.4 == want).enumerate() { for (y, v) in c.3.iter().enumerate() { o.m[i][y * n + x] = *v } } } o };
    let wp = part(&lp, true); let wq = if lq.irr.is_empty() { None } else { Some(part(&lq, false)) };
    // theta = |Q2 rho Q2|_HS, Q2 = 1 - P - Q1: bound for the price of a cut bond (pair of tiles across the bond) with a state of Q2 on it
    let theta = {
        let (nr, e0) = (rho.nu(), rho.err); rho.err = 0.0;
        // in place: rho -> Q rho -> Q rho Q
        // W is an isometry up to eta, so errors of a factor pass through it without growth (iso); only fresh rounding is added
        let iso = 1.0 + eta; let mut e = 0.0;
        let mut wr = Ten::<f64>::new(&rho.p, &psw); mul(&mut wr, &rho, true, &w, false); e += iso * wr.err; wr.err = 0.0;
        let mut wt = w.tr(); for m in wt.m.iter_mut() { for x in m.iter_mut() { *x = -*x } }
        let wn = wt.tr();
        let b = iso * wr.nu(); mul_(&mut rho, &wn, false, &wr, true, b); e += iso * rho.err; rho.err = 0.0;
        let mut rw = Ten::<f64>::new(&rho.p, &psw); mul(&mut rw, &rho, false, &w, false); e += iso * rw.err; rw.err = 0.0;
        let b = iso * rw.nu(); mul_(&mut rho, &rw, false, &wn, true, b);
        e += rho.err; rho.err = 0.0;
        if std::env::var("TRV").is_ok() { println!("     theta parts: value {:.2e} error of rho {:.2e} rounding {:.2e} eta {:.2e}", rho.nu(), e0, e, eta) }
        rho.nu() + e0 + e + 10.0 * eta * nr
    };
    drop(rho); drop(cand);
    (wp, wq, theta, eta, tot, left, nk, lp, ent, tab)
}
struct Step { b: f64, nd: f64, asym: f64, rot: bool, err: f64, lnscale: f64, q: f64, hs2: f64, chi: usize, chis: usize, full: f64, secs: f64, ent: f64, tab: Vec<(usize, f64)> }
/// t in channel (l d|u r), legs l=r and u=d. Returns the doubled and cut tile (u R|L d), scaled to norm 1.
fn step(t: &mut Ten, qmax: f64, chimax: usize, tols: f64, ext: f64) -> (Ten, Step) {
    let t0 = Instant::now();
    // the stored tile is taken as exact below; its distance din to the ideal (symmetrized) tile enters at the end:
    // doubling is bilinear and a contraction for the HS norm, so the doubled tile moves by at most dbl
    let din = t.err; t.err = 0.0; let t = &*t;
    let dbl = 2.0 * din * t.nu() + din * din;
    let (ll, lu) = (t.p.a.clone(), t.p.b.as_ref().unwrap().clone());
    let (w, wq, theta, eta, tot, left, nk, lw, ent, tab) = if ll.chi() > 60 { reduce::<f32>(t, qmax, chimax, ext) } else { reduce::<f64>(t, qmax, chimax, ext) };
    let t2 = signs(swap_rows(&t.tr()).tr()); // second row: mirror image of t, channel (l2 m|r2 d)
    // factorization of the first row: t = A B with A = (l1 m|s), B = A^T t
    let te = Instant::now();
    let mut s2 = Ten::<f64>::new(&t.p, &t.p); mul(&mut s2, t, false, t, true);
    let ev: Vec<std::sync::Mutex<(Vec<f64>, Vec<f64>)>> = s2.m.iter_mut().map(|m| std::sync::Mutex::new((vec![], std::mem::take(m)))).collect();
    let mut ord: Vec<usize> = (0..s2.ks.len()).collect(); ord.sort_by_key(|&i| std::cmp::Reverse(t.p.dims[s2.ks[i]]));
    par(ord.len(), &|o| { let i = ord[o]; let mut e = ev[i].lock().unwrap(); let n = t.p.dims[s2.ks[i]]; let w = eig(n, &mut e.1); e.0 = w });
    let ev: Vec<(Vec<f64>, Vec<f64>)> = ev.into_iter().map(|m| m.into_inner().unwrap()).collect();
    let mut all: Vec<(f64, usize, usize)> = vec![];
    for (i, &k) in s2.ks.iter().enumerate() { for (x, &e) in ev[i].0.iter().enumerate() { all.push((e.max(0.0) * dim(k), i, x)) } }
    all.sort_by(|a, b| a.0.total_cmp(&b.0));
    let (mut acc, mut cut) = (0.0, 0); let tn = t.n2();
    while cut < all.len() && acc + all[cut].0 < tols * tols * tn { acc += all[cut].0; cut += 1 }
    let mut keep: Vec<Vec<usize>> = vec![vec![]; s2.ks.len()]; for a in &all[cut..] { keep[a.1].push(a.2) }
    let ev: Vec<Vec<f64>> = ev.into_iter().enumerate().map(|(i, e)| { let n = t.p.dims[s2.ks[i]]; let mut o = Vec::with_capacity(keep[i].len() * n); for &z in &keep[i] { o.extend_from_slice(&e.1[z * n..(z + 1) * n]) } o }).collect();
    for k in keep.iter_mut() { for (j, z) in k.iter_mut().enumerate() { *z = j } } // positions in the compact list
    tick(2, te);
    let chis = all.len() - cut;
    // chunks of the s leg
    let nq = wq.as_ref().map_or(0, |w| w.q.a.chi());
    let maxs = (12_000_000 / (ll.chi() * lu.chi() * nk.max(nq)).max(1)).clamp(6, 400);
    let mut chunks: Vec<Vec<(usize, Vec<usize>)>> = vec![vec![]]; let mut cnt = 0;
    for i in 0..keep.len() { for part in keep[i].chunks(maxs) { if cnt + part.len() > maxs && cnt > 0 { chunks.push(vec![]); cnt = 0 } cnt += part.len(); chunks.last_mut().unwrap().push((i, part.to_vec())) } }
    let w1 = unfold(&w, 1); // (L l2|l1)
    let w2 = unfold(&w, 2); // (r2 R|r1)
    let mut tn_ = Ten::<f64>::new(&pb(&lu, &lw), &pb(&lw, &lu));
    let w2q = wq.as_ref().map(|w| unfold(w, 2)); // right leg in Q1
    let mut tq_ = wq.as_ref().map(|w| Ten::<f64>::new(&pb(&lu, &w.q.a), &pb(&lw, &lu))); // (u R|L d), R in Q1
    for ch in &chunks { peak("blocking");
        let ls = Leg { irr: ch.iter().map(|c| s2.ks[c.0]).collect(), sig: ch.iter().map(|c| vec![1.0; c.1.len()]).collect() };
        let pss = ps(&ls);
        let mut a = Ten::<f64>::new(&t.p, &pss);
        for (i, v) in ch { let k = s2.ks[*i]; let n = t.p.dims[k]; let ia = a.at[k]; for (x, &z) in v.iter().enumerate() { for y in 0..n { a.m[ia][y * v.len() + x] = ev[*i][z * n + y] } } }
        let mut bt = Ten::<f64>::new(&t.q, &pss); // B transposed: (u r|s)
        mul(&mut bt, t, true, &a, false); bt.err = 0.0; // B := the floating point result; the remainder is bounded below
        let (a1, b1) = (unfold(&a, 1), unfold(&bt, 3)); // (s m|l), (s u|r)
        let mut p = Ten::<f64>::new(&w1.p, &a1.p); mul(&mut p, &w1, false, &a1, true); // (L l2|s m)
        let p = cross(&p); // (L s|l2 m)
        let mut f = Ten::<f64>::new(&p.p, &t2.q); mul(&mut f, &p, false, &t2, false); drop(p); // (L s|r2 d)
        let f = cross(&swap_rows(&f)); // (s r2|L d)
        let mut e = Ten::<f64>::new(&b1.p, &w2.p); mul(&mut e, &b1, false, &w2, true); // (s u|r2 R)
        let e = cross(&e); // (s r2|u R)
        mul(&mut tn_, &e, true, &f, false); drop(e);
        if let (Some(w2), Some(tq)) = (&w2q, tq_.as_mut()) { let mut e = Ten::<f64>::new(&b1.p, &w2.p); mul(&mut e, &b1, false, w2, true); let e = cross(&e); mul(tq, &e, true, &f, false) }
    }
    // remainder of the factorization; |delta o t| <= |delta| |t|
    drop(t2); drop((w1, w2, w2q));
    // delta = t - A B in the first row. N(delta) <= S4 norm enters at the level of the undoubled tile; the lattice then has rows AB, t | t, (AB)^v
    // here A B is recomputed with B = A^T t, so it differs from the one used by rounding only (e0, counted twice)
    let mut ab = Ten::<f64>::new(&t.p, &t.q);
    { let ls = Leg { irr: (0..keep.len()).filter(|&i| !keep[i].is_empty()).map(|i| s2.ks[i]).collect(), sig: (0..keep.len()).filter(|&i| !keep[i].is_empty()).map(|i| vec![1.0; keep[i].len()]).collect() }; let pss = ps(&ls);
      let mut a = Ten::<f64>::new(&t.p, &pss); for i in 0..keep.len() { let (k, l) = (s2.ks[i], keep[i].len()); if l == 0 { continue } let n = t.p.dims[k]; let ia = a.at[k]; for x in 0..l { for y in 0..n { a.m[ia][y * l + x] = ev[i][x * n + y] } } }
      let mut bt = Ten::<f64>::new(&t.q, &pss); mul(&mut bt, t, true, &a, false); let eb = bt.err; bt.err = 0.0; mul(&mut ab, &a, false, &bt, true); ab.err += eb * a.nu(); }
    let e0 = 2.0 * ab.err; ab.err = 0.0;
    for (i, _) in t.ks.iter().enumerate() { for (b, a) in ab.m[i].iter_mut().zip(&t.m[i]) { *b = a - *b } }
    let ds = ab.nu() + e0;
    let nd = s4(&ab).min(ds) + e0; drop(ab);
    let nt = t.nu();
    let hs2 = tn_.n2();
    tn_.err += dbl + 3.0 * eta * hs2.sqrt() + 1e-14 * hs2.sqrt();
    // the pair estimate is needed for the doubled tile with A B: Q B changes by at most ds |t| in HS norm, and |Q B|_op^2 <= theta
    let theta = theta + 2.0 * theta.sqrt() * ds * nt + (ds * nt).powi(2);
    // pairs joined by a state of Q1: N <= norm on the torus of 2 x 2 pairs = |C C^T|^(1/2), C = column of two tiles with P on the left, Q1 on the right
    let th2 = theta;
    let th1 = match tq_ { None => 0.0, Some(mut x) => { x.err += 1e-14 * nt + 3.0 * eta * tot.sqrt(); let hs = x.nu(); let x = { let y = swap_rows(&x); drop(x); y }; let c = column(x); // (R u|L d)
        let (e, n) = (c.err, c.nu()); let (mut a, mut fr) = (0.0, 0.0f64);
        for (i, &k) in c.ks.iter().enumerate() { let (p, q) = (c.p.dims[k], c.q.dims[k]); let v: Vec<f64> = c.m[i].iter().map(|x| x.g()).collect();
            let (d, l, tr) = if p <= q { (p, q, false) } else { (q, p, true) }; let g = gram(&v, d, l, tr); a += dim(k) * g.iter().map(|x| x * x).sum::<f64>(); fr = fr.max((l + 40) as f64 * U * 1.01) }
        let v = (a.sqrt() * (1.0 + 1e-10) + 2.0 * n * e + e * e + fr * n * n).sqrt();
        if std::env::var("TRV").is_ok() { println!("     Q1: |X|^2 {:.2e}  N(pair) {:.2e}  Q2 {:.2e}", hs * hs / hs2, v / hs2, th2 / hs2) }
        v } };
    let theta = th1 + th2;
    let sc = hs2.sqrt();
    for m in tn_.m.iter_mut() { for x in m.iter_mut() { *x /= sc } }
    tn_.err = tn_.err / sc * (1.0 + 1e-14) + 1e-15;
    // the ideal tile of the next level is the stored one symmetrized under the reflections; symmetrizing is a projection and the exact cut tile
    // is symmetric, so the stored tile is within err of both
    let st = Step { b: (theta + dbl * (2.0 * tot.sqrt() + dbl)) / hs2, rot: true, nd, asym: 0.0, err: tn_.err, lnscale: sc.ln(), q: left / tot, hs2: tot / hs2, chi: nk, chis, full: lw.full(), secs: t0.elapsed().as_secs_f64(), ent, tab };
    (tn_, st)
}
/// average over the reflections of both directions; t in channel (l d|u r)
fn symmetrize(t: &Ten) -> Ten {
    let b = t.p.b.as_ref().unwrap().clone(); let a = t.p.a.clone();
    let mut v = cross(t); // (l u|d r), read as (l d|u r) of the mirrored tile, times sigma_l sigma_r
    let mut sr = vec![vec![]; NID]; let mut sc = vec![vec![]; NID];
    for k in 0..NID { sr[k] = vec![1.0; t.p.dims[k]]; sc[k] = vec![1.0; t.q.dims[k]] }
    for ia in 0..a.irr.len() { for ib in 0..b.irr.len() {
        for &(k, o) in &t.p.off[ia][ib] { for x in 0..a.n(ia) { for y in 0..b.n(ib) { sr[k][o + x * b.n(ib) + y] = a.sig[ia][x] } } }
        for &(k, o) in &t.q.off[ib][ia] { for x in 0..a.n(ia) { for y in 0..b.n(ib) { sc[k][o + y * a.n(ia) + x] = a.sig[ia][x] } } } } }
    for (i, &k) in t.ks.iter().enumerate() { let n = t.q.dims[k]; for x in 0..t.p.dims[k] { for y in 0..n { v.m[i][x * n + y] = 0.5 * (t.m[i][x * n + y] + sr[k][x] * sc[k][y] * v.m[i][x * n + y]) } } }
    // rotation by 180 degrees: entry [(l,d),(u,r)] from [(r,u),(d,l)]
    let mut o = Ten::<f64>::new(&t.p, &t.q);
    for (i, &k) in t.ks.iter().enumerate() {
        let n = t.q.dims[k]; let mut to = vec![(0usize, 0.0f64); n]; // row (l,d) <-> column (d,l), with sign
        for ia in 0..a.irr.len() { for ib in 0..b.irr.len() { if let Some(&(_, p)) = t.p.off[ia][ib].iter().find(|z| z.0 == k) { let q = t.q.off[ib][ia].iter().find(|z| z.0 == k).unwrap().1;
            for x in 0..a.n(ia) { for y in 0..b.n(ib) { to[p + x * b.n(ib) + y] = (q + y * a.n(ia) + x, sgn(a.irr[ia], b.irr[ib], k) * a.sig[ia][x] * b.sig[ib][y]) } } } } }
        for x in 0..n { let (cx, sx) = to[x]; for y in 0..n { let (cy, sy) = to[y]; // y = row index (r,u)
            o.m[i][x * n + cy] = 0.5 * (v.m[i][x * n + cy] + sx * sy * v.m[i][y * n + cx]) } }
    }
    o.err = 1e-13 * t.nu(); o
}
/// parity signs of both column legs: turns y y^T into y (S y)^T, the second tile being the mirror image of the first
fn sig2<E: El>(mut t: Ten<E>) -> Ten<E> {
    let q = t.q.clone(); let b = q.b.as_ref().unwrap();
    for i in 0..t.ks.len() { let k = t.ks[i]; let n = q.dims[k]; let mut s = vec![false; n];
        for ia in 0..q.a.irr.len() { for ib in 0..b.irr.len() { if let Some(&(_, o)) = q.off[ia][ib].iter().find(|z| z.0 == k) { for x in 0..q.a.n(ia) { for y in 0..b.n(ib) { s[o + x * b.n(ib) + y] = q.a.sig[ia][x] * b.sig[ib][y] < 0.0 } } } } }
        for row in t.m[i].chunks_mut(n) { for (x, f) in row.iter_mut().zip(&s) { if *f { *x = E::f(-x.g()) } } } }
    t
}
/// one column of two tiles, the second the mirror image; t in channel (r d|l u) or (l d|u r) up to the order of the last pair; result (l1 l2|r1 r2) or its transpose
fn column(t: Ten) -> Ten<f32> {
    let y = cross(&t); drop(t); // (R L|u d)
    let mut r = Ten::<f32>::new(&y.p, &y.p); mul(&mut r, &y, false, &y, true); drop(y);
    let r = sig2(r);
    cross(&r)
}
/// A A^T (or A^T A) for a d x l (l x d) matrix, in parallel
fn gram(a: &Vec<f64>, d: usize, l: usize, tr: bool) -> Vec<f64> {
    let mut o = vec![0.0f64; d * d]; let p = Ptr(o.as_mut_ptr()); let nj = (d + 191) / 192; let t1 = Instant::now(); CLK[3].fetch_add(2 * d * d * l / 1000, Ordering::Relaxed);
    let (r, c) = if tr { (1, d) } else { (l, 1) };
    par(nj, &|j| { let p = &p; let r0 = j * 192; let m = (d - r0).min(192); unsafe { gemm(m, d, l, a.as_ptr().add(r0 * r), r, c, a.as_ptr(), c, r, p.0.add(r0 * d), d) } }); tick(0, t1); o
}
#[repr(C)] struct Ru { t: [i64; 4], maxrss: i64, rest: [i64; 13] }
extern "C" { fn getrusage(w: i32, r: *mut Ru) -> i32; }
fn peak(at: &str) -> f64 { let mut r = Ru { t: [0; 4], maxrss: 0, rest: [0; 13] }; unsafe { getrusage(0, &mut r); } let g = r.maxrss as f64 / 1e9;
    if g > 5.9 { println!("STOPPED at {}: peak memory {:.2} GB is over the cap", at, g); std::process::exit(3) } g }
struct Fin { z: Vec<(f64, f64)>, top: Vec<(f64, usize)>, secs: f64 }
/// two tiles around the ring (direction of leg l), channel (l d|u r). ln Z for n = 2 and n = 4 tiles along the other direction.
/// norm of the torus of 2 x 2 mirrored copies: |t|_S4 of the matrix (l r|u d); it bounds N on every larger torus. t in channel (l d|u r)
fn s4(t: &Ten) -> f64 {
    let y = cross(&swap_rows(&t.tr()).tr());
    let mut g = Ten::<f64>::new(&y.q, &y.q); mul(&mut g, &y, true, &y, false);
    (g.nu()).sqrt()
}
fn finish(t: &mut Ten) -> Fin {
    let t0 = Instant::now();
    let din = t.err; t.err = 0.0; let nt = t.nu(); let t = &*t;
    let mut m = column(swap_rows(&t.tr()).tr()); peak("column"); // (l1 l2|r1 r2), the map M of one column of two tiles, symmetric
    let em = m.err; let nm = m.nu();
    println!("     final product: {:.2e} entries", m.m.iter().map(|x| x.len()).sum::<usize>() as f64);
    // tr M^4 and tr M^8 sector by sector; a sector with |M_K|^2 negligible is dropped and booked: sqrt(d_K) |M_K^2| <= sqrt(d_K) |M_K|^2
    let mut v: Vec<(f64, usize)> = m.ks.iter().enumerate().map(|(i, &k)| (dim(k).sqrt() * m.m[i].iter().map(|x| x.g() * x.g()).sum::<f64>() * (1.0 + 1e-9), i)).collect();
    v.sort_by(|a, b| a.0.total_cmp(&b.0)); let big = v.last().unwrap().0;
    let (mut n2, mut n4, mut dropped, mut fresh, mut top) = (0.0, 0.0, 0.0, 0.0f64, vec![]);
    for (x, i) in v {
        let k = m.ks[i]; let mk = std::mem::take(&mut m.m[i]);
        if dropped + x < 1e-5 * big { dropped += x; continue }
        let n = m.p.dims[k]; let md: Vec<f64> = mk.iter().map(|x| x.g()).collect(); drop(mk);
        let m2 = gram(&md, n, n, false); drop(md); let m4 = gram(&m2, n, n, false);
        let f = |x: &Vec<f64>| x.chunks(4096).map(|c| c.iter().map(|y| y * y).sum::<f64>()).sum::<f64>();
        let (a, b) = (f(&m2), f(&m4)); n2 += dim(k) * a; n4 += dim(k) * b; top.push(((b / a).powf(0.25), k));
        fresh = fresh.max((n + 40) as f64 * U * 1.01);
    }
    top.sort_by(|a: &(f64, usize), b| b.0.total_cmp(&a.0)); top.truncate(4);
    let (n2, n4) = (n2.sqrt(), n4.sqrt());
    // errors in HS norm (d_K >= 1, so all products are contractions): M, then M^2, then M^4
    let e2 = 2.0 * nm * em + em * em + fresh * nm * nm + dropped; let e4 = 2.0 * n2 * (e2 + 1e-10 * n2) + e2 * e2 + fresh * n2 * n2 * (1.0 + 1e-9);
    let f = |n: f64, e: f64, tiles: i32| { let r = 1e-10 + (e + (nt + din).powi(tiles) - nt.powi(tiles)) / n; (2.0 * (n.ln() + (-r).ln_1p()), 2.0 * (n.ln() + r.ln_1p())) };
    Fin { z: vec![f(n2, e2, 4), f(n4, e4, 8)], top, secs: t0.elapsed().as_secs_f64() }
}
/// ln Z of the original model in units of the first tile, from the last tile back through all cuts. (n,m): tiles across and along at the last step.
fn back(z: (f64, f64), n: usize, steps: &[Step], ini: (f64, f64)) -> (f64, f64) {
    let (mut lo, mut hi) = z; let (mut n, mut m) = (n, 2usize);
    let cut = |lo: f64, hi: f64, n: usize, m: usize, th: f64, err: f64, ls: f64, nd: f64| -> (f64, f64) {
        assert!(n % 4 == 0 && m % 2 == 0);
        let v = (n * m) as f64;
        // N of the exact cut tile, in units of the scaled tile
        let al = (lo / v).exp() * (1.0 - 1e-13) - err; let ah = (hi / v).exp() * (1.0 + 1e-13) + err;
        if !(al > 0.0) { return (f64::NEG_INFINITY, f64::INFINITY) }
        // two stages of v/2 pairs each. If X = N(pair) of the finer object and x = X(cut), then |X - x| <= th (triangle inequality)
        // Lower side: Z = tr (C C^T)^(n/2), C the map of one column of tiles; the cut replaces C by P C P', whose singular values are not larger.
        // So Z(cut) <= Z and no term th is needed there.
        let (xl, xh) = (al * al, ah * ah + 2.0 * th);
        // now N of the doubled tile with A B; x = N(t): x^2 - x nd <= N(doubled) <= x^2 + x nd
        let (c0, c1) = ((0.5 * xl.ln() + ls).exp(), (0.5 * xh.ln() + ls).exp());
        let (x0, x1) = ((c0 + nd * nd / 4.0).sqrt() - nd / 2.0, (c1 + nd * nd / 4.0).sqrt() + nd / 2.0);
        (2.0 * v * x0.ln() - 1e-12 * v, 2.0 * v * x1.ln() + 1e-12 * v)
    };
    for s in steps.iter().rev() { let r = cut(lo, hi, n, m, s.b, s.err + s.asym, s.lnscale, s.nd); lo = r.0; hi = r.1; let k = if s.rot { (2 * m, n) } else { (n, 2 * m) }; n = k.0; m = k.1 }
    // cut of the expansion at the start, first one direction, then the other; (n, m) is now the torus in unit tiles
    let v = (n * m) as f64; let (lo, hi) = ((lo / v).exp() - ini.1, (hi / v).exp() + ini.1);
    (v * lo.ln() - 1e-12 * v, v * 0.5 * (hi * hi + 4.0 * ini.0).ln() + 1e-12 * v)
}
/// share of each step in the relative error of Z(2L x 2L): cuts, and factorization plus rounding
fn shares(z: (f64, f64), n: usize, steps: &[Step]) {
    let (mut l, mut n, mut m) = (0.5 * (z.0 + z.1), n, 2usize);
    let (mut o, mut cv) = (vec![], vec![]);
    for (i, s) in steps.iter().enumerate().rev() { let v = (n * m) as f64; let a = (l / v).exp(); cv.push(format!("{}: {:.1}", i + 1, v * s.hs2 / a / a)); o.push(format!("{}: {:.1e}+{:.1e}", i + 1, v * s.b / a / a, v * ((s.err + s.asym) / a + s.nd / (a * s.lnscale.exp()).sqrt()))); l += v * s.lnscale; let k = if s.rot { (2 * m, n) } else { (n, 2 * m) }; n = k.0; m = k.1 }
    o.reverse(); cv.reverse(); println!("     share per unit of theta(chi): {}", cv.join("  "));
    println!("     shares of the error of ln Z(2L x 2L), cut + factorization: {}", o.join("  "));
}
fn run(kind: &str, par_: f64, lmax: usize, eta: f64, chi: usize, tols: f64) {
    let t0 = Instant::now();
    let (c, tail, sup, c0) = weights(kind, par_, 1e-9_f64.min(eta * 1e-4 / (lmax * lmax) as f64));
    let mut t = tile(&c); let nn = t.n2().sqrt();
    for m in t.m.iter_mut() { for x in m.iter_mut() { *x /= nn } } t.err /= nn; t.err += 1e-15;
    // first tile: the pair across a cut bond is f_Q(s.s') f f f f f f with f_Q <= tail, f <= sup, so its HS norm is at most tail sup^6
    let ini = (tail * sup.powi(6) / nn / nn * 1.0000001, t.err);
    println!("# {:?} {} par={} L={} eta={:.1e} chi={} tols={:.0e} irreps={} tail={:.1e}", g(), kind, par_, lmax, eta, chi, tols, c.len(), tail);
    let ext: f64 = std::env::var("TRQ").ok().map_or(1.0, |x| x.parse().unwrap());
    let mut steps: Vec<Step> = vec![];
    // tile h x w (h along leg l) from 1 x 1 to L x L/4: h, w, h, w, ..., h, h
    let k = lmax.trailing_zeros() as usize; let mut plan = vec![]; for i in 0..k { plan.push('h'); if i + 2 < k { plan.push('w') } }
    let nst = plan.len(); let (mut h, mut w) = (1usize, 1usize);
    for i in 0..nst {
        
        if plan[i] == 'h' { h *= 2 } else { w *= 2 }
        let vb = 4 * lmax * lmax / (h * w); // tiles of the 2L x 2L torus after this doubling
        let frac = 0.6f64.powi((nst - 1 - i) as i32) * 0.4;
        let (tn, mut st) = step(&mut t, eta * frac / vb as f64, chi, tols * frac / vb as f64, ext);
        st.rot = i > 0 && plan[i] != plan[i - 1];
        println!("step {:2} {} leg={} chi={} full={:.0} chis={} theta={:.2e} err={:.1e} {:.1}s  S={:.3}", i + 1, plan[i], if plan[i] == 'h' { h } else { w }, st.chi, st.full, st.chis, st.b, st.err, st.secs, st.ent);
        println!("     theta(chi): {}", st.tab.iter().map(|x| format!("{}:{:.1e}", x.0, x.1)).collect::<Vec<_>>().join(" "));
        steps.push(st);
        // next step in the same direction, or the end: doubled leg stays leg l
        let tn = if i + 1 == nst || plan[i + 1] == plan[i] { tn.tr() } else { tn };
        t = symmetrize(&tn);
        let mut df = tn; df.err = 0.0; for i in 0..df.m.len() { for (a, b) in df.m[i].iter_mut().zip(&t.m[i]) { *a -= b } }
        let a = df.n2().sqrt(); let st = steps.last_mut().unwrap(); st.asym = s4(&df).min(a * (1.0 + 1e-10)) + t.err;
        println!("     factorization: N(delta)<={:.2e}; asymmetry HS {:.2e} S4 {:.2e}; entries {:.1e}; {:.0} Gflop/s; peak {:.1} GB", st.nd, a, st.asym, t.m.iter().map(|m| m.len()).sum::<usize>() as f64, CLK[3].load(Ordering::Relaxed) as f64 / 1e0 / CLK[0].load(Ordering::Relaxed) as f64, peak("step"));
    }
    let l = lmax; let f = finish(&mut t);
    let (z2, z4) = (back(f.z[0], 4, &steps, ini), back(f.z[1], 8, &steps, ini));
    let d = (f.z[0].0 + f.z[0].1) - 0.5 * (f.z[1].0 + f.z[1].1);
    let (dl, dh) = (2.0 * z2.0 - z4.1, 2.0 * z2.1 - z4.0);
    shares(f.z[1], 8, &steps);
    let ms = if f.top.len() > 1 { -(f.top[1].0 / f.top[0].0).ln() / w as f64 } else { 0.0 };
    println!("L={:3} D={:.6} certified [{:.6}, {:.6}] half-width {:.2e} | lnZ(Lx2L)=[{:.7},{:.7}] mass={:.5} (rep {}) mL={:.2} fin {:.1}s total {:.1}s", l, d, dl.max(0.0), dh, 0.5 * (dh - dl), z2.0, z2.1, ms, f.top.get(1).map_or(0, |x| x.1), ms * l as f64, f.secs, t0.elapsed().as_secs_f64());
    // ln Z of the unnormalized model, for the convexity argument (interval.py): add (number of bonds) ln c_0, and undo the scale of the first tile
    let (b2, b4) = (4.0 * (l * l) as f64 * c0.ln(), 8.0 * (l * l) as f64 * c0.ln()); let (s2, s4) = (2.0 * (l * l) as f64 * nn.ln(), 4.0 * (l * l) as f64 * nn.ln());
    println!("FULL {:?} {} {} {} {:.12} {:.12} {:.12} {:.12}", g(), kind, par_, l, z2.0 + b2 + s2 - 1e-9, z2.1 + b2 + s2 + 1e-9, z4.0 + b4 + s4 - 1e-9, z4.1 + b4 + s4 + 1e-9);
    println!("# time: products {:.1}s recoupling {:.1}s eigen {:.1}s", CLK[0].load(Ordering::Relaxed) as f64 * 1e-6, CLK[1].load(Ordering::Relaxed) as f64 * 1e-6, CLK[2].load(Ordering::Relaxed) as f64 * 1e-6);
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "run" => {
            GR.set(match a[2].as_str() { "o4" => G::O4, "o3" => G::O3, "o2" => G::O2, "is" => G::Z2, _ => panic!() }).unwrap();
            let f = |i: usize| a[i].parse::<f64>().unwrap();
            if a.len() > 9 { NT.store(f(9) as usize, Ordering::Relaxed) }
            run(&a[3], f(4), f(5) as usize, f(6), f(7) as usize, f(8));
        }
        "test" => for gr in [G::O4] { let _ = GR.set(gr); },
        _ => panic!(),
    }
}
