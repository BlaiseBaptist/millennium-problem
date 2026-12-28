// Simulation state on the GPU: links at levels 0..n, block averages Q, masks.
use crate::{gpu::*, lat::*}; use ash::vk::DescriptorSet;
pub struct Sim { pub g: Gpu, pub l: Vec<usize>, pub u: Vec<Buf>, pub q: Vec<Buf>, pub m: Vec<Buf>, pub acc: Buf, lp: Buf, lo: Buf, set: Vec<DescriptorSet>, lset: Vec<DescriptorSet>,
    pub beta: f64, pub p: f64, pub c: f64, pub u1: bool, pub seed: u32, pub count: u32, classes: Vec<(Vec<Vec<u8>>, usize)>, npaths: u32, pub mode_h: bool }
impl Sim {
    /// levels = number of block steps; slots = accumulators at level 1
    pub fn new(l0: usize, levels: usize, slots: usize, beta: f64, p: f64, c: f64, u1: bool, seed: u32) -> Sim {
        let mut g = Gpu::new("shaders", u1); let l: Vec<usize> = (0..=levels).map(|i| l0 >> i).collect(); assert!(l[levels]%2 == 0 || levels == 0);
        let l2 = l.clone(); let n = |i: usize| 4*l2[i].pow(4);
        let u: Vec<Buf> = (0..=levels).map(|i| g.buf(16*n(i))).collect(); let q: Vec<Buf> = (0..=levels).map(|i| g.buf(if i == 0 {16} else {16*n(i)})).collect(); let m: Vec<Buf> = (0..=levels).map(|i| g.buf(if i == 0 {16} else {4*n(i)})).collect();
        let acc = g.buf(if levels > 0 { 16*n(1)*slots.max(1) } else {16}); let ln = g.buf(4*8192); let lp = g.buf(8*4096); let lo = g.buf(48*(l0.pow(4)/64+1));
        let t: Vec<f32> = (0..8192).map(|i| lnn(i as f64/64., u1) as f32).collect(); g.write(ln, &t);
        let dmy = g.buf(16);
        let set = (0..levels).map(|i| g.set([u[i], if i == 0 {dmy} else {q[i]}, u[i+1], q[i+1], m[i+1], ln, acc, lp])).collect();
        let lset = (0..=levels).map(|i| g.set([u[i], dmy, dmy, dmy, dmy, ln, lo, lp])).collect();
        let set: Vec<DescriptorSet> = if levels == 0 { vec![g.set([u[0], dmy, dmy, dmy, dmy, ln, acc, lp])] } else { set };
        let mut s = Sim { g, l, u, q, m, acc, lp, lo, set, lset, beta, p, c, u1, seed, count: 0, classes: vec![], npaths: 0, mode_h: true };
        for i in 0..=levels { let v: Vec<F4> = vec![[1., 0., 0., 0.]; n(i)]; let b = s.u[i]; s.g.write(b, &v); if i > 0 { s.mask(i, &vec![1f32; n(i)]) } } s }
    pub fn n(&self, i: usize) -> usize { 4*self.l[i].pow(4) }
    pub fn mask(&mut self, i: usize, m: &[f32]) { let b = self.m[i]; self.g.write(b, m) }
    fn pc(&self, lev: usize) -> Pc { Pc { l: self.l[lev] as u32, seed: self.seed, sweep: self.count, p: self.p as f32, c: self.c as f32, beta: if lev == 0 { self.beta as f32 } else { 0. }, h: if lev == 0 { 0. } else { self.p as f32 }, ..Default::default() } }
    /// one heat bath pass and `or` overrelaxation passes on level lev; con: with the factors of the next level
    pub fn sweep(&mut self, lev: usize, or: usize, con: bool) { for r in 0..=or { self.count += 1; let mut pc = self.pc(lev); pc.mode = (r > 0) as u32 | (con as u32) << 1;
        for off in 0..16 { for par in 0..2 { for mu in 0..4 { pc.off = off; pc.par = par; pc.mu = mu; let n = self.n(lev)/128; self.g.run(UPDATE, self.set[lev.min(self.set.len()-1)], &pc, n); } } } } }
    fn blk(&mut self, lev: usize, mode: u32, slot: usize, thr: f32) { self.count += 1; let mut pc = self.pc(lev); pc.mode = mode; pc.slot = slot as u32; if mode == 1 { pc.c = thr } let n = self.n(lev+1); self.g.run(BLOCK, self.set[lev], &pc, n); }
    /// Q of level lev+1 from the links of level lev
    pub fn block(&mut self, lev: usize) { self.blk(lev, 0, 0, 0.) }
    /// draw the links of level lev+1 from T; all of them, or only the free ones
    pub fn draw(&mut self, lev: usize, all: bool) { self.blk(lev, 1, 0, if all { 2. } else { 0.5 }) }
    pub fn top(&self) -> usize { self.l.len()-1 }
    pub fn acc(&mut self, slot: usize) { let t = self.top()-1; self.blk(t, 2, slot, 0.) }
    pub fn clear(&mut self, slot: usize) { let t = self.top()-1; self.blk(t, 3, slot, 0.) }
    /// sweep of all levels below the fixed top level, and recomputation of the block averages
    pub fn csweep(&mut self, or: usize) { for i in 0..self.top() { self.sweep(i, or, true) } }
    pub fn refresh(&mut self) { for i in 0..self.top() { self.block(i) } }
    pub fn links(&mut self, i: usize) -> Vec<V4> { let (b, n) = (self.u[i], self.n(i)); self.g.read::<F4>(b, 0, n).into_iter().map(v4).collect() }
    pub fn qs(&mut self, i: usize) -> Vec<V4> { let (b, n) = (self.q[i], self.n(i)); self.g.read::<F4>(b, 0, n).into_iter().map(v4).collect() }
    pub fn slot(&mut self, k: usize) -> Vec<V4> { let (b, n) = (self.acc, self.n(self.top())); self.g.read::<F4>(b, k*n, n).into_iter().map(v4).collect() }
    pub fn put(&mut self, i: usize, v: &[V4]) { let b = self.u[i]; let w: Vec<F4> = v.iter().map(|a| f4(*a)).collect(); self.g.write(b, &w) }
    /// loop classes to measure: representatives and power of the trace
    pub fn classes(&mut self, c: Vec<(Vec<Vec<u8>>, usize)>) { let mut t: Vec<(u32, u32)> = vec![]; for (i, (ps, pw)) in c.iter().enumerate() { for p in ps { let mut x = 0u32; for (j, s) in p.iter().enumerate() { x |= (*s as u32) << (4*j) } t.push((x, p.len() as u32 | (i as u32) << 8 | (*pw as u32) << 16)) } }
        t.sort(); assert!(c.len() <= 12 && t.len() <= 4096); self.npaths = t.len() as u32; let fl: Vec<[u32; 2]> = t.iter().map(|a| [a.0, a.1]).collect(); let b = self.lp; self.g.write(b, &fl); self.classes = c; }
    /// sums over the lattice at level i, divided by the number of loops
    pub fn measure(&mut self, i: usize) -> Vec<f64> { let mut pc = self.pc(i); pc.n = self.npaths; let v = self.l[i].pow(4); self.g.run(LOOPS, self.lset[i], &pc, v); let gr = v.div_ceil(64); let b = self.lo; let r = self.g.read::<F4>(b, 0, 3*gr);
        let mut s = vec![0f64; 12]; for (k, x) in r.iter().enumerate() { for j in 0..4 { s[4*(k%3)+j] += x[j] as f64 } } self.classes.iter().enumerate().map(|(j, c)| s[j]/(v*c.0.len()) as f64).collect() }
}
