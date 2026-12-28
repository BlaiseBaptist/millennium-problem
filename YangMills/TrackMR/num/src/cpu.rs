// Independent f64 reference: Metropolis with the action recomputed from path products by brute force.
use crate::lat::*;
pub struct Cpu { pub fine: Geo, pub co: Geo, pub u: Vec<V4>, pub v: Vec<V4>, pub m: Vec<bool>, pub beta: f64, pub p: f64, pub c: f64, pub u1: bool, pub r: Rng }
impl Cpu {
    fn walk(&self, mut s: usize, st: &[(usize, bool)]) -> V4 { let mut w = [1., 0., 0., 0.]; for &(d, f) in st { if f { w = mul(w, self.u[4*s+d]); s = self.fine.up(s, d) } else { s = self.fine.dn(s, d); w = mul(w, dag(self.u[4*s+d])) } } w }
    pub fn q(&self, cs: usize, mu: usize) -> V4 { let x = self.co.x(cs); let s = self.fine.i([2*x[0], 2*x[1], 2*x[2], 2*x[3]]); let mut q = sc(self.walk(s, &[(mu, true), (mu, true)]), 1.-self.c);
        for n in 0..4 { if n != mu { for f in [true, false] { addto(&mut q, self.walk(s, &[(n, f), (mu, true), (mu, true), (n, !f)]), self.c/6.) } } } q }
    fn plaqs(&self, s: usize, mu: usize) -> f64 { let mut t = 0.; for n in 0..4 { if n != mu { for f in [true, false] { t += self.walk(s, &[(mu, true), (n, f), (mu, false), (n, !f)])[0] } } } t }
    fn weight(&self) -> f64 { let mut w = 0.; for cs in 0..self.co.v { for mu in 0..4 { let l = 4*cs+mu; if self.m[l] { let q = self.q(cs, mu); w += self.p*dot(self.v[l], q) - lnn(self.p*dot(q, q).sqrt(), self.u1) } } } w }
    pub fn sweep(&mut self, step: f64, con: bool) -> f64 { let mut acc = 0; let mut w = if con { self.weight() } else { 0. }; for s in 0..self.fine.v { for mu in 0..4 { let o = self.u[4*s+mu]; let a = self.beta*self.plaqs(s, mu); let e = self.r.near(step, self.u1); self.u[4*s+mu] = mul(e, o);
        let b = self.beta*self.plaqs(s, mu); let w2 = if con { self.weight() } else { 0. }; if self.r.u() < (b-a+w2-w).exp() { w = w2; acc += 1 } else { self.u[4*s+mu] = o } } } acc as f64/(4*self.fine.v) as f64 }
    pub fn plaq(&self) -> f64 { let mut t = 0.; for s in 0..self.fine.v { for mu in 0..4 { t += self.plaqs(s, mu) } } t/(24*self.fine.v) as f64 }
}
