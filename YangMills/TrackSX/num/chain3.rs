// Pilot 1: the doubling chain in 3D. Directions 0 (side 2, final), 1, 2 (sides 4). Floating point; the comparison tests the inequality and the size of the loss.
include!("net.rs"); include!("small.rs");
fn main() {
    let fc = Fac::new(); let t0 = std::time::Instant::now();
    for (b, cs, cl) in [(0.8, 13.5, 10.0), (1.0, 11.8, 8.8), (1.3, 9.9, 7.5)] {
        let u: Vec<f64> = (0..8).map(|k| uu(k, b)).collect(); let c: Vec<f64> = (0..8).map(|k| (k + 1) as f64 * u[k]).collect(); let q = u[1].powi(8);
        let tw = |v: bool| -> Vec<f64> { c.iter().enumerate().map(|(j, x)| if v && j % 2 == 1 { -x } else { *x }).collect() };
        // T_1 on the slice (0,2) = 2x2, magnetic twist m in the plane (0,2)
        let g = Graph::new(&[2, 2], &[true, true]); let t: Vec<Tr> = [false, true].iter().map(|&m| traces(&g, &fc, &|p| tw(m && twisted(&g, p, (0, 1))), &u, cs, 1e-7)).collect();
        eprintln!("sheet done {:.1}s dim {} drop {:.1e}", t0.elapsed().as_secs_f64(), t[0].dim, t[0].drop); let z222: f64 = t[0].t2.iter().sum(); let z242: f64 = t[0].t4.iter().sum();
        // sectors of T_2 on (0:2, 1:4): N_(e0,e1)(2) = 1/2 sum_k0 (-1)^(e0 k0) sum_(e: e_2 = e1) tr_e T_1^4 ; sector bit 1 of the slice is direction 2
        let n = |e0: usize, e1: usize| -> f64 { 0.5 * (0..2).map(|k| (if e0 * k == 1 { -1.0 } else { 1.0 }) * (0..4).filter(|s| s >> 1 == e1).map(|s| t[k].t4[s]).sum::<f64>()).sum::<f64>() };
        let up: f64 = (0..4).map(|e| n(e & 1, e >> 1).powi(2)).sum(); let crude = z242 * z242;
        // independent: T_2 on the slice (0,1) = 2x4
        let h = Graph::new(&[2, 4], &[true, true]); let s = traces(&h, &fc, &|_| c.clone(), &u, cl, 3e-6); let z2: f64 = s.t2.iter().sum(); let z4: f64 = s.t4.iter().sum();
        eprintln!("t"); println!("beta {b} u {:.5} q {q:.3e} dims {} {} drops {:.1e} {:.1e}", u[1], t[0].dim, s.dim, t[0].drop, s.drop);
        println!("  ln Z(222) {:.8} ln Z(242) {:.8} | same from the 2x4 slice {:.8} difference {:.1e}", z222.ln(), z242.ln(), z2.ln(), z242.ln() - z2.ln());
        for e in 0..4 { println!("  sector {e}: tr T^2 chain {:.9} direct {:.9}   tr T^4 bound {:.3e} direct {:.3e}", n(e & 1, e >> 1), s.t2[e], n(e & 1, e >> 1).powi(2), s.t4[e]); }
        println!("  ln Z(244): chain {:.8} direct {:.8} excess {:.3e} = {:.1} q (predicted 40 q); without sectors {:.3e}", up.ln(), z4.ln(), up.ln() - z4.ln(), (up.ln() - z4.ln()) / q, crude.ln() - z4.ln());
        // upper bound of ln Z(4^3): T on the slice (4,4), extent 2 -> 4, from Z(2,4,4) (all sectors together: crude) ; lower bound from the open cube
        // N = open cube, six faces with coupling b(1 + 2 d) (two dressings each), D3 = one plaquette, D2 = open cylinder, D1 = 4x4 torus, all exact in 2D
        let mut best = (f64::MIN, 0.0); for s in 0..40 { let d = s as f64 * 0.0005; let gc = Graph::new(&[2, 2], &[false, false]); let w = |bb: f64| -> Vec<f64> { (0..8).map(|k| (k + 1) as f64 * 2.0 * bessel(k as i32 + 1, bb) / bb).collect() }; // unnormalized
            let l = |bb: f64| (2.0 * bessel(1, bb) / bb).ln(); let _ = &gc; let sph = |bs: [f64; 6]| -> f64 { (0..8).map(|k| { let mut x = ((k + 1) as f64).powi(2); for bb in bs { x *= w(bb)[k] / (k + 1) as f64; } x }).sum::<f64>().ln() };
            // stage weights: h = exp(b d x) in every stage; planes (0,1): stage 3; (0,2): stage 2; (1,2): stage 1
            let cube = sph([b * (1.0 + d); 6]); let d3 = l(b * (1.0 + 2.0 * d)); // plane (0,1) in D3 : f h3^2
            let d2 = l(b * (1.0 + 2.0 * d)); // open cylinder (0 open 2) x (2 periodic 4), one plaquette row: free, plane (0,2): f h2^2
            let bt = b * (1.0 + 2.0 * d); let d1 = 16.0 * l(bt) + (0..8).map(|k| uu(k, bt).powi(16)).sum::<f64>().ln();
            // ln Z(444) >= 4 (ln N1 - ln D1), ln N1 >= 4 (ln N2 - 4 D2'), ln N2 >= 4 (cube - D3)
            let lo = 64.0 * (cube - d3) - 16.0 * 4.0 * d2 - 4.0 * d1 - 192.0 * l(b); if lo > best.0 { best = (lo, d); } }
        println!("  ln Z(444): lower bound {:.8} (dressing {:.4}), upper bound 2 ln Z(244) = {:.8}, gap {:.2e}, D3(beta,2) in [0, {:.6}]", best.0, best.1, 2.0 * up.ln(), 2.0 * up.ln() - best.0, 2.0 * up.ln() - best.0);
    }
}
