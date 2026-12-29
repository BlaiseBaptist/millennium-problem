include!("net.rs"); include!("core.rs"); include!("half.rs");
fn main() { let fc = Fac::new(); let sl = slice(); let g = &sl.g; let mk = |ls: &[usize]| -> Key { let mut l = vec![0i32; g.ne]; for &x in ls { l[x] = 1; } for e in g.nl..g.ne { let (p, q) = g.vpair[e - g.nl]; l[e] = (l[p] + l[q]) % 2; } g.pack(&l) };
    let pz = |a: usize, b: usize| g.plinks[(0..g.plaq.len()).find(|&p| g.ptype[p] == (a, b) && g.ppos[p] == 0).unwrap()].to_vec();
    for b in [0.7, 0.83, 1.66] { let tb = tabs(&wilson(b)); println!("sup of the weight {:.4}", wilson(b).whole(0, 0.0));
        for thr in [1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8] { if b > 1.0 && thr < 1e-5 { continue; } let t = std::time::Instant::now(); let r = elem(&sl, &fc, &tb, 0, 0, thr); print!("beta {b} thr {thr:.0e} M00 {:.9} (m=1 {:.9}, m=4 {:.9}, m=7 {:.9}) err {:.2e} peak {} {:.3}s", r.0[0], r.0[1], r.0[4], r.0[7], r.1, r.2, t.elapsed().as_secs_f64());
            for (n, x) in [("yz", mk(&pz(1, 2))), ("xy", mk(&pz(0, 1)))] { let t = std::time::Instant::now(); let r = elem(&sl, &fc, &tb, x, 0, thr); print!(" | {n} {:.7} err {:.1e} {:.3}s", r.0[0], r.1, t.elapsed().as_secs_f64()); } println!(); } } }
