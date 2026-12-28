// Track IS. Where are the undecided points of step.rs, and how good is the step for K <= 0.4265?
// CRITERIA: for 2 <= L <= 32 and 48,64,128, K on the grid 0.00025: report the smallest K with D(K,2L)-D(K',L) > 1e-12,
// and the largest ratio D(K,2L)/D(K',L) over K <= 0.4265 where D(K,2L) >= 1e-11 (below that the absolute rounding error counts).
include!("lib.rs");
fn main() {
    let (mut kmin, mut r, mut at) = (9.0f64, 0.0f64, (0.0, 0)); let mut below = 0;
    for l in (2usize..=32).chain([48, 64, 128]) { for i in 1..=6000 { let k = i as f64 * 0.00025;
        let (a, b) = (d(k, 2 * l), d(mk(k), l)); if a - b > 1e-12 { if k < kmin { kmin = k; } if k <= 0.4265 { below += 1; } }
        if k <= 0.42651 && a >= 1e-11 && a / b > r { r = a / b; at = (k, l); } } }
    println!("L>=2: smallest K with excess > 1e-12: {:.5}; such points with K<=0.4265: {}; largest ratio for K<=0.4265: {:.6} at {:?}", kmin, below, r, at);
}
