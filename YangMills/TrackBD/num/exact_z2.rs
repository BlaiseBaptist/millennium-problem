// Track BD validation: exact Z2 gauge theory on the 2^4 torus, weight exp(-beta sum_p (1 - U_p)).
// Z = Tr T^2 on the slice 2^3 (24 links) = sum_{V,V'} w(V) k(VV')^2 w(V') / 4^24, w = exp(-beta S_s),
// k(X) = 2^-8 sum_W exp(-beta S_t(X, W)): a convolution on (Z2)^24, done by Walsh-Hadamard transform.
// Prints log Z and the mean of 1 - U_p (central difference).
// Build: rustc -O exact_z2.rs -o /tmp/ym_trackbd/exact_z2 ; run: exact_z2 0.2 0.42 ...
const N: usize = 1 << 24;
fn lk(s: usize, k: usize) -> usize {
    3 * s + k
}
fn wht(a: &mut [f64]) {
    let mut h = 1;
    while h < N {
        for c in a.chunks_mut(2 * h) {
            let (x, y) = c.split_at_mut(h);
            for i in 0..h {
                let (p, q) = (x[i] + y[i], x[i] - y[i]);
                x[i] = p;
                y[i] = q;
            }
        }
        h *= 2;
    }
}
fn main() {
    let mut sp = vec![];
    for s in 0..8usize {
        for a in 0..3 {
            for b in a + 1..3 {
                sp.push((1u32 << lk(s, a)) ^ (1 << lk(s ^ (1 << a), b)) ^ (1 << lk(s ^ (1 << b), a)) ^ (1 << lk(s, b)));
            }
        }
    }
    let act: Vec<u8> = (0..N as u32).map(|v| sp.iter().map(|m| ((v & m).count_ones() & 1) as u8).sum()).collect();
    let gauge: Vec<u32> = (0..256usize)
        .map(|w| {
            let mut m = 0;
            for s in 0..8 {
                for k in 0..3 {
                    if ((w >> s) ^ (w >> (s ^ (1 << k)))) & 1 == 1 {
                        m |= 1 << lk(s, k);
                    }
                }
            }
            m
        })
        .collect();
    let logz = |beta: f64| {
        let mut f: Vec<f64> = act.iter().map(|&s| (-2.0 * beta * s as f64).exp()).collect();
        let e: Vec<f64> = (0..25).map(|c| (-2.0 * beta * c as f64).exp()).collect();
        let mut k: Vec<f64> = (0..N as u32)
            .map(|x| {
                let t = gauge.iter().map(|g| e[(x ^ g).count_ones() as usize]).sum::<f64>() / 256.0;
                t * t
            })
            .collect();
        wht(&mut f);
        wht(&mut k);
        let s: f64 = f.iter().zip(&k).map(|(a, b)| a * a * b).sum();
        (s / N as f64).ln() - 48.0 * 2f64.ln()
    };
    for a in std::env::args().skip(1) {
        let b: f64 = a.parse().unwrap();
        let h = 1e-4;
        println!("beta {} logZ {:.8} P {:.7}", b, logz(b), -(logz(b + h) - logz(b - h)) / (2.0 * h) / 96.0);
    }
}
