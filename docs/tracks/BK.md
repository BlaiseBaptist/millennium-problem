# Track BK: the SU(2) lattice gap up to `β = 11/20`

Status: the seed and the uniform gap are proved for `0 ≤ β ≤ 11/20`, endpoint included, with no
hypothesis (Track SD: `9/20`, with method limit 0.492). `scripts/audit TrackBK`: 594 declarations, axioms only `propext`,
`Classical.choice`, `Quot.sound`.

**This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit
`β → ∞`.** No value of `m` is given.

Action `β Σ_p (1 - ½ Re tr U_p)`. Files, in import order:
`YangMills/TrackBK/{Flow,Model,Sup,Marg,Err,Blk,Grid,CertR,Cert,GridL,Torus,Seed}.lean`.

## Proved

| Theorem | Statement |
|---|---|
| `seedUpTo_su2_eleven_twentieths` (Seed:73) | `SeedUpTo su2 (11/20)` |
| `su2_uniform_gap_eleven_twentieths` (Seed:90) | for `0 ≤ β ≤ 11/20` there is one `m > 0` with `TransferGap β n m` for every slice side `n` |
| `plaq_compare` (Torus:438) | plaquette means on the tori `2L` and `L` differ by at most `KK0 · 1.01^{-(R-4)}` if `R ≥ 4`, `2R+1 ≤ L` |
| `compare` (Blk:228) | the same for an abstract block, given a supersolution |
| `infl` (Marg:393) | influence of one D-link on another with the B- and C-links integrated out |
| `CC_step`, `CC_edge` (Sup:257, 326) | exact one-step recursion for covariances, with no expansion and no remainder |
| `cert` (Cert:54), `clsOK` (GridL:182) | the finite certificate, and its transfer to the lattice |

## The three routes

| Route | Reach in principle | Size | What the kernel would check |
|---|---|---|---|
| (a) block influence | SD's step ends at 0.492. The version here: at most 2/3, in practice 0.57 to 0.58 | 32 base links, 8 classes of pairs | integer inequalities, about 6 minutes |
| (b) certified defect at side 2 or 4 | side 2 to about 0.8 or 0.9, side 4 perhaps 1.5 | `log Z` of a torus with 1536 plaquettes (4⁴) to about `2·10⁻⁴` relative | a series of order in the thousands: not feasible |
| (c) polymer or loop expansion | 0.81 and 0.62 are claimed in unrefereed preprints | cluster bounds, walk counts to length 60 | an estimated 4000 or more lines of new Lean |

The reach in (b) is an **estimate, not a measurement**. No Monte Carlo was run in this track. It takes
the leading character term (`∝ β^8` at side 2) and the values in `BD.md` at `β = 1.2` (leading 0.12,
measured `0.22 ± 0.09`) and extrapolates down to the threshold 0.0105. At side 4 the errors in `BD.md`
(about 0.15 and more) exceed the threshold 0.025, so that crossing is not located by data.

Route (a) was chosen: the only one whose certificate is small.

## Argument

1. Colours A, B, C, D as in Track SD. A is gauge-fixed. Integrate out all B- and C-links, and update the
   D-links one at a time from their **marginal** law.
2. Given D, the energy is bilinear in B and C. The influence of one D-link on another is a covariance
   of two bilinear forms. On a tree it vanishes, so only closed loops count. SD's bound did not use this.
3. Moving a link from the centre of the ball to S³ (divergence theorem, idea from Track CA) bounds a
   mean or covariance at a link by those at its neighbours: `mean_step`, `cov_step`, `cov_diag_step`.
4. So any supersolution of a linear system on pairs of links gives bounds for all couplings
   (`mean_bound`, `CC_family`). The one used takes 8 values, by the number of walks of length 1, 2, 3
   between the two links.
5. At `β = 11/20` with weights `1.01^{-depth}` the row sum of the influences is at most 0.94.
6. The marginal update is not a one-link kernel of the torus measure. `Kd_err` handles this: a block
   step followed by one-link resampling contracts to it, and each block step costs a boundary error only.

`Cert.lean` has 32 theorems by `decide +kernel`. It builds in about 6 minutes and needs about 11 GB.
As one theorem it passed 17 GB and was stopped. Checking each link once instead of once per neighbour
would reduce both.

## How far this goes

Largest row sum on a torus of side 10, floating point, weights 1.01 (`num/classes.py`):

| Classes | 0.55 | 0.56 | 0.57 |
|---|---|---|---|
| 8 (used here) | 0.924 | 1.147 | |
| 14 | 0.771 | 0.924 | above 1 |

* 14 classes should give 0.56 with the same proof. This was not done.
* The recursion needs `6β/4 < 1`, so `β < 2/3`; the full system already diverges near 0.62 to 0.64.
* The variance of a D-link is bounded by 1, the value for the uniform law. A better constant might give
  about 0.6 (a guess).
* Beyond that a different method is needed, such as (c).

## Credits

Proof written here; the following gave ideas or are used. Tracks SD, SC, CA, C, D (colouring, gauge fixing,
ball flow, seed), ME and BD (thresholds and data), BJ (transfer gap). The set-up of the two tori follows
`Dob.Slab` and `Dob.Seed` (vendor, MIT, José Cláudio da Silva Junior). Route (c) was read from
two unrefereed preprints: Rajabu (Zenodo 25503120) and da Silva Junior (Zenodo 25303933). Nothing from them is
used or checked.

`num/cert.py` recomputes the certificate with exact fractions; `num/system.py` and `num/classes.py` are the
floating-point searches (numpy).
