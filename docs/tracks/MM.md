# Track MM: the SU(2) lattice gap up to `β = 16/25`

Status: the seed and the uniform gap are proved for `0 ≤ β ≤ 16/25`, endpoint included, with no hypothesis
(Track BK: `11/20`). Axioms: only `propext`, `Classical.choice`, `Quot.sound`. [Lean]

**This is strong coupling at fixed lattice spacing. It is not the continuum and says nothing about `β → ∞`.**
No value of `m` is given.

Action `β Σ_p (1 - ½ Re tr U_p)`. Files in `YangMills/TrackMM/`, in import order:
`Poin, Step, CovR, Dens, Cmp, TabD, Tab, Cert, CertM, ChkR, Symm, LatM, TorusM, SeedM`.

## Feasibility: which certificate is cheapest

| Route | Verdict |
|---|---|
| (a) block influence, as in BK | BK's system diverges near 0.62 to 0.64 [read]. With the three changes below: about 0.68 [computed, floating point]. **Chosen.** |
| (b) certified defect at side 2 (threshold 0.0105) | needs `log Z` of a torus to about `10⁻⁴`; not feasible for the kernel (`BK.md`) [read] |
| (c) polymer expansion | thousands of new lines (`BK.md`) [read] |

No cheaper fourth kind of certificate was found. The cheap step was to lose less in (a). [guess]

## Proved [Lean]

| Theorem | Statement |
|---|---|
| `su2_uniform_gap_sixteen_twentyfifths` (SeedM) | for `0 ≤ β ≤ 16/25` there is one `m > 0` with `TransferGap β n m` for every slice side `n` |
| `seedUpTo_su2_sixteen_twentyfifths` (SeedM) | `SeedUpTo su2 (16/25)` |
| `plaq_compare` (TorusM) | plaquette means on the tori `2L` and `L` differ by at most `KK0 · (2001/2000)^{-(R-4)}` |
| `var_unif` (Poin) | a function on SU(2) with chordal Lipschitz constant `a` has Haar variance at most `5π²/96 · a² < 0.5141 a²` |
| `QQ_step`, `family` (CovR) | the recursion for covariances with the radius kept, and its bound by a supersolution |
| `dens`, `infl2` (Dens) | density of one D-link, and the influence between D-links |
| `cert` (Cert), `symb_all` (Symm), `vok` (LatM) | the finite check, the symmetry, the transfer to the lattice |

## Argument

The frame is BK's. A is gauge-fixed, B and C are integrated out, and the D-links are updated one at a time from
their marginal law. Influences are covariances of two bilinear forms and are bounded by a linear system on pairs
of links. Write `q = β/4`. The changes:

1. **Keep the radius.** Moving link `i` from the centre of the ball to S³ scales its couplings by `r`, with density
   `4r³`. BK then bounded `r` by 1. A walk that returns to `i` at once sees the factor `r` twice, and the mean of
   `r²` is 2/3. So bounds live on directed edges: `W(e) ≥ q Σ W(e') + (2/3) q T(i)`, the sum over the edges at the
   end of `e` other than the way back. Covariances: the same, with bounds `sa + r² sb` on each edge.
2. **The edge's own coupling drops out.** The couplings are multiples of isometries, so the form along an edge is
   constant against the coupling of that edge. This lowers the energy term `K` and the final loop sum.
3. **Variance.** BK bounded the variance of a D-link by 1. Under Haar it is at most `5π²/96` (Cauchy-Schwarz along
   great circles, averaged over 12 rotations). The log density of a D-link has slope at most `ℓ = 6β · t` along
   great circles, where `t` bounds the mean of the form across a plaquette. Pairing `U` with `-U` bounds the density
   by `exp(ℓπ/2)` times its mean. Here `ℓ ≤ 0.1276`, and the constant is at most 0.6431.

At `β = 16/25`, with weights `(2001/2000)^{-depth}`:

* adjacent links: mean at most 0.19322, covariance at most 1.13876; equal links: 1.73598;
* loop sum `Z ≤ 0.61033`;
* row sum `0.6431 · 6β² · Z · 2001/2000 < 0.97` (0.98 is used).

All `β ≤ 16/25` follow from this one point, because every bound is monotone in the coupling.

## The certificate

One table of 4979 links (walk distance at most 7 from the base link, plus a shell), each with a mean and a
covariance bound in units of `10⁻⁹`; beyond that one far value. The 32 base links (16 parities, 2 colours) are
equivalent under signed permutations of the axes, so one table serves all: `symb_all` checks the 1024 cases.

| | time | peak memory |
|---|---|---|
| `Cert.lean`, 63 theorems by `decide +kernel` | 13 s | 4.4 GB |
| `Symm.lean` | 19 s | 6.9 GB |
| largest other file | 23 s | 5.9 GB |

[computed] Loading the imports of `Symm.lean` alone takes 5.5 GB. BK's certificate took about 6 minutes and 11 GB [read].

`num/cert.py` writes `Tab.lean`, `Cert.lean` and the offsets in `TabD.lean`, and checks every row in integers.
`num/gen.py` is its floating-point solver; the solver is not trusted. `num/feas.py` and `num/trunc.py` are the
feasibility runs.

## How far this goes

* `β = 0.645` at the same radius has row sum 1.05, and 0.65 has 1.20: both fail. [computed, floating point] Larger
  radii were tried but gave no answer in two minutes.
* The covariance system diverges near 0.68 at any radius, and the row sum passes 1 before that. [computed]
* Not used: the ratio of partition functions in the ball step (perhaps +0.03), the sharp Poincaré constant
  (+0.01), longer memory of the walk. [guess] Together they would stay below about 0.7.
* The next threshold of interest, a box of side 8 with a certified defect, is not touched by this.

## Not done

No full build, no `scripts/check.sh`, no `scripts/audit`: single files were compiled with `lake env lean`. The files
are not yet imported by a root module.

## Credits

Tracks BK (frame, comparison proof, torus set-up, much of it reused line by line in `Cmp`, `TorusM`, `SeedM`),
SD, SC, CA, C, D, ME and BJ. The two-torus set-up goes back to `Dob.Slab` and `Dob.Seed` (vendor, MIT,
José Cláudio da Silva Junior).
