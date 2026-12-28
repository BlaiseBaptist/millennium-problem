# Track W: functional inequalities

Status: one criterion proved in Lean (seed from summed plaquette covariances). No new coupling
range. Paper analysis of (a)-(d) below; none reaches all `β`. Files:
`YangMills/TrackW/{Interp,Slab,Criterion}.lean`. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only. Each file checked with `scripts/lean-slot lake env lean -j2`.

## Proved

Layered measure on a finite lattice `X`, for a set `In` of plaquettes: coupling `b` on `In`,
coupling `s` on the rest. `ex In b s f` is its expectation, `lcov In b s f g` its covariance.

- `ex_diag` (Interp.lean:86): `ex In b b f = ∫ f d(ymMeasureG b)` for `b ≥ 0`.
- `hasDerivAt_ex` (Interp.lean:154): `d/ds ex In b s f = −Σ_{q ∉ In} lcov In b s f (plaq q)`.
- `abs_ex_sub_le` (Interp.lean:187): if `Σ_{q ∉ In} |lcov In b s f (plaq q)| ≤ ε` on `[0, b]` then
  `|ex In b b f − ex In b 0 f| ≤ ε b`.
- `haar_slab` (Slab.lean:34): Haar integrals of functions of the links of a time slab of radius `R`
  agree on `RTorus L S` and `RTorus (2L) S` through `slabMap`, if `2R < L`.
- `ex_slab` (Slab.lean:211), `ex_slab_plaq` (Slab.lean:219): with outer coupling `0` the slab
  expectation is the same in both tori.
- `plaq_compare_cov` (Criterion.lean:40):
  `|⟨plaq p₀⟩_{2L×S,b} − ⟨plaq (cov p₀)⟩_{L×S,b}| ≤ (ε₂ + ε₁) b`.
- `defect_le_of_slabCov` (Criterion.lean:108): `|defect G β L| ≤ 6 (2L)⁴ ε β²`.
- `seedAt_of_slabCov` (Criterion.lean:119), `su2AllCouplings_of_slabCov` (Criterion.lean:125).

All for every `G : UGroup d`.

## Assumes

`SlabCov G In p β ε` (Criterion.lean:32): for all `0 ≤ s ≤ b ≤ β`,
`Σ_{q ∉ In} |lcov In b s (plaq p) (plaq q)| ≤ ε`, with `In` the plaquettes inside the time slab of
radius `R` around `p` (`slabIn`, and its image `slabIn₁` in the `L` torus). `SlabCovAll` asks this
at every plaquette of the `2L × (2L)³` torus. The seed needs `ε ≤ 0.058 / (96 L⁴ β²)`.

Not proved for any `β > 0`. It is trivial only at `β = 0`.

Difference from Track I's `TimeMixing`: that one needs `|Cov(plaq, g)| ≤ ε ‖g‖₁` for arbitrary
non-local `g`, which a Poincaré inequality does not give. `SlabCov` only has covariances of two
single plaquettes at time distance `≥ R`, which is what a spectral gap plus locality gives. The
price: the measures are layered (outer coupling `s ≤ b`), not the Wilson measure itself.

## Attack on the criterion

- It does not confine U(1) (paper heuristic). In the Coulomb phase `Cov(plaq, plaq) ~ |x|⁻⁸`, so
  the sum over time distance `≥ R ~ L/2` is `~ L⁻⁴`, and `L⁴ ε` stays of order 1 at every scale.
  That matches the scale-invariant defect of the free photon.
- A gap for the Wilson measure alone is not enough: the hypothesis is uniform over the layered
  family. Bakry-Émery and Dobrushin give this (their conditions are monotone in each coupling). A
  non-perturbative gap would not obviously be.

## Paper analysis (not formalized; my own computations, unreviewed)

Normalization: ours is `β Σ (1 − ½ Re Tr U_p)`. Shen-Zhu-Zhu (arXiv:2204.12737) use
`N β' Re Tr`, metric `Tr(XX*)`, so `β' = β/4` for SU(2). Their SU(N) condition
`β' < 1/(16(d−1))` is `β < 1/12` in 4D: `Ric = 1`, `|Hess S| ≤ 12 β`, split as `3β` (same link)
plus `9β` (18 neighbouring links). So pointwise Bakry-Émery, if formalized, already gives
`β < 1/12`, above the Dobrushin `1/18`. It needs Riemannian geometry of `SU(2)^links`, which
Mathlib does not have; not attempted.

- (d) Two-scale, single-link blocks (Otto-Reznikoff): condition `ρ₁(β) > 9β`, `ρ₁` the worst
  log-Sobolev constant of one link given its staples (a von Mises-Fisher law on `S³`,
  concentration `≤ 6·β/2`). `ρ₁ ≥ 1 − 3β` recovers `1/12`. `ρ₁ ≤ 3/2` (Haar), so this block choice
  cannot pass `β = 1/6`. The reach is between `1/12` and `1/6`; the exact value needs the
  minimum over the concentration of the vMF constant, not computed. Larger blocks are worse: the
  inter-block coupling stays `~ 9β` while the block constant falls like `1/ℓ²` (gauge orbits and
  transverse modes). It works at all `β` in 2D (Piazza-Shen, arXiv:2610.35286, not read in full)
  because 2D is a product measure after gauge fixing. The same condition holds verbatim for U(1).
- (b) Quotient: the O'Neill term adds nonnegative curvature, but it vanishes on commuting
  directions, and the most negative directions of `Hess S` (top of the spectrum of `dᵀd` at a
  background with all plaquettes `−1`) are transverse, hence already horizontal. No gain in the
  threshold. For U(1) the quotient is flat.
- (c) Averaged curvature: `∫ (Ric + Hess S)(∇f, ∇f) + |Hess f|² ≥ λ ∫ |∇f|²` is equivalent to the
  gap `λ`, so it is a restatement. Any sufficient condition from it must control `f` concentrated
  where plaquettes are far from 1; doing that link by link is (d). Holley-Stroock perturbation
  costs `exp(osc)`, which grows with the volume.
- (a) Polchinski flow: there is no Gaussian reference on `SU(2)^links`. With the heat kernel on
  each link as the flow, the condition is a lower bound on the Hessian of the renormalized
  potential at every scale, with summable losses. That is control of the effective action from the
  lattice scale to the correlation length: the open step of SEED_CHALLENGE §7, not a shortcut. It
  is the only one of the four whose hypothesis U(1) does not also satisfy.

## Obstruction

At large `β` the measure sits near flat connections, where `Hess S ≈ β dᵀd` has transverse modes of
size `β/L²` and the group curvature `Ric = 1` is of relative order `1/β`. Every criterion above
that is checked pointwise or uniformly in boundary conditions sees a massless theory, exactly as
for U(1). The gap is `exp(−cβ)`, beyond every order in `1/β`. (b), (c), (d) therefore stop at
`β = O(1)`; (a) is equivalent in strength to the missing renormalization group control.

## Failed

- Proving `SlabCov` at small `β` from the vendored Dobrushin comparison: `compare_tv` compares two
  invariant measures, it does not bound covariances. Not done.
- No improvement of the proved range.

## Next lemma

Gap plus locality gives `SlabCov`: for a measure `∝ exp(−Σ_p b_p plaq_p)` with `0 ≤ b_p ≤ β` whose
Langevin generator has spectral gap `λ`, `|Cov(plaq p, plaq q)| ≤ C exp(−c(λ, β) dist(p, q))`.
With it, a uniform Poincaré inequality for the layered family gives the seed through
`seedAt_of_slabCov`.

## Credit

Slab comparison and the derivative of the seed: José Cláudio da Silva Junior's `Dob` modules
(vendored). Thresholds: Shen-Zhu-Zhu; Otto-Reznikoff; Bauerschmidt-Bodineau(-Dagallier).
