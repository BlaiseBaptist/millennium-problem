# Track SD: the SU(2) lattice gap up to `β = 9/20`

Status: the seed and the uniform gap are proved for `0 ≤ β ≤ 9/20`, endpoint included, with no
hypothesis (Track SC: `2/5`). `scripts/audit TrackSD`: 454 declarations, axioms only `propext`,
`Classical.choice`, `Quot.sound`.

**This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit
`β → ∞`**, and does not touch `Descent`, `TwistOnset` or `NeutralGap`. No value of `m` is given.

Action `β Σ_p (1 - ½ Re tr U_p)`, `β = 4/g²`. Files, in import order:
`YangMills/TrackSD/{Cov,Site,Gibbs,Dual,Tri,Odd,Gamma,BlockLip,Colours,Cond,Lat,Compare,Seed}.lean`.

## Proved

| Theorem | Statement |
|---|---|
| `seedUpTo_su2_nine_twentieths` (Seed:74) | `SeedUpTo su2 (9/20)`: for `0 ≤ β ≤ 9/20` some `L ≥ 256` has `D(β,L) ≤ 0.058` |
| `su2_uniform_gap_nine_twentieths` (Seed:91) | for `0 ≤ β ≤ 9/20` there is one `m > 0` with `TransferGap β n m` for every slice side `n` |
| `plaq_compare` (Compare:353) | plaquette means on the tori `2L` and `L` differ by at most `13440 · 1.0004^{-(R-3)}` if `R ≥ 3`, `2R+1 ≤ L` |
| `iter_total` (Compare:119) | alternating block steps: two measures invariant under them agree up to `80 Σ w δ` |
| `block_step` (Lat:392) | one block update of the gauge-fixed Wilson theory: interior weight contracts by `0.975` |
| `Tri.Ok.sum_infl` (BlockLip:430) | the bound `0.975` for one block, at every `β ≤ 9/20` |
| `Tri.Ok.gamma` (Gamma:167) | conditional mean of the coupling in one plaquette is constant up to `om = 0.02695` |
| `cov_lip` (Cov:354) | the covariance constant `1/4` on S³ for **every** field `a` (Track SC: `\|a\|² ≤ 9/2`) |
| `sm_lin` (Site:131) | the mean of `u` under `e^{⟨a,u⟩}` is `a/4` up to `\|a\|²/50`, for `\|a\| ≤ 2.7` |
| `abs_dev` (Gamma:110) | an `L`-Lipschitz function of one link has mean absolute deviation at most `L`, under any joint law |

## Assumes

Nothing beyond the statements.

## The variance constant

Track SC listed a variance constant for general Lipschitz functions as missing. It is not needed.
Every covariance that occurs is against a linear function, where `1/4` holds for all `a`: `Cov.lean`
builds an exact divergence-free field, with no polynomial certificate. `1/4` cannot be improved, since
`TrackCA.cov_sharp` attains it at `a = 0`. One place needs a function that is not linear, and there
the crude `abs_dev` is enough. No Poincaré or Bakry-Émery constant is proved or used.

## Argument

1. Four colours A, B, C, D, one of each per plaquette away from the seam. A is fixed to `1` by the
   gauge. Update all B- and C-links given D, then all B- and D-links given C, and so on.
2. Given D, each plaquette couples one B- and one C-link bilinearly. How much does the mean of a
   function of C move when one D-link moves? Change one plaquette `p` at a time, and condition on its
   C-link `o`.
   * Given `o`, only the field on the B-link of `p` changes. It reaches other C-links along paths of
     single-link influences `β/4`. With `κ = β²/16` the total is at most `30κ/(1 - 36κ)`.
   * The law of `o` changes by a density. Its leading part is constant because `|x_o| = 1`, so only
     an error `om` is left. `om` is small because the moving links have small means (`Odd.lean`,
     by the symmetry `x → -x`) and the staple sum has mean square near 5 rather than 25. The total is
     `6 om (1 + 30κ/(1 - 36κ))`.
3. At `β = 0.45` the two parts are `0.698` and `0.275`, sum `0.972`. With the slack for the weights
   the proved bound is `0.975`.
4. Weights `1.0004^{-depth}` turn the contraction into decay from the boundary of a box. The two tori
   give measures invariant under the same single-link kernels inside the box, so plaquette means agree
   up to that decay. From there the seed follows as in Track SC.

That two links share at most two neighbours is checked by `decide +kernel` on a finite model
(`two_CB`, `two_DB`, Colours:116). Other numbers are rational, by `norm_num` / `nlinarith`.

## Limit of the method

* The condition is `30κ/(1 - 36κ) + 6 om(β)(1 + 30κ/(1 - 36κ)) < 1`. With the present formula for `om`
  it fails just above `0.45` (numerically at about `0.453`). `sm_lin` also stops there, as `6β = 2.7`.
* With `om = 0` it would still stop at `κ = 1/66`, `β = 0.492`.

## Mechanisms weighed (paper estimates, not proved)

| Mechanism | Estimated reach |
|---|---|
| Track SC with typical staple sizes | about 0.43 with real constants, 0.45 ideal |
| block updates, each product counted once, no use of small means | 0.47 ideal, less with real constants |
| **block updates, conditioning on one link and using small means (done here)** | 0.45 proved, 0.492 ideal |

## What would push it further

* A smaller `om`: sharper means than `vb = 0.0465`, and second moments beyond the crude count. Gains at
  most up to `0.492`.
* Beyond that: cancellation between the paths counted in `30κ/(1 - 36κ)`, whose signs are
  ignored here, or larger blocks.

## Not done

* No explicit `L` or `m`. The rate `1.0004` makes the `L` from this proof very large.
* `β` between `0.45` and the limit above was not attempted.
* No claim of a preprint was used or confirmed. They claim `0.419` to `0.8123` (`CA.md`).

## Credit

Ideas only; every proof here is in the files above or in earlier tracks. Preprints are unrefereed.

* Rajabu, Zenodo 23691339 and 24436616: the chordal constant `1/4`, and integrating out links first.
* José Cláudio da Silva Junior, Zenodo 25303933: a four-colouring with a gauge-fixed colour. Also the
  vendored Dobrushin and seed code (MIT) that `Compare` and `Seed` follow.
* Tracks C, D, CA, SC and BJ of this project: gauge fixing, metric comparison, covariance bound,
  colours, two-torus set-up, `TransferGap`.
