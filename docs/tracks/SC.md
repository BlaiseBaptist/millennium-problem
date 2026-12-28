# Track SC: the SU(2) lattice gap up to `β = 2/5`

Status: the seed and the uniform gap are proved for `0 ≤ β ≤ 2/5`, endpoint included, with no
hypothesis (before: `β < 1/3`). `scripts/audit TrackSC`: 441 declarations, axioms only `propext`,
`Classical.choice`, `Quot.sound`.

**This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit
`β → ∞`**, and does not touch `Descent`, `TwistOnset` or `NeutralGap`. No value of `m` is given.

Action `β Σ_p (1 - ½ Re tr U_p)`, `β = 4/g²`. Files, in import order:
`YangMills/TrackSC/{Ball,Bessel,Pert,TwoStep,Colour,Stap,Block,Kernel,Invar,Obs,Compare,Seed}.lean`.

## Proved

| Theorem | Statement |
|---|---|
| `seedUpTo_su2_two_fifths` (Seed:72) | `SeedUpTo su2 (2/5)`: for `0 ≤ β ≤ 2/5` some `L ≥ 256` has `D(β,L) ≤ 0.058` |
| `su2_uniform_gap_two_fifths` (Seed:91) | for `0 ≤ β ≤ 2/5` there is one `m > 0` with `TransferGap β n m` for every slice side `n` |
| `plaq_compare_two_fifths` (Compare:95) | plaquette means on the tori `2L` and `L` differ by at most `288 s^{-(R-3)}` if `0.9983 s² < 1`, `2R+1 ≤ L` |
| `kerDataW`, `sum_coefB_le` (Invar:301, 332) | Dobrushin data after integrating out the B-links; row sum at most `0.9983` |
| `Good.mw_invariant` (Invar:260) | the reduced measure is invariant under the reduced kernels |
| `marg_invariant` (Block:82) | the same for any product space and any finite set of integrated coordinates |
| `mn_sens` (TwoStep:270) | mean of a Lipschitz `f` under `∏_p Z(r_p + βs)`, at most 6 factors, `\|r_p\| ≤ 2`: changes by at most `K₁K₂ β Σ_p \|δr_p\|`, `K₁ = 0.26295`, `K₂ = 0.26363` |
| `exists_unique_B` (Colour:67) | away from the seam each plaquette has exactly one B-link |
| `cov_lip` (Ball:581) | Track CA's covariance bound `1/4`, extended from `\|a\|² ≤ 4` to `\|a\|² ≤ 9/2` |

## Assumes

Nothing beyond the statements.

## Argument

1. Colour the links so that every plaquette has one link of each of four colours. Colour A is Track
   C's set of links, fixed to `1` by the gauge. Colour B is integrated out exactly: no two B-links
   share a plaquette.
2. A remaining link `s` then has weight `∏_{p∋s} Z(r_p + β s)`, with `Z(a) = ∫ e^{⟨a,u⟩} du` over S³ and
   `|r_p| ≤ 5β`. Write `Z(r_p + βs) = ∫ e^{⟨r_p,u⟩ + β⟨s,u⟩} du`. A change of `r_p` tilts the law of `u`
   linearly, and `u` tilts the law of `s` linearly. Each step costs `1/4` ideally, so the influence is
   `β/16` per unit change of `r_p`. The other five factors are log-linear up to a relative error of
   `1/30` (`log_g_bounds`, Bessel:223), which turns `1/4` into `K₁` and `K₂`.
3. Count for each of the 6 plaquettes `p` of `s`: the other moving link in `p` changes `r_p` by at most
   `5β`. The B-link of `p` lies in 5 other plaquettes with 2 moving links each, and each of these
   changes `r_p` by at most `β`. The total is `6(5 + 10) = 90`.
4. Condition `90 K₁K₂ β² < 1`. At `β = 2/5` the left side is at most `0.9983` (`numerics`, TwoStep:307).
5. The plaquette `p₀` is averaged over its own B-link, so the observable does not see B-links either.
   The rest is the comparison argument of Tracks C, D and CA with influence of range 2.

All numbers are rational and checked by `norm_num` / `nlinarith`.

## Limit of the method

With both constants at their ideal value `1/4` the condition is `β < 4/√90 = 0.4216`. So sharper
error terms gain at most 5 percent. The loss is in step 3: `5β` assumes that five independent-looking
staples all align.

## Mechanisms weighed (paper estimates, not proved)

| Mechanism | Estimated reach |
|---|---|
| single-link chordal Dobrushin (Track CA) | `1/3`, sharp |
| averaging a second family before each update, without integrating out B | 0.35 to 0.37 |
| **integrate out B, then metric Dobrushin (done here)** | 0.4216 |
| the same, using the typical size of the staple sum (about `√5 β`, not `5β`) | about 0.43 with real constants, 0.45 ideal |
| alternate block updates of colours C and D, see below | 0.47 to 0.58 ideal |
| polymer expansion of `D` with sup norms | 0.07 to 0.2 |

**Next step.** Update all C-links given the D-links, then the reverse. Changing one D-link changes the
mean of `F(C)` by a covariance with `Σ_p ⟨∇log Z, c_p δ⟩`. Resampling `c_p` first counts each product
once, where the present argument counts it once per factor. With `κ = β²/16` a sketch gives the row
sum `6κ(5 + 300κ/(1 - 30κ))`, below 1 up to about 0.47. With typical staple sizes it reaches about
0.58. Missing: a sharp variance constant for general Lipschitz functions on S³ (the sketch uses `1/4`,
which is proved only against linear functions), and covariance decay for the C-links given D. Both are open here.

## Not done

* No explicit `L` or `m`. The rate is `0.9983`, so the `L` from this proof is very large.
* `TrackME/SmallBox.lean` was not used. A certified defect at side 4 or 8 would be a separate route.
* No claim of a preprint was used or confirmed. `0.4` is below what they claim (0.419 to 0.8123).

## Credit

Ideas only; every proof here is in the files above. Preprints were read in part and are unrefereed.

* Rajabu, Zenodo 23691339 and 24436616: the chordal constant `1/4`, and integrating out a quarter of
  the links before a Wasserstein-Dobrushin argument (claimed there to 0.419).
* José Cláudio da Silva Junior, Zenodo 25303933: a four-colouring with a gauge-fixed colour. Also the
  vendored Dobrushin and seed code (MIT) that `Compare` and `Seed` follow.
* Tracks C, D, CA and BJ of this project: gauge fixing, metric comparison, covariance bound, `TransferGap`.

New here, as far as I know: the two-step mixture bound with its explicit constants, the range
`|a|² ≤ 9/2`, and the Lean proofs.
