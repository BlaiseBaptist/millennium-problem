# Track UC: the UV bound along the couplings of the published construction

The mass gap is not proved, and neither is the UV bound.

**Verdict: (b).** The UV bound does not follow from the internal theorems of the published
construction as they stand. It follows if they are extended by a comparison of two hypercubic tori at
the same bare coupling. The extension is specific, and expected to be true, but it is real work.

I read the source and built nothing. Paths are in `lean/` of the published repository at `c1bb5a55`
(Apache-2.0); no code was copied.

## What is proved here

`UVAlong.lean`, for every gauge group:
- `defectAt_le_cube`: for `β ≥ 0`, `n ≥ 2`, `m ≥ 2n`,
  `D(n) ≤ (2n)⁴ (log Z(n⁴)/n⁴ - log Z(m⁴)/m⁴)`. The box `n × (2n)³` disappears, so the fact that the
  source has only hypercubic tori is not an obstacle.
- `seedAlongCouplings_of_uv_descent`: `UVAlong` and `DescentAlong U K` for all `U`, `K` give
  `SeedAlongCouplings`.
- `seedAlongCouplings_iff_descentAt`: given UV at side `R · denominator N` (`UVAt R U`), the seed is
  *equivalent* to `DescentAt R U`. No weaker descent can work.
- `descentAt_of_doublings`: Track BH's `Descent` gives `DescentAt`.
- `uvAlong_of_seedAlongCouplings`: UV is necessary for the seed.

`UVAlongSource.lean`:
- `uvAt_of_cellMatch`: if `log Z` per unit cell agrees up to `B` on the tori of periods `q` (fixed) and
  `p` (large), at the coupling `beta N p`, then `UVAt` holds with `R = period q`,
  `U = (2 · period q)⁴ B`.
- `uvAlong_of_flow`: UV from the source facts (`TerminalFlow`), `CouplingWindow` and `VacuumMatch`.
- `seedAlongCouplings_of_flow`: the same with `DescentAt`, giving the seed.
- `TerminalFlow.trivial`: the source facts alone hold for every family with unit spacing at level 0.
  They have no content without the two extensions.

## What the source says about partition functions

| Statement | Where | Content |
| --- | --- | --- |
| `Site n = Four (Per n)`, `side` | `YM/Lattice/Site.lean:19`, `YM/Lattice/Scale.lean:60` | hypercubic tori only, side `period p · denominator m` |
| `partition_eq` | `YM/RG/History.lean:233` | `∫ (rep N p m).eval = partition G (side N p) (β N p N)`, exact at every level `m ≤ N` |
| `offset_tests` | `YM/UVExtension/Reports/Ultraviolet.lean:79` | the same with unit-scale coupling `bar + b`, `b` small |
| `Rep.denominator` | `YM/Vac/Shelter.lean:114` | `exp (scalar - sites·(cost) - edges·dim·log (16/s)) ≤ ∫ eval`, `scalar = v · sites` |
| `Rep.exponent_hi`, `gas_le_one` | `Shelter.lean:108`, `YM/SectorNext/VACUUM_NORMALIZATION/Covered.lean:251` | `exponent ≤ scalar + sites·cost`, and the other factor is at most 1 |
| `treasury` | `YM/Vac/Treasury.lean:29` | the cost per site depends on the level only |
| `saved`, `field_independent` | `YM/FullVolume/Scalar.lean:97`, `:130` | after removing `v`, `Z` is bounded below in `N`; `v → -∞` |
| `office` | `YM/SectorNext/VACUUM_NORMALIZATION/Ledger.lean:95` | exact one-step formula for `v` |

Together, at level 0: `log Z = v · period⁴ + O(period⁴)`, with constants independent of `N` and `p`.

**Box sizes.** The family's own torus has the full period `p`, which grows, so it is not a box with
`L ≤ K · denominator N`. A fixed period `q` does have that size, but its bare coupling is `beta N q`, not
`beta N p`. This is the gap.

**Is `v` compared between tori?** I found no such statement. The source says it leaves this out:
- `YM/UVExtension/Upland/Plinth.lean:28`: "Excluded data: v, the field-INdependent unit in Rep.eval,
  whose exact partition at finite cutoff is logically separate from these UV claims."
- `YM/UVExtension/Oasis/Fruition.lean:14`: "Excludes the field INdependent vacuum scalar in Rep.eval; do
  not include raw partition in UV claims."
- `path_shared` (`YM/RG/History.lean:226`) says that the path data is the same for all periods. It says
  nothing about `v`, the couplings or the activities.

## The missing part

1. `CouplingWindow q`: on the torus of period `q`, the bare coupling `beta N p` leads to a unit-scale
   coupling within the allowed window (at most `bar/16`) of `bar`, for all large `p` and `N`.
   - In the source: each step follows a period-independent shift up to `hatBeta^(-0.08)`
     (`modeFee`, `YM/MatchingLedger/Compass/Sail.lean:31`). These errors have no bounded sum.
   - Sharper, with summable errors: `scene_reset_uniform`
     (`YM/Integration/FVA1Physical/Wilson/SceneResetRate.lean:39`) and `sumsReset`
     (`YM/LocalTaylorR2/Strange/Attain.lean`). They compare with a prediction on the same torus, and only
     from some level on.
2. `VacuumMatch q E`: at equal bare coupling, each step adds the same constant per site on both tori, up
   to `E / (denominator m)⁶`. Any decay faster than `(denominator m)⁻⁴` with a bounded sum would do; the
   sixth power is a convenient choice.
   - In the source: one-step values of `v` up to a power of `hatBeta`
     (`YM/LocalTaylorR2/Strange/Lore.lean:74`). There are `(denominator m)⁴` sites per unit cell, so this
     is far too weak. The error must come from winding around the torus only.
   - Encouraging: winding bounds `exp (-side / (4 zz))`, `zz = 1 + log log hatBeta`, are proved for
     coefficients of the perturbative action (`enrolled`, `original`,
     `YM/Integration/WilsonFiledPeriodSeam.lean:24`, `:97`). They compare with the infinite lattice, for
     differences of two fields, so the constant drops out, and not for the non-perturbative remainder.
   - Exact agreement of local terms on two tori, one step, same coupling and path: `relate`
     (`YM/RGComparison01/Library.lean:70`).

How to extend: run both tori from the same bare coupling with the same paths; show that terms whose
support does not wind agree exactly (iterate `relate`); bound the winding terms by the exponential decay
in `Rep.Lawful`; read off `v` from `office` or from the density at the flat field. The point to check is
that the coupling reset, which is computed on the torus, also differs by winding terms only.

`CellMatch` is what the two give together. It is stronger than UV at one box: it compares period `q` with
every large `p`. It is not the bound under a new name, since it is about hypercubic tori of the
construction only, but it is close. The content is in items 1 and 2.

## Sanity check: other gauge groups

The Lean results hold for every `GaugeGroup`, so also for U(1) and finite groups where they are allowed.
On paper the UV argument does not see confinement:
- U(1): the coupling does not run. At fixed large `β` the theory is nearly Gaussian and `D` is bounded in
  `L`, so UV should hold. The descent should fail (Coulomb phase).
- ℤ₂: at large `β`, `D` should stay bounded in `L`, near `3 log 2` (Tracks E and BF of the main project
  prove that there is no seed for `β ≥ 1`). UV should hold and the descent fails.

This is acceptable for UV, and it shows that UV carries none of the difficulty of the mass gap. The
published construction itself covers only simple groups.

## Limits

- `U` would be huge: `(2 · period q)⁴` times the cost per cell, at a unit-scale coupling `bar` of order
  `10⁶` (Track V). The descent then has to start from there.
- `TerminalFlow` is my reading of the source. The public theorem does not export it, so it is a
  hypothesis on the constructed family, not on every family with `Realizes`.
- I did not check that the published run is the one behind `offset_tests` (it is built from the same
  records), nor the constants with an offset beyond reading `First.lean` and `Racks.lean`.
- About 37,000 files with undescriptive names, searched by pattern: partition functions, `v`, `scalar`,
  two periods, winding. A comparison of `v` between tori under another name could have been missed.
- The modules are not imported in `MassGap.lean` or `Audit.lean`.
