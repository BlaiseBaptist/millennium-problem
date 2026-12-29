# Locality of one step: the vacuum constant

Question: can `cost_local` of `Winding.lean` be taken from the published construction (commit `c1bb5a55`, Apache-2.0)?
Paths below are in its `lean/YM/`. E6 = `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6`, NEXT =
`PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP`.

**Answer: the estimate is there; one identity is missing.** Cutting the polymer sum by support size works, large fields included,
with constants that know neither the period nor the step. What is missing is exact equality of the polymer activities on two tori,
for polymers below the period that contain large-field stores, warnings or the input `K`.
The mass gap is not proved, and neither is `cost_local`.

**Update:** the identity `copy` is now proved for a torus and its covers, given matching incoming activities. See
[LocalityCopy.md](LocalityCopy.md), which also corrects the plan: the comparison would hold only from a non-explicit spacing on.
`step_local` must be restated and needs four lemmas more than the eight below: [LocalityStep.md](LocalityStep.md).

## Proved

| Statement | Where | Checked |
| --- | --- | --- |
| `perSite_local`: sums over rooted supports, equal when small, decaying in size | `MassGap/Locality.lean:168` | locally |
| `logDet_local`: `log det` per site is local if traces of powers agree up to order `N` | `MassGap/LocalityDet.lean:118` | locally |
| `winding_form`: the error below has the form `Winding.of_exp` accepts | `MassGap/LocalityWinding.lean:38` | locally |
| `gas_local`: logarithm of the source's gas, given `Copy` | `translation/locality/GasLocality.lean:179` | against the source |
| `det_local`: the source's fluctuation determinant, no extra hypothesis on activities | `translation/locality/DetLocality.lean:128` | against the source |
| `cost_flat`: exact formula for the new vacuum constant | `translation/locality/FlatLocality.lean:77` | against the source |
| `flat_cost_local`, `flat_vacuum_local`: the two tori, given `copy` | `translation/locality/FlatLocality.lean:147`, `:185` | against the source |
| `bag_lift`: the vertex of a `K` polymer is the same on a cover | `translation/locality/ForcedLocality.lean:28` | against the source |

Axioms: propext, Classical.choice, Quot.sound. The files in `translation/locality/` need the published modules and are outside
the normal build.

The vacuum constant is always read at `V = 1` (`flat_density`, `SectorNext/VACUUM_NORMALIZATION/Stripped.lean`), for any input.
So the flat case is all of `cost_local`, not a special case, on a torus and a cover of it. For periods that do not divide each other,
compare both with the product torus, as `relate` does.

## The formula

At `V = 1`, per coarse site: `L⁴ v - 4 log penaltyZ + (3L⁴ + 1) log measure_g - ½ log det plate + log(gas)`.
The first three terms depend only on the coupling, `v` and the patch. The other two are the content.

## Evidence in the source

- **Polymers.** `threshold_logPool` (NEXT`/Cadre/Toll.lean:67`): `log homesteadPool = logSum seam entriesPool`. The polymers
  (`ThinP`, E6`/Colony.lean:26`) have no flags, but may contain stores, `K`, logarithmic letters and warnings (`vertex`, E6`/Batch.lean:41`).
- **Decay.** `first_logsPool` (same file) is `Ready` (`Push/ABSOLUTE_SUMS/Forest.lean:31`), with weight `exp((a+e) · coverNumber)`.
- **Uniformity.** `anew` (E6`/Fire.lean:35`): for all large couplings, for *every* pair of tori, tube and input. Constants depend on `Q`,
  `L`, `μ` and the coupling only.
- **Geometry.** `Corona.extent`: leaving a ball of radius `r` costs `coverNumber ≥ (r - 2B)/(4B + 2)`, `B = radiusB ~ log²`.
- **Determinant.** `plank` (NEXT`/Deck/Rove.lean:50`): equal entries below the period. `localP`: spectrum in `[gap, ample]`.
  `unafraid` (E6`/Silhouette.lean:96`): no dependence on field, tag or forest.

## What is missing: `copy`

A bijection of the polymers in a ball on the two tori with equal supports and equal `entriesPool`. By type of polymer:

| Part | Status |
| --- | --- |
| Logarithmic letters (path charge up to `radiusB`) | in the source: `illuminates`, `RGComparison01/Whistle.lean:95` |
| One regular input per site | in the source: `meetupsT`, `AllOrder/Burn/Wrap.lean:111` |
| Input `K`, single vertex | `bag_lift`, here |
| Regular inputs in general, longer letters | missing, same method |
| Warnings (`detect`, E6`/Alert.lean:78`) | missing; explicit local functions |
| Stores without flags (`Pack`, E6`/Revenue.lean:23`) | missing, the largest part: the comparison `Stellar` (`Deck/Festal.lean:24`) assumes there are none |
| Averages over tags, forests and Gaussian field for mixed polymers | missing; copy of `blankets` and `trimmedT` |
| The transplanted input itself (`lift`) | not defined in the source |

No estimate enters, so I see no obstruction in principle. I have not proved these cases.

## Size of the rest (guesses, in lines)

- **`cost_local`:** transplant 600 to 1,200; warnings 200 to 500; general inputs and longer letters 300 to 600; stores 2,000 to 4,000;
  mixed averages 500 to 1,000. Together about 3,500 to 7,500.
- **`step_local`:** 5,000 to 10,000 more. Lemmas:
  1. `copy` at every coarse field, with flags transported; `pool_local` already allows any field.
  2. The same for flagged polymers (`depositsPool`) and the sums built on them (`smilesPool`, `canopyPool`, NEXT`/Cadre/Aurora.lean`).
  3. The cut by size for flagged polymers, in the weighted norm of `K`.
  4. The cut for field derivatives, in the norm of the regular part (`supBounds`).
  5. The path letters created by the step, and their re-indexing (`posting`, `plusone`, NEXT`/Song/Embassy.lean`).
  6. The coupling correction `delta`; for the determinant part see `sight` (`Further/PHYSICAL_PERIOD_LIMIT_F933/Fresco.lean`).
  7. The projection after the step commutes with the transplant.
  8. `lift_live`, `lift_start`, `lift_dist` in the weighted norm.

Next: stores. Restate `Stellar` with matching stores in place of `bleached`, and see which of the `Deck` lemmas (1,412 lines) survive.
