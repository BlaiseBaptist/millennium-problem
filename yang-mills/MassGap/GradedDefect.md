# SO(3) without `CoreGrowth`

Labels: [Lean] = proved in Lean. [paper] = argued on paper. [guess] = expected.

The mass gap is not proved.

**Correction.** `RuleGradedCore` is false for every double cover (`AveragedSector.lean`, `not_ruleGradedCore`; `Averaged.md`, section 11). So
`SO3_massGapStrong_of_rule` is correct but vacuous, and `LabelledCore` is probably unsatisfiable too. `PairDecay`, the blocks and the labels stay valid.
SO(3) has no usable criterion at present.

## Verdict

It works. `CoreGrowth` drops out, and no clause on partition functions replaces it. [Lean]

`SO3_massGapStrong_of_rule` gives `YangMillsMassGapStrongFor SO3.group` from two inputs.

1. The published theorem, with its property `PowerInsertions`. It is a hypothesis here. In this project both are read off the
   compiled published proof (`translation/Translation/InsertionsWitness.lean`).
2. `RuleGradedCore`. This is **open**. It is the graded criterion for one density, with a roughness that is bounded on flat
   configurations.

The same holds for every group with a double cover by `SU(2)` (`massGapStrongFor_of_rule`). [Lean]

## What is proved instead of `LocalDecay`

The route gives `PairDecay`, not `LocalDecay`.

- `LocalDecay` says that the pair moment of a word tends to the square of its mean. With several magnetic fluxes this needs equal
  means for all of them.
- `PairDecay` says only that the pair moments at two distances come exponentially close.
- The strong goal speaks about one phase, and a phase has one vacuum. So `PairDecay` is enough. [Lean]
- `LocalDecay` for `SO(3)` is not proved by this route.

## Steps

| File | Result | Status |
| --- | --- | --- |
| `GradedDefectPhase` | `PairDecay` gives the strong goal | [Lean] |
| `GradedDefectBlock` | the transfer operator cut to slices in a set `A`, and its traces | [Lean] |
| `GradedDefectThermal` | if opposite slices are nearly independent inside a block, the block has one top state and a small rest | [Lean] |
| `GradedDefectMoment` | the full pair moments settle, block by block | [Lean] |
| `GradedDefectSlice`, `GradedDefectLabel` | two core configurations with a common slice have the same magnetic flux | [Lean] |
| `GradedDefectMix` | opposite slices are nearly independent inside each block that is not improbable | [Lean] |
| `GradedDefectLimit` | the limits: `LabelledCore` gives `PairDecay` | [Lean] |
| `GradedDefect` | `RuleGradedCore` gives `LabelledCore`; the theorems for double covers and `SO(3)` | [Lean] |
| `GradedDefectCover` | the strong goal for a general `FluxCover` from `LabelledCore` | [Lean], with labels assumed |

## The idea

- Give each slice a label, its magnetic flux. On the core the label does not change in time.
- A block is the set of configurations whose slices all have one label. There are at most 8 nonempty blocks for `SO(3)`.
- A block contains several flux sectors. They differ in the flux through the planes that contain the time axis.
- In each sector `joint_mixing` makes two opposite slices nearly independent. So a block is close to a mixture of products.
- Two sectors with one label contain smooth configurations that agree near time 0. So they give one slice nearly the same law.
- A mixture of products with equal first factors is a product. So the block has one light state.
- Blocks with small probability are not estimated. Their share of the moments tends to 0, by `PowerRare` and `PowerInsertions`.
- The rate is `boxRate R (healRate δ c₀) / 8`.

## Points that were not obvious

- A mixture of 64 products with no labels is not enough. Without a lower bound for the shares it gives no bound for the number of
  light states. The labels avoid this. [paper]
- The rule `lineRule` alone does not fix the label of a slice. A row of monopoles around the torus can be paired in two ways, and
  the two results differ by a string around the torus. [paper] The core excludes this, because the union of two sparse sets of bad
  cubes still has short parts. [Lean]
- The references of `RefereeGraded` agree only near the origin. Here they are moved by a quarter period in time. Then they agree on
  whole slices near time 0 if their magnetic flux is the same. [Lean]

## Checks

- Light states: at most one for each magnetic flux of a slice, so at most 8 for `SO(3)`. This is the number expected from physics.
  [paper]
- Independent rings relax in mean square, but their opposite slices are not close to independent in total variation. So they fail
  the graded criterion, and the theorem says nothing about them. [paper]
- `CoreRare` fails for an empty core (`not_coreRare_of_empty`), so an empty set of sectors gives no false result. [Lean]

## What is open

- `RuleGradedCore`, for every group. Nothing here makes it easier.
- For a general `FluxCover`: the labels and the moved references. The argument should be the same with coefficients in the kernel of
  the cover. [guess] `massGapStrongFor_of_labelled` shows where they enter. `GradedAll.lean` can use it to drop `CoreGrowth`, but then
  the labels become a hypothesis.

## Lines to add

`MassGap.lean`:

```
import MassGap.GradedDefect
import MassGap.GradedDefectCover
```

`Audit.lean`:

```
#print axioms YangMills.Defect.SO3_massGapStrong_of_rule
#print axioms YangMills.Defect.massGapStrongFor_of_rule
#print axioms YangMills.Defect.massGapStrongFor_of_labelled
#print axioms YangMills.Defect.pairDecay_of_labelled
```
