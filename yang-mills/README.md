# Yang–Mills existence and mass gap, in Lean 4

**Goal:** a Lean file that compiles and proves
[`YangMills.existenceAndMassGap`](MassGap/Main.lean), with no `sorry` and no added axioms.

**Work stopped on 28 December 2026.** The latest main theorem is `yangMillsMassGapStrong_split`
([LocalClauseReferee.lean](MassGap/LocalClauseReferee.lean)); it is newer than the one described under "What is left" below.
The state of the whole project is in [docs/STATUS.md](../docs/STATUS.md).

**Status: not proved.** `Main.lean` still contains a `sorry`. Compiling is not enough:
Lean accepts a `sorry` with only a warning. The goal is met when this passes:

```sh
./check.sh --final
```

`./check.sh` alone checks work in progress: everything builds, and only the final
theorem depends on `sorry`.

## The theorem

For every connected compact matrix group with simple nonabelian Lie algebra, there is a
scaling limit of 4D Wilson lattice gauge theory that satisfies the Wightman axioms in every
phase, and whose selected phase has a mass gap: no energy spectrum in `(0, Δ)` for some
`Δ > 0`, with a finite supremum of such `Δ`. The limit must also have every other property of the
published existence theorem: a stress tensor with its Ward identities, the one-loop running of the
coupling, and short-distance agreement with free Maxwell fields, which fixes the number of fields in each dimension. See
[GoalStrong.lean](MassGap/GoalStrong.lean) and [Gap.lean](MassGap/Gap.lean).

This goal, `YangMillsMassGapStrong`, was approved by Blaise on 2026-12-28. It implies the second of the
two earlier versions below. [GoalStrong.md](MassGap/GoalStrong.md) compares it with the Jaffe–Witten problem text and lists
what still differs.

The first version of the goal, `ExistenceAndMassGap`, was the published existence statement
plus the gap clause. [Sanity.lean](MassGap/Sanity.lean) shows that a theory unrelated to the
lattice could satisfy it, and that it included groups such as `SU(2) × {1, -1}`. The second,
`YangMillsMassGap` ([Goal.lean](MassGap/Goal.lean)), repaired that. [GoalSanity.lean](MassGap/GoalSanity.lean) checks
that this counterexample is blocked; it does not prove that no other defect remains.

## What is left

`yangMillsMassGapStrong_of_seed_or_localDecay` ([StrongAssembly.lean](MassGap/StrongAssembly.lean))
proves the goal from three hypotheses. The first is a published theorem; the other two are open. [StrongAssembly.md](MassGap/StrongAssembly.md)
writes the theorem out in plain words.

| Hypothesis | What it says | State |
|---|---|---|
| `published` (`UpstreamFullExistence`) | The published existence theorem, restated in our definitions ([GoalStrong.lean](MassGap/GoalStrong.lean)). [translation/](translation/README.md) proves that the published statement implies it | Published by others. **We rebuilt its proof; Lean's kernel and an independent checker accept it**; see [what was checked](translation/README.md#checking-the-published-proof) |
| `openSeed` (`SeedAlongCouplings`) | For simply connected groups, boxes of bounded physical size pass the box test at the construction's own couplings | **Open problem, no known method** |
| `openDecay` (`LocalDecay`) | For the other connected groups, such as `SO(3)`, correlations of the lattice fields decay exponentially at a positive physical rate, up to an error that vanishes as the period grows | **Open**. It follows from `BoxCriterion` ([LocalBox.md](MassGap/LocalBox.md)), which is probably false for `SU(2)` ([RefereeBox.md](MassGap/RefereeBox.md)), and from the weaker `GradedCondition` with `SmoothInBoxes` ([Graded.md](MassGap/Graded.md)), which are open; for one sector, as for `SU(2)`, `GradedCondition` alone suffices and no short-distance clause is needed ([Ultra.md](MassGap/Ultra.md)); for `SO(3)` it follows from the graded criterion in the 64 flux sectors and a short-distance clause, both open ([GradedFlux.md](MassGap/GradedFlux.md)); one criterion without sectors suffices for the first ([RefereeGraded.md](MassGap/RefereeGraded.md)); that these sectors cover the relevant configurations is proved ([FluxReach.md](MassGap/FluxReach.md)), and also for every group with a suitable cover ([FluxCover.md](MassGap/FluxCover.md)) |

An earlier version, `yangMillsMassGap_of_seed`, asks for a gap of the whole transfer operator for
groups such as `SO(3)`. That is expected to be **false** because of magnetic flux sectors
([OtherGroups.md](MassGap/OtherGroups.md)), so that version should not be used for them.

For SU(2) alone, `su2_massGapStrong` in the same file needs only the first two.
`su2_massGapStrong_of_tunedStepAlong` ([TunedAlong.lean](MassGap/TunedAlong.lean)) replaces the second by one
inequality for a single decimation step, `TunedStepAlong`. It is **open** and carries the whole difficulty;
[TunedAlong.md](MassGap/TunedAlong.md) says when it is believable. Weaker forms, which allow a bounded total
loss, are in [StepLoss.lean](MassGap/StepLoss.lean) and [StepLossTuned.lean](MassGap/StepLossTuned.lean); they are open too.

The step from the lattice to the continuum, `BoxTransferWithLaws`, is proved
(`boxTransferWithLaws` in [AssemblyAll.lean](MassGap/AssemblyAll.lean)): its lattice half
is in the `Transfer*` files, and its field-theory half in the `Spectrum*` files.

[Review.md](MassGap/Review.md) lists the ways in which the second goal was weaker than the
Jaffe–Witten problem text; the present goal fixes most of them.

This route is one option. Any proof of the goal counts.

## Files

- `PublicTheory.lean`, `PublicWilson.lean`, `ChallengeSpec.lean`: the published
  specification, copied unchanged from
  [OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028) at
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, Apache-2.0
  ([license and notice](third_party/openai-ym)). Do not edit.
- `MassGap/Gap.lean`: definition of the gap and proved lemmas.
- `MassGap/Goal.lean`: the statement to prove, and the reduction to three inputs.
- `MassGap/Target.lean`: the first version of the goal, kept for `Sanity.lean`.
- `MassGap/BoxTest.lean`: partition functions and the box test.
- `MassGap/Reduction.lean`: the first version of the reduction.
- `MassGap/Transfer*.lean`, `MassGap/Spectrum*.lean`: the box test gives a continuum gap.
- `MassGap/Existence.lean`: the published theorem as a hypothesis, and what follows from it.
- `MassGap/Assembly*.lean`: the goal from the remaining hypotheses.
- `MassGap/Main.lean`: the goal, and the only `sorry`.

The existence proof itself (about 9,500 modules) is not a dependency yet. Lean and
Mathlib are pinned to its versions so that it can be added.

## Setup

```sh
brew install elan-init
lake exe cache get
./check.sh
```
