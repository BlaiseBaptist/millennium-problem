# Yang–Mills existence and mass gap, in Lean 4

**Goal:** a Lean file that compiles and proves
[`YangMills.existenceAndMassGap`](MassGap/Main.lean), with no `sorry` and no added axioms.

**Status: not proved.** `Main.lean` still contains a `sorry`. Compiling is not enough:
Lean accepts a `sorry` with only a warning. The goal is met when this passes:

```sh
./check.sh --final
```

`./check.sh` alone checks work in progress: everything builds, and only the final
theorem depends on `sorry`.

## The theorem

For every compact matrix group with simple nonabelian Lie algebra, there is a scaling
limit of 4D Wilson lattice gauge theory that satisfies the Wightman axioms and has a
mass gap: no energy spectrum in `(0, Δ)` for some `Δ > 0`, with a finite supremum of
such `Δ`. See [Target.lean](MassGap/Target.lean) and [Gap.lean](MassGap/Gap.lean).

It is the published existence statement, `JointExistence`, plus the gap clause.

## What is left

`existenceAndMassGap_of_inputs` proves the goal from three inputs
([Reduction.lean](MassGap/Reduction.lean)). None is proved here.

| Input | What it says | State |
|---|---|---|
| `ConstructionPassingBox` | At one physical size, the box test holds as the spacing goes to 0 | **Open problem, no known method.** Existence without the box test is proved in Lean by OpenAI |
| `BoxTransfer` | A passing box gives a gap in the continuum theory | Others claim versions of this in Lean, using extra facts about the construction. Our form may need those as hypotheses |
| `ExcitedState` | The Hilbert space is larger than the vacuum line | Expected to follow from the trace test; not written |

This route is one option. Any proof of the goal counts.

## Files

- `PublicTheory.lean`, `PublicWilson.lean`, `ChallengeSpec.lean`: the published
  specification, copied unchanged from
  [OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028) at
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, Apache-2.0
  ([license and notice](third_party/openai-ym)). Do not edit.
- `MassGap/Gap.lean`: definition of the gap and proved lemmas.
- `MassGap/Target.lean`: the statement to prove.
- `MassGap/BoxTest.lean`: partition functions and the box test.
- `MassGap/Reduction.lean`: the goal from the three inputs.
- `MassGap/Main.lean`: the goal, and the only `sorry`.

The existence proof itself (about 9,500 modules) is not a dependency yet. Lean and
Mathlib are pinned to its versions so that it can be added.

## Setup

```sh
brew install elan-init
lake exe cache get
./check.sh
```
