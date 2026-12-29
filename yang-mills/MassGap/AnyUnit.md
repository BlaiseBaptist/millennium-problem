# The criteria with no unit of length

**The mass gap is not proved.** Labels: **[Lean]**, **[read]** (in the published source, not checked in Lean), **[paper]**, **[guess]**.
Axioms in all files: `propext`, `Classical.choice`, `Quot.sound`.

## Result

The unit of length is free, for every group and every family of even periods. No divisibility is needed. The cells need not be equal.

- `Ultra.FreeUnit C` is the main form of the clause for one sector. **Open.** It gives `LocalDecay` [Lean: `localDecay_of_freeUnit`] and the
  strong goal for SU(2) [Lean: `su2_massGapStrong_of_freeUnit`].
- `LocalBox.CoreAnyUnit C S` is the same for the flux sectors, in place of `GradedCore`. Not refuted, but **expected to be false** for the reason in
  `Averaged.md`, section 11: a box cannot see the flux class.
- `AnyUnitAll.yangMillsMassGapStrong_of_anyUnit`: the goal for all connected simple groups from both, with the published theorem and the assumed
  covers [Lean].

## 1. Why the periods do not help

The published periods are `4 (M + i + 1)`, `i = 0, 1, …` (`YM/Price/Waits.lean`, `page` and `Program.book`) [read]. For each `ℓ` infinitely many are
divisible by `ℓ`, but not all from some point on. So `coarse` works for the full family only for `ℓ = 1, 2`.

A subfamily of periods was not used. `Realizes` speaks about every sequence of periods, and its data have types that depend on the family. All of it
would have to be carried over.

## 2. Unequal cells

`shareCell l Q` divides `l` lattice positions into `Q ≤ l` cells: `x ↦ ⌊x Q / l⌋`. Two cell sides differ by at most one lattice step. For `Q ∣ l` these are the
old cells [Lean: `shareCell_mul`].

The core (`joint_rare`, `graded_torus`, `ball_mixing`, …) takes any map from links to cells. It uses three facts, all [Lean]:

| Fact | Where |
| --- | --- |
| the links of a plaquette lie in neighbouring cells, so the Wilson weight has the Markov property | `shareCell_close`, `splitCells` |
| time `0` goes to cell `0` and half the period to cell `⌊Q/2⌋` | `share_zero`, `share_half` |
| the number of cells grows with the period | `a * P ≤ Q` in the clause |

`FreeUnit` asks for constants `R, δ, c₀, B, φ₀, M, θ, a`, and then, at large periods and for infinitely many spacings, for **some** `Q` with
`a P ≤ Q ≤ side`. So a cell has at most `1/a` units. Its size may depend on the period and the spacing. `freeUnit_of_length` is the plain case `Q = ⌊P/ℓ⌋`.

It is implied by `AnyUnit`, `AveragedCondition` and `GradedCondition` [Lean].

## 3. The flux sectors

The sectors, the core of small fields and `CoreSlow` stay in the units of the family. Only the graded criterion and `Calm` use the new cells (`tile`),
which are unions of unit cells, so `Q ≤ P`.

- `pre_ball`: a cube of new cells that does not wind around the torus lies in such a cube of unit cells [Lean]. This needs an even period.
- `CellRule.tiled`: so the sectors of every local rule have the Markov property in the new cells [Lean].
- `localDecay_of_coreAnyUnit`: `CoreAnyUnit` and `CoreSlow` give `LocalDecay` [Lean].
- `coreAnyUnit_of_gradedCore`: `GradedCore` is the case `Q = P` [Lean].

## 4. How to put in another clause for the sectors

- `yangMillsMassGapStrong_of_method` takes any clause `Flux κ C` with a proof (`use`) that it gives `HasMassGap`. `PairDecay` fits, through
  `Strong.Realizes.withMassGap_of_pairDecay`.
- A lemma for one torus with an abstract `cell` works in the new cells as it stands. Take the splits from `LocalSectors.Tiled.splits`, positivity from
  `glue_pos_rule`, and the cells of the slices from `share_zero` and `shareCell_half`.

## 5. Limits

- `CoreSmooth` is not an alternative here. `GradedAll.FluxClauses` allows it, `FluxAnyUnit` asks for `CoreSlow` (`SlowGrowth`).
- `AnyUnitAll.fluxSectors` takes its two constants from `FluxCover.ruleReached`. `GradedAll.fluxSectors` takes them from
  `exists_localDecay_of_graded`. Lean does not know that they agree. So there is no implication between the two all-groups theorems for the flux part.
  Defining `GradedAll.delta` and `count` from `ruleReached` would remove this.
- The clauses stay open. The attack in `Sceptic.md` was aimed at a unit much shorter than the correlation length. It does not apply to `FreeUnit` as it stands,
  because the size of a cell may now be chosen. Whether a good size exists is the open question.

## Files

| File | Content |
| --- | --- |
| `AnyUnitCells.lean` | the cells, the Markov property |
| `AnyUnit.lean` | `FreeUnit`, SU(2) |
| `AnyUnitTiles.lean` | sectors in new cells, one torus |
| `AnyUnitSector.lean` | `CoreAnyUnit`, `LocalDecay` |
| `AnyUnitAll.lean` | all groups |
| `../translation/Translation/AnyUnitWitness.lean` | the same for the named published families |
