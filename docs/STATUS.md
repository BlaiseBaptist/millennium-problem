# Status, 2026-12-28

`MassGap/...` and `translation/...` are under `/Users/blaise/.t3/worktrees/millennium-problem/ym-cloud/yang-mills/`.
`YangMills/...` and `docs/...` are in the main project. "Lean" means machine checked; "paper" means argued but not formalized.

## 1. What is proved and what is not

**The mass gap is not proved**, neither on the lattice at all couplings nor in the continuum. Existence of the four-dimensional
theory is a published theorem (OpenAI-YM-20261104). We did not prove it; we rebuilt it, Lean's kernel accepts it, and the
independent checker `nanoda` accepts it too, after one change to the order in which it compares terms
(`translation/independent/README.md`). Nobody here reviewed that mathematics by hand. On top of it we have, in Lean, a list of
implications of the form "if these open statements hold, then the goal holds". The goal is `YangMillsMassGapStrong`
(`MassGap/GoalStrong.lean:105`): the published properties and a mass gap in the selected phase, for every compact connected
simple group. It is not identical to Jaffe and Witten's text (`MassGap/GoalStrong.md`, section D). The strongest gap proved
without hypotheses is for SU(2) lattice theory at strong coupling, `0 <= beta <= 11/20`, on every periodic spatial slice
(`su2_uniform_gap_eleven_twentieths`, `YangMills/TrackBK/Seed.lean`). That says nothing about the continuum limit, and no
priority is claimed: unchecked preprints claim larger ranges (`docs/tracks/CA.md`).

## 2. The current main theorem

`yangMillsMassGapStrong_of_finite_or_pairDecay` (`MassGap/FiniteAll.lean:38`). Hypotheses:

1. The published full existence theorem (`UpstreamFullExistence`), restated by hand in our definitions.
2. **Open.** For every simple, simply connected group and every lattice family realizing the published statement: there are a
   block radius `R`, a margin `0 < delta <= 1` and a length `l` with `FiniteCriterion C R delta l`.
3. **Open.** For every other connected simple group and every such family: there is `m > 0` with `PairDecay m`.

Conclusion: `YangMillsMassGapStrong`. One group at a time: `massGapStrongFor_of_clauses` (`FiniteAll.lean:27`).

`translation/Translation/FiniteAllWitness.lean` states the same for one named published family per group
(`yangMillsMassGapStrong_of_finite_or_pairDecay`, namespace `YangMills.PublishedInsertions`). It has no existence hypothesis,
because it imports the compiled published proof; only clauses 2 and 3 remain, for those families.

Both files are committed (`105893f`), and `FiniteAll` is in `Audit.lean`. The witness needs the compiled published proof, so it was
compiled and replayed on another machine; its axioms are the three standard ones.

## 3. The two open clauses

### `FiniteCriterion` (simply connected groups; `MassGap/FiniteCriterion.lean:214`)

**Says.** For all large `p` and infinitely many `N`: on one torus of fixed physical size, divided into cells, every block of
radius `R` cells forgets its boundary (contracts with margin `delta`) between any two boundaries outside an exceptional event of
probability at most `badBlock R delta`, a fixed number (about `10^-22` at `delta = 1/2`). The cell size is free up to `l` units.

**Why it might hold.** In a theory with a gap, cells much larger than the correlation length should see little of each other.
The massive free field meets it (paper: cells of 15 correlation lengths, `R = 220`; `MassGap/FiniteReferee.md`).

**Why doubt it.** It contains the whole infrared problem and nothing proves it at weak coupling. It is not shown to follow from
a gap. A boundary pattern that steers a whole block and is not rare enough to be excluded would break it (paper; open for SU(2)).

**Checks passed.** It implies the goal for SU(2) (Lean, `su2_massGapStrong_of_finiteCriterion`). A second reading found the
quantifiers and constants sound. The block condition holds at tiny coupling for every group (`blocksGood_of_tiny`) and fails for
Z2 at large coupling, as it should (`not_blocksGood_Z2`). No direct simulation verdict yet (`docs/tracks/CP.md` tests a related,
older clause and has no results written).

### `PairDecay` (groups that are not simply connected; `MassGap/GradedDefectPhase.lean:189`)

**Says.** For every word of observables: the lattice pair correlations at time separations `s <= s'` differ by at most
`K exp(-m s)`, up to an arbitrarily small error, for all large `p` and infinitely many `N`. The limit is not named.

**Why it might hold.** It is weaker in content than decay to the squared mean, which flux sectors can spoil. It is expected of a
theory with a gap (paper judgement). No refutation is known.

**Why doubt it.** It is a form of the gap itself. For SO(3) and the other groups with a double cover by SU(2), it follows from
`FluxPaths` (`MassGap/OneCellGap.lean`), an open clause that compares only allowed configurations differing in one cell. That clause
avoids the known obstruction, but only a trivial model is proved to satisfy it. It also follows from `ClassSeed` and
`ClassBridge` (`MassGap/FluxSeedGap.lean`): the first is one open inequality on one box in one flux class, the second is a structural
statement argued on paper only. The proof from `RuleGradedCore` is vacuous, and the
one from `LabelledCore` uses a clause expected to be false. `LocalDecay` is not proved to imply `PairDecay`.

**Checks passed.** It implies the goal for one group (Lean, `Strong.Realizes.withMassGap_of_pairDecay`). It has had no
dedicated second reading or negative control that we found.

## 4. Refuted or doubtful clauses

The implications that assume these remain correct theorems, but may be vacuous.

| Clause | Status | Reason | Lean name |
|---|---|---|---|
| **Refuted in Lean** | | | |
| `RuleGradedCore` (groups with a double cover, e.g. SO(3)) | false | a box update cannot change the flux class | `not_ruleGradedCore` |
| `RuleRoughCondition` (same groups) | false | same | `not_ruleRoughCondition` |
| Seed at every coupling for every gauge group | false | Z2 has no seed for `beta >= 1` | `not_forall_group_allCouplings` |
| **Refuted in Lean under a hypothesis** | | | |
| `GradedCondition` (one sector) | false if `LayerOrder` | ordered boundary layers, if cells are much shorter than the correlation length | `not_gradedCondition_of_layerOrder` |
| `AveragedTight` (averaged criterion with `M <= B/(1-c0)`) | false if `LayerOrder` | same | `not_averagedTight_of_layerOrder` |
| `GradedCoreCalm` (flux sectors) | false if `Reglues` and `TwoWeights` | local updates would merge the flux classes | `not_gradedCoreCalm` |
| `BoxCondition`, one sector | false if `FaceOrder` | a rough boundary orders the layer behind a face | `not_boxCondition_of_faceOrder` |
| `PhysicalGap` for SO(3)-type groups | false if `FluxSplitting` | light magnetic flux sectors | `not_physicalGap_of_fluxSplitting` |
| **Expected false (paper, numerics)** | | | |
| `GradedCore`, `LabelledCore`, `CoreAnyUnit`, `FluxAnyUnit` | expected false | same class-merging obstruction | none |
| `BoxCriterion` for SU(2) | probably false | contains `BoxCondition`; `FaceOrder` rests on paper and a small simulation | none |
| `CoreBox` | doubtful | rough boundaries; the flux-class argument does not apply to it | none |
| `OneStep` at `L0 = 8`, `delta = 0.02`, `A > 4` | indicated false | indirect numerics only | none |

`LayerOrder`, `FaceOrder`, `Reglues` and `TwoWeights` are unproved. A simulation (`docs/tracks/AF.md`) found that a strong
abelian layer does order, but thermal noise on the face stops one cell from steering it (one noise sample; weak evidence).

## 5. The infrared part: what was tried

- **NW** (new mechanism): none found. Concavity of the defect in the scale passes the tests made, with no idea for a proof.
  Very nonlinear actions and stacked theories rule out arguments from dimension, group and positivity alone.
- **IR** (ten classical tools on the criterion with typical boundaries): none proves it. None uses the fact that the SU(2) flow
  does not stop at coupling of order one. Testing one observable against one shell cannot work, because every theory has a quiet
  shell (`wilson_exists_quiet`, Lean).
- **CAP** (computer-assisted proof through the crossover): hopeless with known methods. It would need a certified error of about
  `7 * 10^-6` per site for one coarse step, for every coarse field, about 31 times; cost is exponential in the variables.

- **UB** (short-distance half plus a coarse start, `MassGap/SplitStart.md`): the implication is proved. The published construction does not supply
  its hypotheses, because it has hypercubic tori only and no expansion with two slabs held.

## 6. Running or next (end of `docs/PLAN.md`)

- **DP:** a Lean proof of `ClassBridge`.
- **AV:** `FluxPaths` on one finite torus, and a model that satisfies it with real contraction.
- **SK:** does a gap imply `FiniteCriterion`? If not, what is the weakest finite clause that it does imply?
- **RF:** a second reading of `FluxPaths`. Finished before that: `FiniteCriterionGauge`, a form up to gauge that `FiniteCriterion` implies and
  that still gives the goal for SU(2) (`MassGap/FiniteGaugeCriterion.lean`).
- **PD:** a second reading of `PairDecay`.
- **LT:** recent outside work on the long-distance problem.
- **CP:** a simulation of how far one boundary cell acts, with U(1) as the control that must fail.
