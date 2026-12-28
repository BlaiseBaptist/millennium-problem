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
simple group. It is not identical to Jaffe and Witten's text (`MassGap/GoalStrong.md`, section D). A weakness that an outside
paper reports for the published specification does not touch it (`yangMillsMassGapStrong_iff_ohta`, `MassGap/GoalOhta.lean`). The strongest gap proved
without hypotheses is for SU(2) lattice theory at strong coupling, `0 <= beta <= 11/20`, on every periodic spatial slice
(`su2_uniform_gap_eleven_twentieths`, `YangMills/TrackBK/Seed.lean`). That says nothing about the continuum limit, and no
priority is claimed: unchecked preprints claim larger ranges (`docs/tracks/CA.md`).

## 2. The current main theorem

`yangMillsMassGapStrong_of_boxes` (`MassGap/CoverSeedAll.lean:21`): the whole goal from one box of fixed physical size for each group. Hypotheses:

1. The published existence theorem together with its property `PowerInsertions` (`PublishedWithPowers`), restated by hand in our definitions.
2. **Assumed, classical.** A finite cover for each group that is neither simply connected nor a quotient of some SU(N) (`CoversAssumed`).
   Two tracks are proving it.
3. **Open.** `OnePair C Q 0.01 0.001` at some physical size `Q`, for every simply connected simple group.
4. **Open.** `ClassSeed` for every other connected simple group.
5. **Not proved.** `ClassBridge` for the same groups: structure of the theory, no gap in it. Two of its three parts are in Lean for ℤ/2: the strip rule
   (`class_of_good`, `MassGap/FluxBridgeStep.lean`) and the rarity of long monopole lines (`good_rare`, `MassGap/FluxRare.lean`). The operator, the
   assembly and general kernels are in work.

Clauses 3 to 5 are asked of every lattice family that realizes the published statement and has `PowerInsertions`. Conclusion:
`YangMillsMassGapStrong`. A hostile second reading refuted none of them, alone or together (`MassGap/CoverSeedReferee.md`).

An older form needs no covers and no `ClassBridge` (`yangMillsMassGapStrong_of_onePair_or_pairDecay`, `MassGap/OnePairAll.lean`), but its clause for
the groups that are not simply connected, `PairDecayAlong`, is the gap itself.

## 3. The two open clauses

### `OnePair` (simply connected groups; `MassGap/ConversePair.lean`)

**Says.** Take the torus of the box test: time length `2Q`, cross-section `(4Q)^3` in physical units. Hold the first time slice fixed. For all
large `p` and infinitely many `N`: any two choices of that slice, outside a set of probability at most 0.001, give laws of the opposite slice
that differ by at most 0.01 (means of functions bounded by 1).

**Why it might hold.** With a gap, opposite slices of a large enough box should be nearly independent. It is equivalent, in Lean, to the seed of
the box test (`seedAlongCouplings_iff_onePair`), so it is the weakest clause that acts through the seed.

**Why doubt it.** It contains the whole infrared problem, and nothing proves it at weak coupling. It also asks for more than a gap: one vacuum, and
confinement if the group has a centre (paper).

**Sufficient for it: `FiniteCriterion`** (`MassGap/FiniteCriterion.lean:214`): on one torus, blocks of radius `R` cells contract between any two
boundaries outside an event of fixed small probability (about `10^-22` at `delta = 1/2`). It can hold (massive free field, on paper), and it
fails for Z2 at large coupling, as it should. But it is **stronger than a gap**: a spin model with exactly independent cells at distance 3 fails
its block condition for every `R` and `delta` (`independent_not_blocksGood`, Lean). Whether SU(2) meets it is open.

### `ClassSeed` (groups that are not simply connected; `MassGap/CoverSeedGap.lean`)

**Says.** Write `A` for the kernel of the cover and `Z0(T; S)` for the partition function of the class without flux on a torus of time length `T`
and cross-section `S^3`. For all large `p` and infinitely many `N` there is a size `L`, between one and `K` physical units, with
`3 log |A| + 2 log Z0(2L; 4L) - log Z0(4L; 4L) <= 0.05`.

**Why it might hold.** The left side is 0 if one state dominates, for every `A` (`seed_const`, Lean). A theory with a gap, one vacuum and a string
tension should pass on a large enough box (paper).

**Why doubt it.** It contains the infrared problem, and it asks for confinement: equal energies in all electric sectors give `3 log |A|` and fail
(`not_seed_free`, Lean).

**It needs `ClassBridge`**, a structural statement: each flux class comes from a positive operator in every direction, up to very rare long monopole
lines. The whole is argued on paper; for ℤ/2 the strip rule and the rarity of long lines are proved in Lean. Two hostile readings found no error (`MassGap/FluxSeedReferee.md`, `MassGap/CoverSeedReferee.md`).

**What it replaces.** `PairDecayAlong` (`MassGap/PairReferee.lean`) holds for a published family exactly if every sequence of volumes has a
refinement with a published limit in which every phase has a gap (`Strong.Realizes.pairDecayAlong_iff`, Lean). So it reduces nothing. The routes
through `RuleGradedCore` and `FluxPaths` are vacuous, and the one through `LabelledCore` uses a clause expected to be false.

## 4. Refuted or doubtful clauses

The implications that assume these remain correct theorems, but may be vacuous.

| Clause | Status | Reason | Lean name |
|---|---|---|---|
| **Refuted in Lean** | | | |
| `RuleGradedCore` (groups with a double cover, e.g. SO(3)) | false | a box update cannot change the flux class | `not_ruleGradedCore` |
| `RuleRoughCondition` (same groups) | false | same | `not_ruleRoughCondition` |
| `FluxPaths`, `PathCore`, `CoverPaths` (one-cell clause for flux groups) | false for the published families | a path of boundedly many one-cell steps cannot move a link far at small spacing | `not_fluxPaths`, `not_pathCore`, `not_coverPaths` |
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

- **DP, AV, SK:** a Lean proof of `ClassBridge`: the topology of the strips between slices, the rarity of long monopole lines, and the operator.
- **AS:** the main theorem for the named published families, without the existence hypothesis.
- **IK:** a check of the headline theorems by an independent kernel.
- **SK:** the one-box reduction for every group that is not simply connected.
- **AV:** the analytic half of `ClassBridge`: long monopole lines are rare on tori with unequal sides. The path route of `FluxPaths` is closed.
- **RM:** the mechanism behind the 2026 proof of decay in the 2D O(n) model, tried on SU(2) in 4D (`docs/tracks/LT.md`, section 3).
- **CP:** a simulation of how far one boundary cell acts, with U(1) as the control that must fail.
