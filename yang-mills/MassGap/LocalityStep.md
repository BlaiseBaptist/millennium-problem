# `step_local`: restatement and size

Continues `Locality.md` and `LocalityCopy.md`; same abbreviations and source (commit `c1bb5a55`, Apache-2.0).
Files: `translation/locality/Step*.lean`.

**Answer.** `step_local` cannot be proved as `Winding.lean:151` stands together with `lift_dist`, for the source's own live states and
step data. `lift_dist` is not needed: `Carry` (`StepRun.lean:26`) is a weaker statement without it and gives the same conclusion
(`su2_massGap_of_carry_box`, `StepRun.lean:536`). It keeps the live states of the source, needs no renumbering of labels, and one `order`
serves all periods. What is left is the copy itself with its error bounds. The mass gap is not proved, and neither is `step_local`.

**Status, 28 December 2026: stopped.** The copy of a published step fails in the form used here; see "Where it stopped". The sections "Left" and
"One definition of the transplant" describe the plan before that.

## What is wrong with the first statement

1. **Live states.** The published live states have norm at most 1/8. One label with a large support gives such a state that a
   transplant of small labels does not see. So two states can have the same transplant and distance 1/8:
   `lift_dist_false`, `StepFail.lean:165`. This is for the full space `Show`; I did not prove it for the symmetric subspace `Home`.
2. **Step data.** `Chord` (`FullVolume/C/Ribbon.lean`) is chosen for each period separately.
3. **Labels.** Label numbers are chosen by `Classical.choice` on each torus. The outputs of a step on two tori use them differently.

## The restatement

**No lower bound for the transplant.** `lift_dist` was used to compare two cutoffs at one period (`WindingSource.lean:121`). Two runs
with the same cutoff and period differ, at every level, by at most the difference of their couplings (`cone`, `StepCone.lean:52`; `cone_beta`,
`:119`), proved from the published one-step estimates. So couplings are enough to compare, and a transplant keeps the coupling. This has three effects:

- The transplant may depend on the cutoff. The source numbers the labels of an output by `Classical.choice`, so the transplant of the
  output follows from that of the input, level by level from the top. No step has to commute with a renumbering.
- States that differ only by winding labels do no harm, so live states need no small tails. Only the states of a run need
  them (`Tame`), and every output of a step has them.
- Convergence in the cutoff is asked for couplings only (`Runs.cauchy`, `StepRun.lean:54`), not for activities.

**Symmetry (`Home`).** The published step is Lipschitz (`ticket`) for two states with the same permutations. `Level` (`StepHome.lean:59`) is the set
of all symmetric states of norm at most 1/8, with the largest distance that is at most the norm inside each `Home`. Zero lies in every `Home`.
The published step is Lipschitz for it, for any two states (`out_lip`, `drum_lip`, `StepHome.lean:193`, `:228`).

**The pieces.** `Parts` (`StepRun.lean:461`) lists what the lemmas on one step must give. It replaces `Pieces` of `StepGlue.lean`. `Parts.carry` gives `Carry` if

    (den (m+1) / den m)^a * τ q (m+1) + max (η q m) (ηc q m) + τ q m ≤ err q m

**One order for all periods.** Above a bound that depends on the path data and the level only, a further increase of `order` does not change the output
at all (`moment_order`, `StepOrder.lean:179`). The reason: only finitely many path terms are short enough to be removed. So there is a full set of step data
whose `order` and `tone` do not depend on the period (`steady_lyrics`, `StepOrder.lean:239`). `copy_of_orders` is not needed.

One condition is left. The form of the path data (`Prairie`) is needed for all `m < N` (`enough_of_paths`, `StepPaths.lean:86`). The construction in the
source has it (`prairie_of_revised`, `StepPaths.lean:125`), but the published structure `Imperial` does not record it, and `Cadre` gives it only for `N` large at each `m`.
So the last theorems of the source have to be run again with this clause and with our step data. `for_any_run` (`CostExists.lean`) then gives the published existence theorem
for such a run. The run of `priced_family` does not have the clause yet, and its history is built with step data that we do not control.

## Proved

Axioms: propext, Classical.choice, Quot.sound. All files replayed with `leanchecker`. `StepGlue.lean` and `StepRun.lean` use only this project; the others use the compiled source.

| Statement | Where |
| --- | --- |
| The SU(2) statement from `Carry`, one-torus facts and the box | `su2_massGap_of_carry_box`, `StepRun.lean:536` |
| `Carry` from the lemmas on one step | `Parts.carry`, `StepRun.lean:484` |
| The difference of two runs is at most that of their couplings | `cone_beta`, `StepCone.lean:119` |
| The step is Lipschitz for states of different symmetry | `out_lip`, `drum_lip`, `StepHome.lean:193`, `:228` |
| The output does not depend on `order`, above a bound free of the period | `moment_order`, `StepOrder.lean:179` |
| Such a bound exists for the constructed path data | `enough_of_paths`, `prairie_of_revised`, `StepPaths.lean:86`, `:125` |
| Cut by size: tail at most `exp (-θ s)` if the bounds hold with exponent larger by `θ`; for `K` and for field derivatives | `rest_state`, `StepCut.lean:215` |
| The same for the coupling correction `delta` | `delta_cut`, `StepCut.lean:242` |
| Fused labels of `K`: large ones are small in norm, at the exponent of the norm itself | `fused_tail`, `StepFuse.lean:151` |
| Moving a support between tori, any two periods; cover numbers and flags | `cover_mv`, `flag_iff`, `StepMove.lean:138`, `:223` |
| Field derivatives and norms under the move, same constants | `regular_look`, `sup_look`, `StepLocal.lean:62`, `:82` |
| Transplant: distance is that of the small parts; commutes with a shorter cut | `dist_lift`, `cut_lift`, `StepLift.lean:560`, `:587` |
| The published labels of a torus and a cover pair up; transplant with no condition on labels | `coverMatch`, `dist_raise`, `StepCover.lean:352`, `:482` |

`rest_state` needs a larger exponent for the output than the norm has. `fused_tail` does not, but asks for the tail of its input letters.
Neither is applied to a full output yet. `coverMatch` needs that one period divides the other.

## Left

Guesses, in lines.

| Item | Lines |
| --- | --- |
| Last source theorems again, with our step data and `Prairie` for all `m < N` | 100 to 500 |
| The pairing of labels for each cutoff and level; `liftS W` maps each `Home` into a `Home`; `start_copy` | 400 to 1,000 |
| Large-field part of the output, from `smiles_match` and `smiles_tail` | 200 to 600 |
| Path letters made by the step; copy of the coupling correction | 500 to 2,000 |
| `step_tail` for all parts of the output | 400 to 1,000 |
| `TorusFlow`, `OneTorus`, `Runs` and `Parts` for the source, errors in the form `powerErr` | 400 to 900 |

Together 2,000 to 6,000. No longer needed: the effect of `order` on the output, distances up to renumbering, a projection to the smaller torus.
Done in `Cost*.lean`: `InputCopy` for the transplanted input, periods that divide each other, the vacuum constant.

**One definition of the transplant.** `liftS W` (`StepLift.lean`) for a pairing `W` with `Covering` (`StepCover.lean:61`), on periods that divide each other
(`divisor_chain`, `CostState.lean`). `raise` is the case of the fixed pairing `coverMatch`, which keeps the number inside each address. That pairing does not fit the outputs of
a step, whose numbers are chosen anew on each torus. So `W` has to be chosen for each cutoff and level, from the pairing one level above.
`covering_copy` holds for every such `W`; `raise_cost` is stated for `coverMatch` only.

**Not proved:** that `liftS W` maps `Home T` into some `Home T'`, and that the pairing of the outputs exists as one `Covering` for all fields and states.
`smiles_match` (`FlagCopy.lean`) gives it for one ball and one field.

## Where it stopped

**Lipschitz bound of the vacuum constant (`cost_near`): proved in Lean.** `cost_lip` and `cost_near_units` (`StepCost.lean:452`, `:516`), for any two states in one
`Home`, with a constant (`couplingRate`) that depends only on the block, the kernel and the group. Not yet put into a `OneTorus`.

**Convergence of the vacuum constant (`cost_cauchy`): a plan on paper, not in Lean.** At a fixed level and torus:

1. The new constant is `log (push 1) / sites`. It has a lower bound uniform in the cutoff, from `weighty_below` (`StepCost.lean:205`, Lean) and `line_cost`
   (`:292`, Lean). Still to show: the number `ground` in `line_cost` is zero.
2. `Winter` (`FullVolume/Glide/Vac.lean`) gives convergence of couplings, activities and paths. With `Flux.fanned` (`FullVolume/Fields/Cement.lean`) and `account`
   (`Fields/Basin.lean`) the integrals `push 1` should converge, and by step 1 their logarithms too.
3. Uniform in the offset: by contradiction, with compactness of the offset interval.

The other fields of `OneTorus`, `Runs` and `ReadsLimits` have not been checked against the source one by one.

**Path letters and coupling correction: not proved.** I only read the source. The letters made when the coupling is reset (`fresh`, `loan`) depend on `delta`,
and `delta` differs between two tori through labels that wrap around. `delta_cut` bounds a tail of `delta`; there is no statement that compares two tori.

**What stops the route** (found in `LocalityCopy.md`, on paper except for the first):

- No pairing of labels fits the averaged outputs (`LiftFail.lean`, Lean). So the advice above to choose `W` for each level does not work.
- Adding up labels with the same address does not repair it. The site of an output label is chosen separately on each torus (`locate`), so totals per address
  depend on how the labels were split.
- Equal densities at one level do not stay equal at the next, because the couplings then differ slightly.

For the last point I know no lemma in the source. A search of lemma names in four folders found none. `drum_lip` and `out_lip` (`StepHome.lean:228`, `:193`)
bound the change by the coupling difference and the distance of the activities. Two runs with equal density need not be close in that distance, so they do not close the gap.

**A restart needs:**

1. A step of our own whose output sites are fixed by the support and agree with covers, with the published bounds proved again for it.
2. With that step: totals per address of the output depend only on those of the input. Then `drum_lip` and `out_lip` could control many steps, since the
   comparison is in norm and not only in density. This is a guess.
3. The comparison of `delta` and the path letters on two tori, with the wrapping error.
4. `cost_cauchy` in Lean by the plan above, and the remaining rows of "Left".

## What it would give

Only a statement in the continuum limit. `su2_massGap_of_winding_box` asks for boxes that pass at arbitrarily fine spacings, on tori beyond a
period `q₀` that is not explicit. So a finished `step_local` gives the SU(2) statement if the box passes at some large enough physical size
in the continuum limit. It gives neither `Carries R 0 e` nor one explicit box.
