# `step_local`: restatement and size

Continues `Locality.md` and `LocalityCopy.md`; same abbreviations and source (commit `c1bb5a55`, Apache-2.0).
Files: `translation/locality/Step*.lean`.

**Answer.** `step_local` cannot be proved as `Winding.lean:151` stands together with `lift_dist`, for the source's own live states and
step data. The structure `Winding` can stay as it is, but it must be proved for another recursion: our own choice of step data, live
states with small tails, and distances up to renumbering of labels. The eight lemmas of `Locality.md` are not enough;
four more are needed (below). With all of them, `WindingSource.lean:390` applies. The mass gap is not proved, and neither is `step_local`.

## What is wrong with the first statement

1. **Live states.** The published live states have norm at most 1/8. One label with a large support gives such a state that a
   transplant of small labels does not see. So two states can have the same transplant and distance 1/8:
   `lift_dist_false`, `StepFail.lean:165`. This is for the full space `Show`; I did not prove it for the symmetric subspace `Home`.
2. **Step data.** `Chord` (`FullVolume/C/Ribbon.lean`) is chosen for each period separately.
3. **Labels.** Label numbers are chosen by `Classical.choice` on each torus. The outputs of a step on two tori use them differently.

## The restatement

**Live states.** A live state must also satisfy `dist s (cut r s) ≤ τ r m` for all `r ≤ q`. The step produces such states from any
input, so the runs do not change. Proved: `OneTorus`, `Limits`, `ReadsLimits` and the surviving runs carry over (`StepGlue.lean:131`, `:145`,
`:178`, `:113`).

**The pieces.** `Pieces` (`StepGlue.lean:30`) lists what the lemmas on one step must give: the cut and the transplant (isometric on what it sees),
tails of the start and of each output (`start_tail`, `step_tail`), and the copy for inputs without tails, seen on small labels (`step_copy`,
`cost_copy`, `start_copy`). They give `Winding` (`Pieces.winding`, `StepGlue.lean:190`) if

    (den (m+1) / den m)^a * τ q (m+1) + max (η q m) (ηc q m) + 2 * τ q m ≤ err q m

and with the box hypothesis the SU(2) statement (`su2_massGap_of_pieces_box`, `StepGlue.lean:260`).

**Can the choices agree for all periods?** Reading of the source, not proved:

- `tone` has no period in its type. One choice serves all.
- `order` must only be large enough (`Rain.celebrates`, `FullVolume/C/Dawn.lean:83`), but the threshold depends on the period. One number for finitely
  many periods exists; one for all periods does not follow from the source.
- It is not needed. The terms dropped above `order` can be made smaller than any positive bound (`Meadow.cashier`, `Meadow/Loft.lean:39`).
  Choose `order` so large that a further increase changes the output by at most `δ`. Then different orders cost `2 δ`: `copy_of_orders`, `StepGlue.lean:71`, proved
  with this change of order as a hypothesis.
- The terms removed by `order` are indexed by path data without a period. Their replacements live on auxiliary tori of fixed size (`moor`), and
  `Meadow.replay` (`Meadow/Tableau.lean:42`) compares them on covers.
- A choice of our own is allowed: most of the source takes the step data `Lyrics` as a variable. Only the last theorems hide it behind `∃` and must be
  run again (`factorShip`, `operaShip`, `july`). The family `C` is then the one built with our choice.

## Proved

Axioms: propext, Classical.choice, Quot.sound. All files replayed with `leanchecker`. `StepGlue.lean` uses only this project; the others use the compiled source.

| Statement | Where |
| --- | --- |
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

Guesses, in lines. Rows marked * are not among the eight lemmas.

| Item | Lines |
| --- | --- |
| Change of `order`, for the output of a step * | 400 to 1,000 |
| Running the last source theorems with our step data * | 100 to 500 |
| Distance up to renumbering; the step commutes with renumbering; `Home` * | 500 to 1,200 |
| `InputCopy` for the transplanted input | 150 to 300 |
| Sums over flagged polymers, from `flagged_copy` | 800 to 1,500 |
| Path letters made by the step; copy of the coupling correction | 500 to 2,000 |
| `step_tail` for all parts of the output * | 400 to 1,000 |
| `start_copy`, `start_tail`, `lift_live`, projection | 200 to 500 |
| Periods that do not divide each other, through a common multiple | 150 to 300 |
| `Pieces` for the source, with `τ`, `η`, `ηc` in the form `powerErr` | 300 to 700 |

Together 3,500 to 9,000, without `cost_local` (`cost_copy` in `Pieces`). `LocalityCopy.md` guessed 4,600 to 10,000.
The files `Cost*.lean` of the parallel work define a transplant for any two periods and may replace the row on common multiples.

**Largest risks:** the change of `order` (the source bounds the dropped terms, but I have not found a statement about the output), and
renumbering (`Home` depends on the chosen numbers).

## What it would give

Only a statement in the continuum limit. `su2_massGap_of_winding_box` asks for boxes that pass at arbitrarily fine spacings, on tori beyond a
period `q₀` that is not explicit. So a finished `step_local` gives the SU(2) statement if the box passes at some large enough physical size
in the continuum limit. It gives neither `Carries R 0 e` nor one explicit box.
