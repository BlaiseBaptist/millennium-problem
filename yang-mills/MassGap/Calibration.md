# Track KL: are the couplings of the published SU(2) construction calibrated?

**Verdict: undetermined by the published proof.** It establishes the one-loop slope with an error of size at least 1 allowed in
every step. It has no two-loop coefficient. Calibration is expected to be true, but it is not proved, here or there.

In Lean: calibration of the actual published family is a bounded sum of step errors, it follows from two explicit missing
statements, and the published step bounds do not imply it.

Paths without a folder of ours are in `lean/` of the published repository at `c1bb5a55` (Apache-2.0, only cited and used by name).

## How the couplings are defined

1. The published proof uses the run `YM.Independent.fundedRun` (`Comparators/Existence/Solution.lean:32`,
   `YM/Independent/ConstructionRun.lean:30`). It is picked by `Classical.choose`.
2. `beta N p` is `C.path.β N p N`, the coupling of the finest level (`YM/Source/Construction.lean`, `Family.beta`).
3. Tuning: for each `N`, `p` separately, an intermediate value argument picks the bare coupling so that the coupling at level 0
   is exactly `bar` (`YM/Shoot/Reach.lean`, `successful`; `YM/RG/History.lean:230`, `reaches`). `bar` is one constant.

## What is proved about them

| Statement | Error | Where |
|---|---|---|
| step: `β(m+1) - β(m) = s log(block m) + error` | `≤ drift(m+1)` | `YM/RG/History.lean:214`, `Transfer` |
| size of `drift` | at least 1, at most `log(block m) / J²`, `J → ∞` | `YM/PCalc/Loop.lean:112`; `History.lean`, `driftSmall` |
| slope: `β(m) = bar + s log D_m + o(log D_m)` | sum of the drifts | `YM/Shoot/Race.lean:23`, `trajectory` |
| step against the one-loop shift: `β(m) - β(m+1) = alpha(N,m) + error` | `≤ β̂^(-1/10) / 64` | `YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean:67`; the rate in `YM/Integration/FVA1Physical/Wilson/ResetRate.lean:15` |
| one-loop shift: `alpha(N,m) = -s log(block m) + error` | `≤ drift - 1` | `YM/PCalc/Loop.lean:112`, `kinetic` |
| for fixed `m`, `alpha(N,m)` converges as `N → ∞` | no rate, limit not computed; I did not check it for `fundedRun` | `YM/UVExtension/Reward/Lights.lean:70`, `Ends.prices` |

- **One-loop slope: yes.** For SU(2) it is `s = 11/(3π²)` (Lean, `slopeConstant_eq`).
- **Two-loop coefficient: no.** The formal beta function in the MS-bar half has its coefficients below order 3, at order 3 and at even
  orders (`YM/FVA2/Lambda/AtLast.lean:62`). Order 5, the two-loop one, is never computed. It would be a multiple of the squared
  Casimir constant. I searched all 37,657 files for that, for the numbers 34/3, 51/121, 102/121 and for the usual words. I found nothing.
- **Summable errors: no.** `drift ≥ 1` adds up to at least the number of levels. The finer error `β̂^(-1/10)` also has no bounded sum:
  blocks are at most about `log² β̂` (`YM/MatchingLedger/Compass/Deck.lean:84`), so there are about `β̂ / log log β̂` levels below `β̂`.

## Why the two-loop coefficient cannot be avoided

`Calibrated twoLoopLength` is one-sided: `β ≤ s (log D + κ log β + B)`, `κ = 51/121`. The expected truth is equality up to a constant,
with this same `κ`. So a proof has no room: it must show that the coefficient is at most exactly `51/121`. One-loop bounds, however
sharp, leave a term of size `log β` open. (This uses the expected behaviour, so it is an argument on paper.)

Choosing differently does not help:

- **The choice of run, blocks, `J` or `bar`.** Every run comes with the same kind of bounds. Physics predicts that every choice is
  calibrated, and nothing in the source proves it for any.
- **A subsequence of cutoffs.** `Calibrated` already asks for infinitely many `N` only.
- **Changing the unit of length by a factor that grows with `N`.** Towards smaller `β` relative to `D` this needs control of the theory
  at distances that tend to infinity, which the source does not have. The other direction makes calibration worse.

## Lean

`translation/Translation/Calibration.lean`, `translation/Translation/CalibrationWitness.lean`. Checked on the compiled published proof,
replayed with `leanchecker`, axioms `propext`, `Classical.choice`, `Quot.sound` for each.

| Theorem | Says |
|---|---|
| `witness_realizes` | the family of `fundedRun` satisfies `Strong.Realizes B C` for some `B`. So `C` is now a named family |
| `calibrated_iff_excess`, `witness_calibrated_iff` | it is calibrated if and only if the sum of "step minus two-loop step" is bounded above, at large `p` for infinitely many `N` |
| `uncalibrated_path` | on its schedule there are couplings with the same `bar`, step bound (`drift`), band and slope that are **not** calibrated |
| `exists_calibrated_of_missing` | `∃ B C, Strong.Realizes B C ∧ C.Calibrated twoLoopLength`, **from two hypotheses that are not proved** |

- `uncalibrated_path` does not say that the published family is uncalibrated. Its couplings are not claimed to come from a
  renormalization step, and they do not obey the finer bound against the published `alpha`. That bound only moves the question to `alpha`.
- `jointExistence` hides its family behind `∃`. `witness_term` takes the compiled proof term and states it again with the extra clause
  `run.family = …`. The kernel checks the result, so this code need not be trusted. No published proof text is copied.

## What is missing

Both are definitions in `Calibration.lean`, asked of `witnessRun`.

1. **`OneLoopConstant`**: `∑_{m<N} (-alpha(N,m) - s log(block m)) ≤ A` for all `N`.
   Needed: the shifts of successive steps add up to the shift of one large step, and that one equals `-s log D + O(1)`, uniformly in
   the block sizes and in the changing masks and kernels. The convergence at fixed `m` above is a start, but it has no rate.
2. **`TwoLoopRemainder`**: `∑_{m<N} (β(m+1) - β(m) + alpha(N,m) - s κ (log β(m+1) - log β(m))) ≤ E` for all `N`, `p`.
   Needed: (a) the step to second order in `1/β`, with an error that has a bounded sum; (b) its coefficient, `51/121`.
   For (a) the source comes close: `scene_reset_uniform` (`YM/Integration/FVA1Physical/Wilson/SceneResetRate.lean:39`) has an error
   `β̂^(-(r+1/4)/2)` for any `r`. It belongs to the MS-bar half, which is not compiled, and it assumes a `Docket`, which I did not
   find for `fundedRun`. (b) is a two-loop calculation and nothing in the source does it.

How large (my estimate, from the size of the one-loop work): the one-loop shift with an `O(1)` error per step is the folder
`YM/Next/STATIONARY`, 59 files and 27,428 lines. The one-loop MS-bar coefficient is `YM/FVA2/Lambda`, 32 files with very long lines.
Part 1 is some thousands of lines. Part 2 (b) is at least as large as the one-loop work, likely larger. It is a project, not a lemma.

## A warning about `calibrated_of_steps`

Its errors `e m` may not depend on `N`. They must then cover the steps next to the cutoff for every `N`, where lattice effects of size
`1/β̂(m)` are expected, and `∑ 1/β̂(m)` is not expected to be bounded. The theorem is correct, but its hypothesis may be too strong for the real
couplings. Use `calibrated_of_missing` or `calibrated_iff_excess`, where the error may depend on `N` and `p`.

## Consequence for the project

The reductions that use one published family (`su2_massGapStrong_of_family`) can now name it: `wilsonFamily witnessRun.family`. That their open
inequality is believable for it still rests on calibration, which is expected and not proved.

## Run it

On `littlearch`: `bash ~/agent-work/ym-kl/run.sh` (2 threads, sandboxed, about 20 seconds). It uses, read-only, the published build in
`ym-build` and the translated copy of our project in `ym-translate`. The two files are not in `translate.sh` or
`translation/lakefile.toml`, since this track edits no existing file.

## Uncertain

- Names in the source are not descriptive. A two-loop result under an unrelated name, without the numbers above, could have been missed.
- The heuristics (calibration is true, the constants are bounded, lattice effects near the cutoff) are standard physics, not proofs.
