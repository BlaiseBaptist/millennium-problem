# Track ES: the strong-coupling end of `TunedStep`

Status: **the step inequality is needed only while the weight is wider than `1/50`.** Below that width it is a theorem for `δ ≥ 10⁻⁷`,
boxes from 512 on. **This does not touch the crossover or weak coupling**; there `TunedStep` is as open as before. The mass gap is not proved.

Files: `YangMills/TrackES/{Gibbs,Narrow,Main}.lean`, `num/stop.py`; `MassGap/TunedAbove.lean` in the other project. Notation as in `TD.md`.

## Proved [Lean]

| Statement | Where |
|---|---|
| `narrow_defect`: every continuous positive weight of width at most `1/50` has defect at most `10⁻⁷` on every box `L ≥ 1024` | `Narrow.lean` |
| `narrow_defect_small`: for every `δ > 0` there is one `L₁` with defect at most `δ` for all these weights and all `L ≥ L₁` | `Narrow.lean` |
| `osc_half`: `log f` oscillates by at most `κπ²/2` (Track F: `κπ²`) | `Narrow.lean` |
| `su2ScalingSeed_of_tunedStepAbove`: T3 from `TunedStepAbove` with `w ≤ 1/50`, `L₁ ≥ 1024`, `δ ≤ 0.0385`, nothing else assumed | `Main.lean` |
| `above_of_tunedStep_eight`: `TunedStep` at `L₀ = 8` implies `TunedStepAbove` at `w = 1/50`, `L₁ = 1024`, same `k₀, M, δ`, if `M ≥ 1/3` | `Main.lean` |
| `stepAt_of_narrow`: the step inequality for weights of width at most `1/50` | `Main.lean` |
| `u1_not_tunedStepAbove`: false for U(1), given its Coulomb phase | `Main.lean` |
| `seedAlong_of_above`, `su2_massGapStrong_of_above`, `above_of_tunedStepAlong`: the same along the published couplings | `TunedAbove.lean` |

No class function or positivity of coefficients is needed, and the gap holds for every group with a covering torus, U(1) included.

**The new hypothesis (open).** `stop` is the first step at which the weight itself, not its target, has width at most `w`. `TunedStepAbove` asks
`D(f_n, 2^(m+1) L₁) ≤ max (D(f_(n+1), 2^m L₁)) δ` for `n + m + 1 ≤ stop` only. So every `f_n` in it is wider than `w`; the last `f_(n+1)` is not.
I proved one direction, `TunedStep` implies it. I did not prove that the converse fails.

**Along the published couplings.** `TunedStepAlong` implies the new form at the same box `L₁`; from a smaller box it is not shown. The strong-coupling
gap enters as the hypothesis `NarrowGap`, because its proof (`narrow_defect`) needs files that are not copied there.

## Method

Write `f = e^c e^(-βh)` with `0 ≤ h ≤ 2` and `β = κπ²/4`. The vendor's one-link Dobrushin comparison (total variation) uses only these bounds on
`h`, so it carries over. It needs `18 β < 1`, that is `κ < 0.0225`.
- With Track C's gauge fixing (`12 tanh β < 1`, class functions only) it would give `κ < 0.0339` [paper]. Not done.
- Tracks D to BK reach `β = 0.55` because the Wilson energy is linear in each link. A width bounds `(log f)''` from one side only, so they do not extend.
- **Track MM would not raise `1/50`** [read]: it has the same bilinear energy. Only its variance bound `var_unif` is free of it. To
  use D to MM one must first show that the late weights are close to Wilson weights.

## What this removes from `RT.md`

- **The last steps.** The flow no longer runs down to `5·10⁻⁹`. At `M = 5`, `β ≈ 4`, `L₀ = 8` there are 166 steps, and `stop` is 39 or 40 [computed].
  For `M = 2` it is 26 of 75, for `M = 10` 62 of 317. The target width reaches `1/50` only at step 56; the weight is ahead of it because the cap `ζ ≤ 8` binds.
- **`δ > 0`: not removed.** RT's argument needs `u_(n+1) < u_n²` at a step that is asked for. With the cap, `u' ≈ (8u)⁴`, so this happens for `u < 1/64`,
  width below about `1/16` [paper]. The last source width lies between `0.034` and `0.13`, depending on `β`, and the bad case occurs in 5 of 15 runs [computed].
  A gap up to width about `1/16` in place of `1/50` would remove this reason for `δ > 0`, to leading order [guess].
- **`M` at the crossover: unchanged.** The larger box `L₁ = 1024` may hide RT's step at `κ ≈ 2.25`, but `TunedStep` already allowed any `L₀`.

## Next lemma

A gap for class functions up to width `1/16`: Track C's gauge fixing gets to `0.034`, so a Lipschitz comparison that uses the shape of the late weights is needed.

Checks: `scripts/audit TrackES` and the axiom prints of `TunedAbove.lean`. Credit: the proofs in `Gibbs.lean` are adapted from `Dob*` (vendor, MIT, José Cláudio da Silva Junior).
