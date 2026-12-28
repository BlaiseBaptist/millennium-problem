# Track LB: the step inequality with a bounded loss, and which scale factor to aim at

**The mass gap is not proved.** All theorems below assume the published existence theorem and at least one open inequality.
"Lean" marks what is proved; the rest is argument on paper or numerical evidence.

Files: `StepLoss.lean`, `StepLossTuned.lean`; `third_party/ym-decimation/YangMills/TrackLB/Margin.lean` (identical to `YangMills/TrackLB/Margin.lean`
of the lattice project) and `TrackOS/Loss.lean` there (an excerpt of `TrackOS/{Stop,Boxes,Loss}.lean`). Checksums: `SHA256SUMS-LB`.

## Two open hypotheses, any scale factor (Lean)

`su2_massGapStrong_of_stepLoss` gives `YangMillsMassGapStrongFor SU2` from

| Hypothesis | Says | Status |
|---|---|---|
| `published : UpstreamFullExistence` | the published existence theorem | built and accepted by Lean's kernel, see `translation/README.md` |
| `step : StepLoss b δ L₀ A J` | at large `β`, step `n` of the decimation lowers the box value at most as much as enlarging the box by `b^(1 + k n)`, `Σ k n ≤ J` | **open**, infrared |
| `compare` | for each published family there is `σ` with `A log b < (1 + σ) scaleRate` and `CarriesUpTo σ 0.05` | **open**, ultraviolet |

with `b ≥ 2`, `L₀ ≥ 2`, `A > 1 / c0 b`, `δ ≤ 0.058`. `J` is arbitrary and does not enter `σ`: the box grows by the constant `b^J`.

`su2_massGapStrong_of_stepLossAlong` and `su2_massGapStrong_of_stepLoss_family` assume less:
- the inequality only at the couplings of the family (`StepLossAlong`, **open**), with constants that may depend on the family;
- total losses up to `η β` instead of `J`. The price is `A + η` in place of `A` in the condition on `σ`;
- `Transfers σ` (**open**) in place of `CarriesUpTo`. Given the boxes it is equivalent to the seed.

`Transfers` is weaker than `CarriesUpTo`, but it is what is missing under another name. `CarriesUpTo` is the form to aim at.

## One open hypothesis: the tuned scheme (Lean)

`su2_massGapStrong_of_tunedLossAlong` needs only `published` and `TunedLossAlong k₀ k₁ M δ L₀ J` (**open**), for some constants per family;
`su2_massGapStrong_of_tunedLoss_family` needs both for one family. The box grows by `2^J`, so its physical size stays bounded and no comparison is needed.
`tunedLossAlong_of_tunedStepAlong`: the form without loss implies it. So it is the weakest single-inequality form here.

How much is gained: less than for the plain step. The slack `M` of the tuned schedule already makes the margin at `κ` of order one as large as we
like. The loss adds failures at places the schedule does not foresee. It does not help with the hard part of the tuned form, the
two-loop accuracy at every step in the bulk.

## What a loss can and cannot absorb

A loss is a whole factor `b` at one step. It absorbs a failure of any size below `log b` at a **bounded number** of steps, such as the crossover. It does not
absorb a small failure at every step, however small. So for `StepLoss` the one-loop margin must still be positive as `κ → ∞`.

## The table

Lean, for `b = 2, 3, 4, 5, 6, 8`: `sigmaMin_two` to `sigmaMin_eight`. Also Lean: `relMargin_two`, `relMargin_three`. The other margins follow by `sigmaMin_eq`; the
drops and the slack are arithmetic.

| b | drop `(1 - b⁻²)/3` | true drop `11 log b/(3π²)` | margin | least `A` | least `σ` | least `α` (`4σ`) | slack per step in `log a` |
|---|---|---|---|---|---|---|---|
| 2 | 0.2500 | 0.2575 | 2.9% | 4 | 0.0301 | 0.12 | 0.020 |
| 3 | 0.2963 | 0.4081 | 27.4% | 3.375 | 0.3775 | 1.51 | 0.301 |
| 4 | 0.3125 | 0.5150 | 39.3% | 3.2 | 0.648 | 2.59 | 0.545 |
| 5 | 0.3200 | 0.5979 | 46.5% | 3.125 | 0.8685 | 3.47 | 0.748 |
| 6 | 0.3241 | 0.6657 | 51.3% | 3.086 | 1.054 | 4.22 | 0.919 |
| 8 | 0.3281 | 0.7725 | 57.5% | 3.048 | 1.354 | 5.42 | 1.196 |

All bounds are strict: `A`, `σ`, `α` must exceed the entry. That the two drops are the right expansions is a paper argument (`docs/tracks/OS.md`). `α` is the order of the lattice error if it
has the form `R⁴ D^(-α)`; `CarriesUpTo` itself has no `α`.

- `c0_lt_true` (Lean): the margin is positive for every `b ≥ 2`.
- `exists_rate_iff` (Lean): a rate `A > 1 / c0 b` with `A log b < (1 + σ) scaleRate` exists exactly when `σ > sigmaMin b`.
- `half_lt_sigmaMin` (Lean): for every `b ≥ 4`, `σ > 1/2`, so `α > 2`. Lattice errors of order `a²` are then not enough against `R⁴`.
- **`b` is not the real parameter.** `sigmaMin_eq` (Lean): `σ = m/(1 - m)`, `m` the relative margin, the same formula for all `b`. `α < 2` means `m < 1/3`. A
  tuned doubling that is run slower than the true rate would reach any `m` in between; that variant is not worked out here.

**Next order (numerics, Track OS's `orbit.rs` with `p = b²` and `b²` convolutions, from `β = 16`; the changed program is not kept).** The drop is `c0 b + x/κ` with
`x = 0.016, 0.0096, 0.0059, 0.0040, 0.0028, 0.0016` for `b = 2, 3, 4, 5, 6, 8`. The true coefficient is `0.157 · (true drop)`: 0.040 at `b = 2`, 0.064 at `b = 3`. So the `1/κ`
term helps for every `b`.

## Recommendation: `b = 3`

Target: `StepLoss 3 δ L₀ 3.38 J` for some `J`, some `L₀ ≥ 2` and `δ ≤ 0.058`, with `CarriesUpTo 0.38 0.05`: `su2_massGapStrong_of_stepLoss_three`. Both are **open**.

- `b ≥ 4` is out unless lattice errors are better than `a²` or grow slower than `R⁴`.
- Between 2 and 3 it is a trade. `b = 2` asks for a coupling known to 3% at every scale, `b = 3` to 27%. The infrared inequality is the part with no known
  method, so the room should go there.
- In the crossover `b = 3` probably needs no loss. At `b = 2` Track OS measured an excess of up to 0.08 at `κ = 2.25`: `log a` rises by about `0.77` over a drop of `0.257`. The same
  slope over the drop `0.300` of `b = 3` gives about `0.90`, against `log 3 = 1.099`. This is an extrapolation, not a measurement. `J` is then insurance.
- **The price is real.** The comparison must hold up to `R = D^0.38` instead of `D^0.033`. If it is proved by adding errors per block, `α > 1.52` is needed, close to the best
  possible 2. Track TS found one bound of type `L^(-2/5)` in the published construction. That would do for `b = 2` and not for `b = 3`.
- **Fallback: `b = 2` with a loss**, `su2_massGapStrong_of_stepLoss_two` (`A = 4.01`, `σ = 0.033`). It is the better choice if only a small `α` can be proved. As a statement it is
  about as believable: the loss absorbs the measured failure.

## Where the recommended form could still fail

1. **Crossover, `κ` between 1 and 3.** It fails without loss if `log a` rises by more than `1.099` in one step. With `J` it fails only if the number of bad steps grows with `β`. The late orbit
   is one curve in `κ`, so that is not expected.
2. **Weak coupling.** A failure at every step needs an error of 27% in the ratio of the one-loop coefficients. The controls of Track OS apply: U(1) and 5D may satisfy the inequality, so it carries
   no confinement by itself there.
3. **Small boxes.** `L₀ = 1` fails at leading order: the constant rises from 16.99 at side 1 to 19.32 at side 3 (`Referee.md`, A2). A bounded loss repairs only boundedly many of these
   steps. From side 2 on it falls: 23.00 at 2 to 13.46 at 6, 19.32 at 3 to 12.60 at 9, 13.46 at 6 to 12.19 at 18 (same formula, recomputed).
4. **The defect against the length.** Items 1 and 2 use one length per weight. The defect at sides of a few lattice units also sees lattice errors, of order `1/L²`. They help in the cases computed.
5. **The comparison.** `CarriesUpTo 0.38` could be false for a published family whose couplings are not calibrated. Its proof could fail because the errors are `a²` times a large power of `log`, or grow faster than `R⁴`.

**The measurement.** On the `b = 3` orbit, compare `f_n` on `(3N)⁴` with `f_(n+1)` on `N⁴` by the gradient-flow coupling at `√(8t) = 0.3 · side`, and extract `s₃ = log(a_(n+1)/(3 a_n))`.
- The inequality needs `s₃ < 0`. One loop gives `-0.30`; the extrapolation above gives about `-0.2` at `κ = 2.2`.
- Take every step with `κ` between 1.3 and 3.5, about seven steps, at `3N = 24` and `36`, with both definitions of the energy. An error of 0.05 decides it. At `b = 2` an error of 0.01 is needed.
- `s₃ > 0` at one or two steps would mean `J > 0`. `s₃` near 0 at the weak end of the range would count against the form.
- Track OS has one point: `15⁴` against `5⁴` at `c = 0.4` gives 15.6(4) against 11.50(4), the right sign, with large lattice errors at `N = 5`.
- Then the defect itself, `L = 6` against 2 and `L = 12` against 4, at the worst step.

## Limits

- No case of any of the open inequalities is proved here. There are no new Monte Carlo data.
- `StepLoss` contains the infrared problem, like `OneStep`: it gives passing boxes at every fine spacing (`lossyBoxes_of_stepLossAlong`).
- `StepLoss` at one `b` is not known to imply it at another: the weights differ.

## Credit

`StepLoss` and the telescoping with losses: Track OS. Flow at every `b`: Track SF. Comparison forms: `Decimation.lean`. Tuned step: Tracks TD and TA. Side 1: the referee report.
