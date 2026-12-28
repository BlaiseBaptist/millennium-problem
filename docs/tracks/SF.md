# Track SF: the sharp decimation flow

Status: **`SharpFlow A ε L₀` is proved for every `A > 4`, every `ε > 0` and every box `L₀`.** `4` is the one-loop
value, so the rate is optimal on paper. This concerns weights on one copy of SU(2). It says nothing about the real 4D
theory without `OneStep`, which is open.

Files, in import order: `YangMills/TrackSF/{Spread,Step,Flow}.lean`. No unproved input. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

## The optimal rate, on paper

Heat kernel on `S³`, wrapping terms dropped: `K_t(θ) ∝ (θ/sin θ) exp(-θ²/2t)`, so `log K_t = -θ²/2t + θ²/6 + O(θ⁴)`.
One step at `d = 4` with scale factor `b` (`ζ = b²`):

1. Power: `K_t^ζ = (θ/sin θ)^(ζ-1) · (θ/sin θ) exp(-ζθ²/2t)`. The extra factor is `exp((ζ-1)θ²/6)`, so `1/t → ζ/t - (ζ-1)/3`.
2. `b²` convolutions: `t → b² t`.

Together `1/t → 1/t - c0`, `c0 = (1 - 1/b²)/3`, with corrections `O(t)`. At `b = 2`, `c0 = 1/4` and the best `A` is
`1/c0 = 4 < 5.8`. The route survives.

Numerics (Track ME's `mk_step`, rerun): drop per step 0.2503 at `β = 64`; steps to `sup |f - 1| < 1/20` are 30.2, 62.1,
126.0, 253.7 at `β = 8, 16, 32, 64`.

Not proved: that `SharpFlow` fails for `A < 4`. This is only the paper computation and the numerics.

## Where Track BE lost the factor 27

| Loss | Factor | Now |
|---|---|---|
| `spread`: mean of `abs(x₁₀)²` at least `3/(20(2+K))`; the Gaussian value is `2/K` | 13.3 | `2/(K+8)` |
| Curvature gain used in the last of the `b²-1` convolutions only | 2 | used in all |

The angle lemma `refined_group` (gain `abs(x₁₀)²/3`) and the Jensen argument were already sharp to leading order.

## Proved

| Statement | Where |
|---|---|
| `cramer_rao`: `w > 0` continuous, second differences of `log w` at least `-K s²`: `∫ w abs(x₁₀)² ≥ 2/(K+8) ∫ w` | `Spread.lean` |
| `conv_gain_sharp`: convolution of class functions gains the factor `1 - 2/(3(κ₁+κ₂+8))` | `Step.lean` |
| `convPow_sharp`: `m ≤ N` factors: constant `K/m - (1-1/m)/3 · K/(K+8+N/3)` | `Step.lean` |
| `mkStep_sharp`: one step, `ζ ≤ b²`: `κ → κ - c0 κ/(κ + h0)`, `h0 = 1/3 + 8/b²` | `Step.lean` |
| `su2_sharp_steps`: `d ≤ 4`, `b ≥ 2`, `β > 0`: `abs(log f_n) ≤ ε` for `n ≥ (β + h0 log(βπ²/ε))/c0`, `n ≥ 1` | `Flow.lean` |
| `su2_sharp_steps_two`: at `b = 2`: `n ≥ 4β + (28/3) log(βπ²/ε)` | `Flow.lean` |
| `sharpFlow`: `4 < A → 0 < ε → SharpFlow A ε L₀` | `Flow.lean` |
| `su2ScalingSeed_of_oneStep_sharp`: T3 from `OneStep δ L₀ A` and `TwoSpacing C α b K`, `A > 4`, `A log 2 < (1+α/4) c₀` | `Flow.lean` |
| `rate_admissible`: `A = 4.1` satisfies this for `α ≥ 1/4` | `Flow.lean` |
| `u1_not_linear`: U(1), every `A`, `M`: at large `β`, `abs(log f_n) ≥ M` somewhere at every `n ≤ Aβ` | `Flow.lean` |

There is no separate crossover argument: the same inequality holds at every `κ > 0`, and `κ + h0 log κ` falls by at
least `c0` per step from weak to strong coupling. The scale is `2^n ≤ C β^(6.5) exp(4 log 2 · β)`.

Proof of `cramer_rao`. For `ψ = Re(x₁₀ x̄₀₀)` the derivative along `rot` is `1 - 2 abs(x₁₀)²`. Integration by parts and
Cauchy-Schwarz give `(∫ w (1 - 2 abs(x₁₀)²))² ≤ K ∫w ∫ w ψ²`. The imaginary part gives the same, and the two squares add
to at most `abs(x₁₀)²`. It is done with finite differences and a limit, since `w` is not assumed differentiable.

## Assumes

`su2ScalingSeed_of_oneStep_sharp`: `OneStep` and `TwoSpacing` (Track ME), both open. Everything else is unconditional.
With `A` near 4 the condition on `TwoSpacing` is `α > 0.1202`.

## Control: U(1)

`c0` is a product of two terms, and both vanish for U(1):
- the Hessian of `θ²/2` orthogonal to the torus is `θ cot θ ≈ 1 - θ²/3`; on the circle it is `1` in the only direction;
- the number of directions orthogonal to the torus is `2` in `cramer_rao`; for the circle it is `0`.

On paper the same steps then give `κ → κ` and `c0 = 0`. The weight has no factor `θ/sin θ`, and a Gaussian is a fixed
point up to `exp(-c/t)`. In Lean this is `u1_not_linear`, from Track BE's `u1_slow` (`b = 2`, `d = 4`).

## For other forms of `OneStep`

`su2_sharp_steps` holds for every `b ≥ 2` and `d ≤ 4`, and the bound also holds at every later step. For `d < 4` it is true
but not sharp, since `ζ < b²` is replaced by `b²`. For larger `b` the exponent `log b / c0` is larger: 3.71 at `b = 3`,
against 2.77 at `b = 2`.

## Next lemma

The converse: `coup f_n ≥ β - n/4 - C log β`. It would show that `A = 4` cannot be improved. No other track needs it.
The open problem is `OneStep`.

## Credit

The Jensen argument is Track F, the angle lemma and the structure of the step Track BE. Hierarchical flow: Ito,
Müller-Schiemann; their sharper results have not been compared with these, and we claim no novelty for the rate.
