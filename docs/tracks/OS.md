# Track OS: is one decimation step dominated by one doubling?

Status: **`OneStep` is open. At `L₀ = 8`, `δ = 0.02`, `A > 4` the numerics say it is false (indirect evidence, not a proof). At larger `L₀` it
survives, and T3 needs it at one `L₀` only.** It is true in every weak-coupling limit I could compute. It also holds, on paper, for U(1), so by
itself it carries no confinement.

Files, in import order: `YangMills/TrackOS/{Stop,Boxes,Loss}.lean`. Numerics: `num/{fixed_box,orbit,step}.rs`, `num/mismatch.py`, raw output `num/*.txt`.
`scripts/audit TrackOS`: 46 declarations, axioms only `propext`, `Classical.choice`, `Quot.sound`.

Notation: `f_n` the orbit, `κ_n` its inverse width (`1/T - 1/3` in heat-kernel units), `a_n` its lattice spacing, `c₀ = 3π²/11`.

## Proved (Lean)

| Statement | Where |
|---|---|
| `oneStep_enlarge`: `OneStep δ L₀ A` gives `OneStep δ (2^j L₀) A'` for `A' < A`. A larger `L₀` asks for less | `Boxes.lean:26` |
| `su2ScalingSeed_of_someBox`: T3 from `∃ L₀ ≥ 8, OneStep δ L₀ 4.1` and `TwoSpacing`, `α ≥ 1/4` | `Boxes.lean:35` |
| `oneStep_range`: the inequality holds, no hypothesis, for `n ≥ 4β + (28/3) log(βπ²(V+1)/δ)`, `V` the plaquette count of the larger box | `Boxes.lean:51` |
| `su2ScalingSeed_of_stepLoss`: T3 if finitely many steps lose further factors of `b`, total at most `J`, `J` independent of `β` | `Loss.lean:59` |
| `su2ScalingSeed_of_step_three`: T3 from the step inequality at scale factor 3, `α ≥ 1.6` | `Boxes.lean:108` |
| `su2ScalingSeed_of_stepTo`: any stopping step `N(β)`, with the box at that step as a separate input `Terminal` | `Stop.lean:86` |
| `margin_two`, `margin_three`: `1/4 < 11 log 2/(3π²)`, ratio above 0.97; at `b = 3` the ratio is below 3/4. Numbers only, not the expansions | `Stop.lean:130`, `:143` |

`oneStep_range` is strong coupling at a fixed box. Nothing is proved at weak coupling. The refutation is not proved in Lean.

## Weak coupling (paper, checked numerically)

**1. Fixed box, `β → ∞`.** The toron integral for SU(2) in 4D is marginal (`∫ d⁴θ/|θ|⁴`), so
`D_f(L) = (3/2) log κ + log log κ + C(L) + O(1/log κ)`, `C(L) = 2a(L × (2L)³) - a((2L)⁴)`, `a = (3/2) log V - 3 log det' Δ`.
One step has `κ_1/κ_0 → 1`, so only `C(2L) - C(L)` matters (`fixed_box`):

| L | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| `C(2L) - C(L)` | +6.006 | -6.959 | -3.275 | -0.535 | -0.119 | -0.029 |

About `-29.6/L²`. So the inequality fails at `L₀ = 1` and holds at fixed `m` for `L₀ ≥ 2`. Lattice errors help it. Track BH's Monte Carlo at `β = 4`
(growth 4.2 from 1 to 2, drop about 8 from 2 to 4) agrees with this.

**2. One-loop margin.** One step gives `κ → κ - 1/4`. True rate: `11 log 2/(3π²) = 0.2575`. The 3% is confirmed.

**3. First steps (change of shape).** With `-log f = κθ²/2 - qθ⁴`, one step sends `q → q/16`; the lattice one-loop coupling is `κ - 10q/κ` (it gives
3.07 for Λ(Manton)/Λ(Wilson)). Starting from Wilson (`q = β/24`) the drop at step `n` is exactly `1/4 - (15/64)·16^(-n)`: 0.0156, 0.2354, 0.2491, ...
In `log ξ` the first step costs 0.042 against `log 2 = 0.693`. **The shape change has the good sign**: it adds a slack of 0.67, almost one full doubling. No failure at
`n = 0, 1`.

**4. Next order.** Decimated drop `1/4 + (1/60)/κ` (`orbit`: coefficient 0.0166). True drop `0.2575 + 0.0403/κ`. So `log ξ` falls per step by
`0.6729 - 0.0605/κ`, against `0.6931`. **The `1/κ` term has the good sign**, and its sum over `4β` steps is `+0.24 log β`, added to `0.081 β` from one loop.
The terms `O(1/κ²)` sum to a finite amount near the end of the orbit. Perturbation theory does not fix it; the next section does, and it is bad.

## Crossover: where it fails

For `n ≥ 4` the orbit is one curve in `κ`, up to `16^(-n)`. So one orbit (`β = 8`) tests the later steps for all large `β`. `A > 4` forces the orbit through `κ ~ 2`.

In scaling `OneStep` says `a_(n+1) ≤ 2 a_n`, where the defect is decreasing in the physical size. `D` itself at `L = 16` cannot be measured (the free energy of
`32⁴` to 0.1). I measured `s = log(a_(n+1)/(2a_n))` by step scaling of the gradient-flow coupling, `f_n` on `(2N)⁴` against `f_(n+1)` on `N⁴`, at `√(8t) = cN`.
`s > 0` is against `OneStep`. `c = 0.3`, statistical errors, plaquette and clover definitions of the energy:

| n | κ_n | predicted (item 4) | 2N = 12 | 2N = 16 |
|---|---|---|---|---|
| 20 | 2.77 | -0.04 | | -0.011(15), +0.019(16) |
| 21 | 2.51 | -0.04 | -0.048(10), +0.001(11) | +0.006(15), +0.026(15) |
| 22 | 2.25 | -0.05 | 0.000(8), +0.028(9) | **+0.075(15), +0.081(15)** |
| 23 | 1.99 | -0.05 | **+0.036(7), +0.017(7)** | |

At `n = 22`, `c = 0.35` and `0.4` give +0.07 to +0.11. The two definitions differ by up to 0.08 at `2N = 12` and 0.04 at `2N = 16`: that is the size of the lattice error.
This is the known slow running of SU(2) near `β = 2.5`.

**Consequence at `L₀ = 8`.** `f_23` matches Wilson `β ≈ 2.49` on `12⁴`, so `a_23 √σ ≈ 0.19` (literature value at 2.5, from memory) and `a_22 √σ ≈ 0.089`. The box `L = 16` at
`n = 22` has `L√σ ≈ 1.4`, and `D ≈ 6 exp(-(2(L√σ)² - π/6)) ≈ 0.2`. For `f_23` at `L = 8` the same formula gives about 0.1. Both are above `δ = 0.02`, in the wrong order.
This is a model estimate from a measured ratio, not a measurement of `D`.

**Larger `L₀`.** At `L₀ = 16` the step `n = 22` is hidden by `δ` (`D ~ 10⁻⁶`), and `n = 21` decides: undecided here. At `L₀ = 32`, `n = 20` decides: also within errors of 0.
Further out the predicted margin is good.

**Direct defects, `L = 2` against 4** (`D` set to 0 at the lower end of the integration):

| n | `D` of `f_n`, `L = 4` | `D` of `f_(n+1)`, `L = 2` |
|---|---|---|
| 20 | 8.9(22) | 16.81(18) |
| 22 | 9.5(9) | 15.54(16) |
| 23 | 8.7(10) | 13.34(12) |

The inequality holds, by lattice errors (item 1). `L = 4` against 8 was not done.

**Checks of the program.** Plaquette 0.6026(5) at `β = 2.3` (literature 0.6022). `D(2.2, L = 2) = 13.2(3)`; Track BD has 12.84(4). Flow step error 0.03%.

## Controls

| | `OneStep` | `SharpFlow` |
|---|---|---|
| U(1), 4D | **holds** at large `β` for `A < 10` (paper) | false (`TrackSF.u1_not_linear` for the weight) |
| SU(2), 5D | **holds** in the tests made | false: `κ` doubles per step |

- **U(1).** `D = (3/2) log κ + C(L)/3`. The decimated drop is about `e^(-14.8β)` after the first steps, while lattice errors help by `9.9/L²`, and `L ≤ 2^(Aβ) L₀`. The first steps raise
  `κ`, which also helps. Without the limit `n ≤ Aβ` it fails. Monte Carlo confirms only the slope: `dD/d log κ = 1.44(5)` at `L = 2`, 1.0(5) at `L = 4`. The value of `D` at `L = 4` was lost at
  the bulk transition (sharp peak, quadrature useless).
- **5D.** Fixed box, `β → ∞`: the difference is -27.1, -17.5, -2.4 at `L = 2, 4, 8`. Flow coupling, `c = 0.3`: 0.638(1) on `2N = 8` against 0.594 after decimation (`n = 1`), 0.3015(6) against 0.2893
  (`n = 2`). Lattice errors at `N = 4` are not controlled.

The expectation that `OneStep` fails for these controls (Tracks ME and OS brief) is wrong. The scheme is not refuted by that: the pair fails, through `SharpFlow`. But all the
separation of SU(2) from U(1) sits in `SharpFlow`, which is proved, and in the part of the SU(2) orbit at `κ ~ 1` to 3, which the U(1) orbit never reaches at `n ≤ Aβ`. A proof of
`OneStep` at weak coupling only would prove nothing about confinement.

## Corrected forms, weakest first

1. `StepLoss 2 δ L₀ 4.1 J` for some `J`: absorbs the crossover. One extra doubling at one step is far more than the measured excess of 7% per step. Open, not contradicted.
2. `OneStep δ L₀ 4.1` for some large `L₀`. Open.
3. Scale factor 3: decimated drop 0.296 against 0.408 true. Test in the crossover, `f_19` on `15⁴` against `f_20` on `5⁴`, `c = 0.4`: 15.6(4) against 11.50(4), so it holds with room (lattice errors at `N = 5` are
   large and help). Price: `α ≥ 1.6` in `TwoSpacing`.

## The step that uses SU(2) and dimension 4

`(1 - 1/b²)/3 < 11 log b/(3π²)`. The left side is the curvature of `S³` and needs `ζ = b²`, which is `d = 4`; the right side is the one-loop coefficient. Both vanish for U(1). A proof needs the right
side for the real theory with an error below 3%, on boxes up to `2^(Aβ)`, and then a separate argument at `κ ~ 2`. I have neither.

## Next

- `s` at `n = 21` and 20 with `2N = 24, 32` (`step gf 4 8 21 24 ...` against `step gf 4 8 22 12 ...`), error 0.01. It decides `L₀ = 16`.
- Track TD's tuned step runs at the true perturbative rate, so it has less room than `b = 2` here. Its slack at `κ ~ 2` should be compared with the 7% above.

## Credit

Decimation: Migdal, Kadanoff. Torons: Coste, González-Arroyo, Jurkiewicz, Korthals Altes. Gradient flow: Lüscher. Flow bound: Track SF. The bounded-loss form was asked for by the coordinator.
