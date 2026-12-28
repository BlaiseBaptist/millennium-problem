# Track BD: the scale bound, and D(β, L) against D(β, 2L)

## Test criterion for step scaling (recorded 2026-12-28 00:41, before any D(β, L) was computed)

What had been seen by then: the notes of Track Z (`∂_β D` for SU(2) at `L → 2L` = 1 → 2, 2 → 4,
200 or fewer independent sweeps per point), and our own `∂_β D(β, 2)` at 19 couplings plus one point
at `L = 3`. No integrated `D` and no pair `(D(β, L), D(β, 2L))` from this code.

Pairs: `(2, 4)`, `(3, 6)`, `(4, 8)`. The last two decide; `(2, 4)` is reported only.
Window: `0.058 ≤ D(β, L) ≤ U`, with `U = 3` fixed as the primary choice, and `U = 10` reported too.
`Δ = D(β, L) − D(β, 2L)`, `σ` its statistical error (the errors along one curve are correlated in β).

- **Against step scaling for SU(2)**: `Δ ≤ −3σ` at some β in the window for both `(3, 6)` and
  `(4, 8)`, still there after a second seed with more statistics.
- **Warning**: the same for one of the two pairs only, or `Δ/D(β, L)` falling towards 0 at fixed
  `D(β, L)` from `(3, 6)` to `(4, 8)` by more than 3σ. Reported as unfavourable.
- **Consistent with it**: `Δ ≥ 3σ` at every measured β in the window for both pairs. This is not
  evidence about `L ≥ 256`.
- **Inconclusive**: anything else, including errors too large to separate `Δ` from 0.

The method must also detect failures where they are expected: ℤ₂ near β = 0.44, where `D → log 8`
at every `L` above the transition, and U(1) near β = 1.01. If it does not, an SU(2) pass means little.
Every pair measured is reported.

Validation required first: exact ℤ₂ on `2⁴` (`num/exact_z2.rs`); ℤ₂ `D(β, L) → 3 log 2` for large β after integrating
through the transition; small-β character expansion; agreement with the independent scalar code.

Changes after the criterion was recorded: Blaise asked to skip the U(1) runs, so the U(1) control was
not made. The run lengths and β grids were cut to finish sooner; pairs, window and thresholds were not.

## Monte Carlo result for SU(2): inconclusive under the criterion (evidence only)

**No violation at 3σ in any pair, and no pass either.** D drops clearly where `D(β, L)` is large. In the
lower part of the window the two deciding pairs have errors too large to tell.

- `(2, 4)`: `Δ > 0` at every β, by more than 5σ.
- `(3, 6)`: `Δ` is 2.99σ at `D(β, 3) ≈ 2.7` and more than 6σ above. Below that `Δ` is within 1σ of 0.
- `(4, 8)`: `Δ > 3σ` only at `D(β, 4) ≈ 6.3`. **Unfavourable central values**: `Δ < 0` at all
  five couplings up to β = 2.25, at worst −1.2σ. These points share the same accumulated noise, so they are
  about one fluctuation, not five. No second seed was run for this pair.
- The errors along one curve are correlated, because D is an integral over β. The noise comes mostly
  from couplings where `∂_β D` is compatible with 0. Reaching σ ≈ 0.1 for `D(β, 8)` needs more than
  100 times the statistics.

These sizes are far below `L = 256`, and nothing here is evidence about that range.

**(2, 4)**

| β | D(β, 2) | D(β, 4) | Δ | Δ/σ |
|---|---|---|---|---|
| 1.50 | 0.165 ± 0.025 | 0.000 ± 0.000 | 0.164 ± 0.025 | 6.5 |
| 1.60 | 0.282 ± 0.027 | -0.023 ± 0.045 | 0.305 ± 0.053 | 5.8 |
| 1.70 | 0.514 ± 0.029 | -0.033 ± 0.083 | 0.547 ± 0.088 | 6.2 |
| 1.80 | 1.074 ± 0.031 | -0.038 ± 0.114 | 1.112 ± 0.118 | 9.4 |
| 1.90 | 2.545 ± 0.034 | -0.007 ± 0.144 | 2.552 ± 0.148 | 17.3 |
| 1.95 | 3.836 ± 0.035 | 0.004 ± 0.157 | 3.832 ± 0.161 | 23.8 |
| 2.00 | 5.519 ± 0.037 | -0.002 ± 0.166 | 5.521 ± 0.170 | 32.5 |
| 2.05 | 7.463 ± 0.038 | 0.018 ± 0.174 | 7.445 ± 0.178 | 41.8 |
| 2.10 | 9.475 ± 0.039 | 0.082 ± 0.184 | 9.393 ± 0.189 | 49.8 |
| 2.15 | 11.331 ± 0.041 | 0.153 ± 0.196 | 11.179 ± 0.200 | 55.9 |
| 2.20 | 12.840 ± 0.042 | 0.233 ± 0.206 | 12.607 ± 0.210 | 60.1 |
| 2.25 | 13.921 ± 0.043 | 0.607 ± 0.219 | 13.315 ± 0.223 | 59.7 |
| 2.30 | 14.636 ± 0.044 | 1.830 ± 0.228 | 12.806 ± 0.232 | 55.2 |
| 2.40 | 15.502 ± 0.047 | 6.296 ± 0.239 | 9.206 ± 0.243 | 37.8 |
| 2.50 | 16.020 ± 0.049 | 8.883 ± 0.251 | 7.136 ± 0.255 | 27.9 |

**(3, 6)**

| β | D(β, 3) | D(β, 6) | Δ | Δ/σ |
|---|---|---|---|---|
| 1.80 | 0.059 ± 0.068 | 0.000 ± 0.000 | 0.059 ± 0.068 | 0.9 |
| 1.90 | 0.098 ± 0.075 | 0.097 ± 0.220 | 0.001 ± 0.232 | 0.0 |
| 2.00 | 0.156 ± 0.082 | 0.083 ± 0.390 | 0.073 ± 0.399 | 0.2 |
| 2.05 | 0.289 ± 0.086 | 0.294 ± 0.458 | -0.005 ± 0.466 | -0.0 |
| 2.10 | 0.561 ± 0.092 | 0.557 ± 0.492 | 0.005 ± 0.500 | 0.0 |
| 2.15 | 1.228 ± 0.097 | 0.787 ± 0.523 | 0.442 ± 0.532 | 0.8 |
| 2.20 | 2.723 ± 0.102 | 1.002 ± 0.567 | 1.721 ± 0.576 | 3.0 |
| 2.25 | 5.061 ± 0.108 | 1.073 ± 0.599 | 3.987 ± 0.609 | 6.5 |
| 2.30 | 7.527 ± 0.116 | 1.248 ± 0.630 | 6.279 ± 0.641 | 9.8 |
| 2.40 | 10.574 ± 0.127 | 2.824 ± 0.672 | 7.750 ± 0.684 | 11.3 |

**(4, 8)**

| β | D(β, 4) | D(β, 8) | Δ | Δ/σ |
|---|---|---|---|---|
| 2.00 | -0.002 ± 0.166 | 0.000 ± 0.000 | -0.002 ± 0.166 | -0.0 |
| 2.10 | 0.082 ± 0.184 | 0.818 ± 0.562 | -0.736 ± 0.591 | -1.2 |
| 2.15 | 0.153 ± 0.196 | 1.067 ± 0.790 | -0.915 ± 0.814 | -1.1 |
| 2.20 | 0.233 ± 0.206 | 0.887 ± 0.995 | -0.654 ± 1.016 | -0.6 |
| 2.25 | 0.607 ± 0.219 | 1.047 ± 1.094 | -0.441 ± 1.116 | -0.4 |
| 2.30 | 1.830 ± 0.228 | 1.168 ± 1.167 | 0.662 ± 1.189 | 0.6 |
| 2.35 | 4.030 ± 0.234 | 1.064 ± 1.253 | 2.965 ± 1.275 | 2.3 |
| 2.40 | 6.296 ± 0.239 | 1.296 ± 1.344 | 5.000 ± 1.365 | 3.7 |

Method: `D(β, L) = D(β₀) + ∫ 96 L⁴ (P_{(2L)⁴} − P_{L×(2L)³}) dβ`, trapezoid rule. `β₀` = 1.0, 1.2, 1.5,
1.8, 2.0 for `L` = 2, 3, 4, 6, 8. `D(β₀)` is the leading character expansion with a 50% error, below 0.006
in each case; the integral therefore starts at `β₀`, not at 0. Grid error: up to 0.1 for `L ≤ 4`, 0.3 for
`L = 6`, 0.5 for `L = 8`; it is not included in the errors above. Each measurement is one heat bath and
three overrelaxation sweeps. `L = 6` has a partial second seed at β = 2.25 and 2.3. The first long job was
stopped by a time limit and resumed; the partial curves printed in between were not used.

`∂_β D` peaks at 40.7 ± 0.2, 53.3 ± 0.9, 51.6 ± 0.9 for `L` = 2, 3, 4 (grid step 0.05). A first-order
transition would make this grow like `L⁴`.

**The log window bound.** Where `D` is near 0.05, `∂_β D` is about 0.2 (`L = 2`), and 0.4 ± 0.4 (`L = 3`),
0.5 ± 1.2 (`L = 4`), where D itself is not resolved from 0. The data do not contradict it and do not test it.

### Validation

| Check | Result |
|---|---|
| ℤ₂ on `2⁴`, exact 0.793293, 0.551885, 0.247388, 0.047466 at β = 0.2, 0.35, 0.42, 0.5 | 0.793310(29), 0.551796(54), 0.247594(87), 0.047477(33), second seed. β = 0.42 is 2.4σ high; the first seed is 0.7σ high there |
| ℤ₂, `D(β, 2)` integrated from 0 through the transition | 2.10 ± 0.15 at β = 0.6; exact limit 3 log 2 = 2.079 |
| Scalar code with other arithmetic and random numbers, SU(2) `L = 2` | `∂_β D` agrees, for example 37.11 ± 0.26 and 37.11 ± 0.24 at β = 2.0 |
| Leading character expansion, SU(2) `L = 2` | β = 1.2: expansion 0.12, measured 0.22 ± 0.09; β = 1.4: 0.29 and 0.61 ± 0.11, so higher orders matter there |

**Controls not achieved.** ℤ₂ at `L = 3` stuck in metastable states at β = 0.43 to 0.45, which leaves
`D(β, 3)` unresolved above the transition (4.1 ± 6.1). So the code has not been shown to detect a failure of
step scaling. That D tends to `log 8` at every `L` for ℤ₂ is known from Track E, not from these runs.

Files in `YangMills/TrackBD/num/`: `vec.rs` (production), `plaq.rs` (scalar check), `exact_z2.rs`,
`prod.sh`, `analyse.py`, data `pairs.csv`, `data_scalar.csv`, `validate_z2.csv`, output `results_*.txt`.


## Proved (Lean), for every `G : UGroup d` unless stated

Files `YangMills/TrackBD/{Insert,Spectral,Local,Window,Main,Sharp}.lean`. Axioms `propext`,
`Classical.choice`, `Quot.sound`. `scripts/audit TrackBD`: 134 declarations checked, no failure.

| Theorem | Statement |
|---|---|
| `abs_deriv_defect_le` (Local:180) | `β ≥ 0`, `L ≥ 2`, `defect β L ≤ 0.008` give `\|∂_β defect(β, 2L)\| ≤ 2·10⁶ L⁴ defect(β, L)^{3/2}` |
| `abs_deriv_le_of_seedUpTo` (Main:65) | `SeedUpTo G B`, `ε > 0`: for all large `L` and `β ∈ [0, B]`, `\|∂_β defect(β, 2L)\| ≤ ε · defect(β, L)` |
| `plaquetteBound_iff` (Main:123) | `PlaquetteBound G ↔ AllCouplings G` |
| `su2_plaquetteBound_iff` (Main:128) | `PlaquetteBound su2 ↔ SU2AllCouplings` |
| `su2_plaquetteBoundOn` (Main:132) | `PlaquetteBoundOn su2 B` for every `B < 1/(2√3)`; also at `B = 0.2886` |
| `IsCritical.summable_window` (Window:64) | at a critical coupling, a window bound `Γ > 0` on `[0, βc]` has `Σ_n 1/Γ(400ⁿ⁺¹ L) < ∞` for some `L ≥ 256` |
| `allCouplings_of_window` (Window:108) | a window bound with that sum divergent, on every `[0, B]`, gives the seed at every coupling |
| `su2AllCouplings_of_logPlaquetteWindow` (Main:156) | `LogPlaquetteWindow su2 → SU2AllCouplings` (conditional) |
| `logWindow_iff` (Main:174) | `LogWindowBound G ↔ AllCouplings G` |
| `meanAct_spectral` (Spectral:212) | mean action per time step at extent `t` is a ground-state number `q` up to `2·#plaquettes·(X(t−1) + X(t))` |
| `model_window` (Sharp:74) | the growth `(log L)^{1+1/σ}` is reached by a model with a transition |

### Verdict on `PlaquetteBound` for SU(2)

It is T2, neither weaker nor stronger. It cannot be refuted without refuting T2, and it is true
wherever the seed is known. The worries in the brief are settled:

- The factor `L` (even `L⁴`) does no harm: `defect(L)^{3/2}` against `defect(L)` leaves
  `defect(L)^{1/2}`, which is exponentially small on a seeded interval.
- No lower bound on the defect is needed, so none was looked for. The estimate bounds the
  derivative at `2L` by a power larger than 1 of the defect at `L`.
- `defect(2L)` on the right of `PlaquetteBound` is not needed on a seeded interval.

Proof of `abs_deriv_defect_le`. `∂_β defect(2L) = 4L (a(4L) − a(2L))`, `a(t)` the mean action per time
step on the slice `(4L)³`. In an eigenbasis `a(t) = Σ μ_i^{t−1} q_i / Σ μ_i^t` with `|q_i| ≤ C μ_0`,
because the kernel with the slab action inserted is dominated by `C` times the positive kernel,
`C = 12 (4L)³`. So both `a(t)` are within `2C X(2L−1)` of `q_0/μ_0`. The doubling machine bounds
`2F(L, (4L)³) − F(2L, (4L)³)` by `8.15 defect(L)`, which gives `X(L) ≤ 16.3 defect(L)` and
`X(2L−1) ≤ (16.3 defect(L))^{3/2}`.

### The corrected inequality

`WindowBoundOn G B Γ`: for `β ∈ [0, B]` and large `L`, **if** `0.037 ≤ defect(β, L) ≤ 0.058` **then**
`∂_β defect(β, L) ≤ Γ(L)`. `LogPlaquetteWindow G` is the case `Γ = C (1 + log L)` written as
`16 L⁴ plaqDiff ≤ C (1 + log L)`. It asks nothing where the defect is large or small, and only an
upper bound. Purity replaces Grönwall: a seed at `(β, L)` puts `defect(β, 400L)` below `0.037`, and the
coupling must then move by `0.02/Γ(400L)` before the defect there reaches `0.058`.

**Critical growth.** The condition is Osgood's, `Σ_n 1/Γ(400ⁿ L) = ∞`. `log L` and `log L · log log L`
pass, `(log L)^{1+ε}` does not. The model in `Sharp.lean` has `ξ = exp((βc − β)^{−σ})`, the purity
property, a transition, and window derivative at most `σ (log L)^{1+1/σ}`; so the exponent 1 of the
logarithm is sharp for any argument that uses only purity and a window bound. At a second-order point
`Γ ~ L^{1/ν}`, at a Kosterlitz–Thouless point `(log L)^{1+1/σ}`, at a first-order point `L⁴`.
With asymptotic freedom `Γ` is bounded (heuristic): `∂_β defect ≈ (L/ξ) |f'(L/ξ)| · 3π²/11`.

As a proposition it is again equivalent to T2 (`logWindow_iff`), since on a seeded interval the window
is empty at large `L`. The gain is in what has to be estimated, not in logical strength. For the same
reason its truth on `[0, 0.2886]` is vacuous; the content there is `abs_deriv_defect_le`.

## Assumes

`su2AllCouplings_of_logPlaquetteWindow` assumes `LogPlaquetteWindow su2`, which is not proved.
Everything else in the table is unconditional.

## The missing estimate

Known at a window point: `|∂_β defect(β, L)| ≤ 192 L⁴` (Track B). Needed: `C log L`. In spectral terms
(paper only) `∂_β defect(L) = 2L Σ_i (p_i(L) − p_i(2L)) (q_0/μ_0 − q_i/μ_i)` on the slice `(2L)³`, where
`p_i(t) = μ_i^t/Z(t)` and `q_0/μ_0 − q_i/μ_i = −∂_β (E_i − E_0)`, with sign conventions `μ = e^{−E}`. Domination
bounds each `q_i/μ_0` by the volume `L³`. What is needed is that the states carrying weight in the
window have `|∂_β (E_i − E_0)| ≤ C (log L)/L`: the response of an excitation energy to the coupling must
not see the volume. No SU(2)-specific input for this was found.

## Failed, or not done

- No extension of the seeded interval past Track D: every bound here starts from a seed.
- The mean action inside a window was bounded only by domination, which loses `L⁴`.

## Next lemma

In the window, bound `q_0/μ_0 − q_i/μ_i` by `C (log L)/L` for the low states, starting with the lowest
torelon and glueball states. A bound by any `Γ` with divergent `Σ 1/Γ(400ⁿ L)` would do.

## Credit

`partition_eq_cyclic`, the trace formula and the doubling steps copied in `slab_step`: José Cláudio da
Silva Junior (MIT).
