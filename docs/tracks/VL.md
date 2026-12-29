# Track VL: one loop along the whole valley of flat connections

**Superseded (Track VW).** The step inequality up to a power of `β` is now proved without `ValleyLaw`: `YangMills/TrackVW/Main.lean`.

Status: **step 1 is proved, with no hypothesis: twisted lattice determinants agree between a box and the box enlarged by any
`b`, up to `K₃ |φ|²/L²`, for all holonomies. The growth `K(β) = c log β` is NOT proved. It follows from `gap_two`, `gap_three` and one
named hypothesis, `ValleyLaw` (step 2, open).**

**Boxes up to a small power of `β` are still far below the correlation length `e^(const β)`. Nothing here touches the infrared part.**

Files: `YangMills/TrackVL/{Twist,Mode,Sum,Compare,Valley,Assemble,Weight}.lean`, about 1,900 lines; numerics `num/valley.rs`.
`scripts/audit TrackVL`: 315 declarations, axioms only `propext`, `Classical.choice`, `Quot.sound`.

Notation: holonomies `diag(e^(iθ_μ), e^(-iθ_μ))`; a charged component sees the twist `φ = 2θ`, `|φ_μ| ≤ π`. `Dt N φ` is the
determinant of the twisted Laplacian on the torus `N`; `rho N φ = N₀² Dt N φ / det' Δ₀`, so `rho ≈ φ₀² + Σ_j (N₀/N_j)² φ_j²` near 0.
The one-loop weight of a flat connection is `rho^(-2)`.

## Proved [Lean]

| Statement | Where |
|---|---|
| `det_tM`: the twisted Laplacian has determinant `Dt N φ` | `Twist.lean:152` |
| `PC_twist`: `Π_j (x + 2 - 2cos((2πj+φ)/T)) = PC T x + 4 sin²(φ/2)` | `Twist.lean:46` |
| `det_gauge`: the charged quadratic form, without the `V` links fixed by any gauge, has determinant `abs(det F)² Dt²`, `F` the Faddeev-Popov matrix. So the weight `Dt^(-2)` is exact on these boxes, in every gauge | `Weight.lean:264` |
| **`rho_compare`: `abs(log rho_(bN)(φ) - log rho_N(φ)) ≤ K₃ abs(φ)²/L²`**, all `b ≥ 1`, all sides in `[L, 2L]`, `L ≥ 4`, all `φ ≠ 0` | `Compare.lean:277` |
| `rho_ge`: `rho_N(φ) ≥ abs(φ)²/144` | `Valley.lean:69` |
| **`valley_compare`: `abs(∫ (rho_(bN)^(-2) - rho_N^(-2)) dφ) ≤ K₄/L²`** over all holonomies. Each integral alone diverges at 0 | `Valley.lean:225` |
| `step_power`: `ValleyLaw b L₀` and `Gap b L₀` give the step inequality for all `n, m ≤ c log β` | `Assemble.lean:115` |
| `step_power_two`, `step_power_three`: the same for `b = 2, 3`, every `L₀ ≥ 8`, with `ValleyLaw` as the only hypothesis | `Assemble.lean:251`, `:244` |

`K₃`, `K₄` do not depend on `b`, `L`, `φ`, but they are very bad (`K₃` about `2·10²⁰`, `K₄` about `2·10²⁸`; the measured value for `K₃` is about 3).

**The idea that makes step 1 short.** The sum over modes of the zero-point energies `T ω_κ` depends on the twist, and comparing it
between boxes would need Poisson summation. It never appears if the twists are switched off one at a time, each time with
the direction of that twist as the time direction:

`log Dt(φ) - log Dt(φ with φ_i = 0) = Σ_κ log(1 + 4 sin²(φ_i/2) / PC_(N_i)(x_κ))`.

The sum converges fast in `κ`. Old modes move by a relative `O(abs(κ)³/L²)`, new modes are negligible, and the zero mode moves by `O(abs(φ)²/L²)`.

## Numerics [computed]

Criteria fixed before the run: the extreme value of `L² g/abs(φ)²` and the integral `L² ∫ (rho_(bL)^(-2) - rho_L^(-2))` change by less than 25% from `L = 8` to `16`. Passed for `b = 2`; `b = 3` was run at `L = 4, 8` only.
`g = log rho_(bL) - log rho_L`; second and third columns: extreme value of `L² g/abs(φ)²` on a grid of holonomies.

| b, L | box `L × (2L)³` | box `(2L)⁴` | change of `D(bL) - D(L)` by the valley, times `L² log β` |
|---|---|---|---|
| 2, 4 | -4.27 | -0.083 | +26.2 |
| 2, 8 | -2.82 | -0.073 | +22.1 |
| 2, 16 | -2.52 | -0.071 | +20.8 |
| 3, 4 | -4.81 | -0.096 | +30.3 |
| 3, 8 | -3.29 | -0.086 | +26.0 |

- The size is the one claimed in WC.md, `O(1/(L² log β))`.
- **Worst holonomy**, relative to `abs(φ)²`: in the long box a twist in the short direction only, at the smallest grid value (`φ₀ = π/4`); in the cubic box all four twists equal, also `π/4`.
- **The sign is against us**: the valley raises `D(bL) - D(L)`. The main term is about `-30/L²` (`b = 2`), so it wins once `log β` is above about 1.

## The hypothesis (step 2, OPEN)

`ValleyLaw b L₀` (`Assemble.lean:79`). There are `a, c₀ > 0`, `C`, `p`, constants `l_i, t_i` and a function `u(β, n)` such that for large
`β`, all `n ≤ c₀ log β` and all `L = b^m L₀` with `L^p ≤ β^a`:

`D(f_n, L) = hS(L) + u(β,n) + 2 log(log β + l₁ + t₁ B₁(L)) - log(log β + l₂ + t₂ B₂(L))`, error at most `C L^p β^(-a)`,

and `abs(u(β,n) - u(β,n+1)) ≤ C β^(-a)`. `B_i(L)` is the valley integral of `rho^(-2)` for the two boxes, minus its value at `L₀`. On paper
`t₁ = 1/(4π²)`, `t₂ = 2/π²`; the Lean statement leaves them free. That the box enters through `B_i` with size `1/L²` is not assumed: it is `valley_compare`.

**Growth:** `c = min(c₀/2, a/(2(p+2) log b))`, from the proof. No values of `a`, `p`, `c₀` are proved.

## Plan for step 2, as lemmas [paper, none proved unless said]

Split the constant modes at `abs(φ) ~ β^(-1/8)` into a centre part and a valley part. Write `r = β^(-1/2+ε)`.

1. **V1, far.** If all commutators of the `h_μ` are at most `δ` and some `h_μ` is at distance `s` from the centre, the tuple is within `C δ/s` of a commuting one. With
   `global_link` and `global_comm` (WC, uniform in `h`), everything outside an `r L^p/s` neighbourhood of the flat connections weighs at most `exp(-β^ε)`.
2. **V2, coordinates.** Take the direction `i` with the largest `abs(φ_i)` and conjugate `h_i` into the torus (Weyl integration formula, density `∝ 4 sin²(φ_i/2)`). In the axial gauge with
   the closing link of direction `i` also fixed, `abs(det F)²` is the same factor. It cancels, and `Dt^(-2) dφ` remains by `det_gauge` [Lean].
3. **V3, local action.** Around every flat connection the action is the quadratic form up to `C L^p r³`, uniformly in `φ`. This is WC's `local_action` with a background.
4. **V4, Gaussian.** The charged form is at least `c L^(-p) abs(φ)²`, so cutting at `r L^p/abs(φ)` costs `exp(-β^ε)`. The neutral component is WC's `AN1_eq` [Lean].
5. **V5, matching.** WC's constant-mode integral `Jc(β, ρ)` equals `κ β^(-3) (log(β ρ⁴) + λ)` up to a relative `(β ρ⁴)^(-δ)`; WC proves only that it diverges. Also
   `rho = φ₀² + Σ (N₀/N_j)² φ_j² + O(abs(φ)⁴)`, uniformly in the box; the tools of `Sum.lean` should give it.
6. **V6, decimated weights.** For `n ≤ c₀ log β`, `f_n` is the Wilson weight at some `β_n = β - O(n)` up to a relative `β^(-a)`. WC's `weights_q` has `1/log β`, which is too weak here.

**Why I stopped here.** V1 to V5 redo WC's parts 5 to 14 and 26 to 30 with a non-trivial background, and V6 redoes `WeightsQ`. I guess 5,000 to 8,000 lines [guess]. I see no obstacle of principle.
V5 is the least routine: it needs a true asymptotic with a power error, on a region where neither the quartic nor the one-loop formula is exact.

## What this does not give

- `K(β) = c log β` without a hypothesis. WC's `log log β / 500` remains the best unconditional result.
- Any useful `β₀`: with the proved constants and the paper values of `t_i`, `log β` must exceed about `10²⁹`.
- Anything on boxes of side `β^(1/2)` or more, where the running of the coupling enters, or on confinement. The kill tests for infrared mechanisms do not apply to a weak-coupling statement.

## Next

V5 first: it is self-contained (an integral over `ℝ¹²` and the expansion of `rho` at 0) and decides the exponent `a`. Then V6, then V1 to V4.

## Credit

Torons and one loop around flat connections: González-Arroyo, Jurkiewicz, Korthals Altes, Coste, Lüscher (names from WC.md; no source opened here). The time product and all WC lemmas: Track WC.

## Addendum: first half of V5 [Lean]

`rho_expand` (`Expand.lean`): `log rho_N(φ)` differs from `log(φ₀² + Σ_j (N₀/N_j)² φ_j²)` by at most `K₅ |φ|²` for `0 < |φ|² ≤ 1/4`, with one constant for all boxes with sides in `[L, 2L]`, `L ≥ 4`. The integral over the constant modes (second half of V5) and V6 were not started. Stopped by the coordinator to free the slot.
