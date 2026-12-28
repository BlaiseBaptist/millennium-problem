# Track LN: the step inequality in the O(N) spin model at N = ∞, two dimensions

Status: **true, without slack, for boxes from `L = 2` on, at every coupling and every step tested. Proved in infinite volume and in the
continuum limit** (paper, with the core in Lean and one interval check). On finite lattices it is reduced to one inequality in two
variables, which is computed, not proved. This says nothing about the mass gap of Yang-Mills theory.

Files: `YangMills/TrackLN/Cone.lean`; `num/ln.rs` (criteria in its header), `num/cert.rs`, output `num/results.txt`. All per component `N`.

## The model solved

- [paper] `log Z / N = max [Σ_b u(G_b) + ½ log det G]` over covariances `G ≥ 0` with `diag G = 1`. If `u` is concave the maximum is unique, so there is **no first-order jump**.
- [paper] Step (square, convolve twice): `u'(z) = max_t [4u(t) + ½ log(1 - 2t²/(1+z))]`. It closes on no finite family of `u`. But with
  `t` the bond expectation and `q = 1/u'(t)`, it moves the curve of `u` **pointwise by a polynomial map**: `Φ(t, q) = (2t² + tq/2 - 1, tq + q²/4)`.
- [paper] On a square torus the saddle lies on the curve `t = 1 + μ/4 - q/4`, `q = 1/I(μ)`, with `I` the lattice Green function at mass² `μ`.
  The half torus has two bond expectations and two couplings; the code solves for both.

## Results of the computation

| Question | Answer [computed] |
|---|---|
| Plain step, 1,483 cases, `κ` = 0.2 to 4, `L` = 1 to 32 | no violation |
| `L = 1` (width 1 against 2), `κ = 40` | **violated** from `n = 2` on, by about `2·10⁻⁵`. Never seen for `L ≥ 2` |
| Slack `s`, in log length (`D(f_n, 2L e^(-s)) = D(f_(n+1), L)`) | at least 0.167 for `L = 3` to `32`, 0.156 for `L = 2`, 0.003 for `L = 1` |
| Slack in the mass, `log(2m_n/m_(n+1))`, `κ = 2.5` | 0.177 at width 2, 0.185 at 0.85, 0.27 at 0.12. Weak-coupling limit `log 2 - π/6 = 0.1696` |
| Where tightest | **at weak coupling. The crossover helps.** At very strong coupling the slack in length falls like `1/m`, but `D` is zero there |
| Margin cut to 0.02, as for SU(2) (power `2 - 0.0475/κ`) | holds down to width 0.1. Slack in the mass 0.023, rising to 0.037 at width 0.85; in `D` at least 0.034 |

So a small one-loop margin alone does not cause a failure in the crossover. The 7 to 8 percent failure of SU(2) near width 2.25 has another cause.

**Controls.** 1D: equality to all printed digits. 3D: **my criterion was wrong.** I had asked that plain Migdal-Kadanoff violate the step at the critical
point `κ = 0.2527`. It does not: its power is 4, and the flow runs to weak coupling there (already at `κ = 0.12`). What fails is the end point, not the step.
With power 3 the step is violated at `L = 8` from `n = 2` on; that flow still goes to weak coupling, too slowly. Nonlinear `u = κ((1+t)/2)^p`: three saddles for `p = 8, 16`, one for `p ≤ 4`. Such `u` are convex, outside the cone below.

## The proof

1. **Cone** [Lean, `cone_step`, `orbit_mono`]. Along every iterate of the Wilson weight `0 ≤ dq/dt ≤ q/(3t)`. So `u_n` stays concave, and its nonlinearity is
   bounded at every scale by the constant `1/3`, which weak coupling attains. No loss accumulates.
2. **All `n` at once** [Lean, `step_of_extreme`]. Hence `m(f_(n+1)) ≤ 2 m(f_n)` follows from one inequality `Extreme` in the single variable `μ`.
3. **`Extreme` holds.** `μ ≥ 5`: `extreme_strong` [Lean], from `1/(4+μ) < I < 1/μ` and two terms of a series. `μ ≤ 10⁻¹⁵`: `extreme_weak` [Lean], from
   `I(μ) - I(4μ+μ²) ≥ 0.11` (true value `log 2/(2π) = 0.1103`, from the standard logarithm of the elliptic integral [paper]) against a cost of `1/12` (`margin`). Between:
   200,000 interval cells, no failure [computed, `cert.rs`; the rounding is outside Lean].
4. **Continuum limit** [paper]. `D = F(mL)`, with `F(e^τ) = 4 [min_y (g(y) - yτ/4π + p_half(y)) - min_y (g(y) - yτ/4π + p_full(y))]`, `g = y(log y - 1)/8π`, `p` the sums over images. Then
   `F' = -(y_half - y_full)/π < 0`, because the half torus has more images and each falls with `y`. With 2 and 3 this is the step inequality for `D`.
5. **Finite lattice** [paper, then computed]. Concavity gives upper bounds by tangents, the maximum gives lower bounds by trial states. So for all `n`
   `D(f_n, 2L) ≤ D_Wilson(κ, 2L)` and `D(f_(n+1), L) ≥ D_Wilson(κ', L) - loss`, with `κ'` and the loss explicit from the cone. The remaining inequality `W(κ, L)` holds
   on the whole grid, `κ = 0.003` to `307`, `L = 2` to `8` and doublings to `512`. That the bound increases in `κ'` is also only computed. For `L = 1` the bound is too weak.

The cone allows a worse curve than the orbit: its slack in the mass falls to 0.143 near `m = 0.2` (for `m < 1`), a loss of 0.027 [computed]. **That is more than the whole SU(2) margin (0.0202).** With such a margin this proof would need a sharper cone.

## Question 4

- `D` falls with `L` at fixed coupling: proved in the continuum limit [paper]; on the lattice no rise for `L = 1` to `64`, `κ = 0.2` to `6` [computed].
- Log-concave in `log L`: holds at every point of the scaling function tested, `mL` = 0.002 to 6 [computed]. On the lattice it fails at `L = 1` to `8`, ratio up to 1.043.
- Concave in `log L`: only up to `mL ≈ 2` (`F ≈ 0.3`); false beyond.

## What is structural, what is a number, and SU(2)

| Input | Kind | Counterpart for SU(2) in 4D |
|---|---|---|
| Concavity and the cone | structure of the step, constant `1/3` | plausible: Tracks SF and F bound the curvature of `-log f`. Not known in this form at width of order one |
| `1/12 < log 2/(2π)` | number | yes, but `0.25 < 0.2575` |
| `F' < 0` | structure (images) | open |
| `I(μ)` against `I(4μ+μ²)` at all `μ` | number, explicit function | none |
| **Reduction to one coupling** | `N = ∞` | **none** |

**The one input SU(2) lacks is the reduction to one coupling.** At `N = ∞` a bond does not fluctuate. So `f_n` can be replaced by the Wilson weight that touches it, with an error that vanishes in the *total* free energy,
and the length is then a known function of one number. For SU(2) the same replacement costs an amount per plaquette, of order `L⁴`, while `D` is of order one. The multiscale lemma of WC.md asks for this at weak coupling; at width 1 to 3 nothing is known.

**Kill tests.** Nonlinear actions: step 1 fails (`u` convex). Massless theories (3D): the flow does not reach strong coupling, or a forced flow breaks step 3, since the Green function no longer loses a fixed amount per
doubling. The gauge kill tests (U(1), ℤ₂, 5D, adjoint Higgs, conformal window) do not apply to a spin model at `N = ∞`; the argument stops for all of them at the reduction.

## Not done

A proof of `W`; the exchange of `N → ∞` with large volume; `1/N` corrections, which would show whether the slack shrinks towards small `N`. At one loop it does not: 0.1696 for every `N ≥ 3` [paper].
