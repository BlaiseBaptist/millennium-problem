# Track HE: the strong-coupling end of the heat-kernel step

**The mass gap is not proved.** This is strong coupling. It says nothing about the crossover or the continuum. Labels: [Lean], [paper], [computed], [guess].

## Verdict

1. **The end of the heat-kernel chain moves from `t = 2.7` to `t* = 2`** [Lean], on boxes `L ≥ 4096` (Track HK: 1024). **The target 1.3 is not reached.**
2. **Track MM's comparison does not carry over.** The bound here is a one-link comparison (Track CA) with a nonlinear remainder.
3. **The same bound works for general weights up to width `1/8`** (Track CN: `1/14`) [Lean], also for `L ≥ 4096`.

`HeatStepTo`, `FirstStepTo` and `TunedStepAbove` stay **open**.

## Proved [Lean; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`]

Files in `YangMills/TrackHE/`, import order `Tilt, Near, Hk`, then `Main` and, separately, `Series, Width`.

| Theorem | Says |
|---|---|
| `hk_end2` (Hk:567) | `t ≥ 2`, `L ≥ 4096`: defect at most `10⁻³` |
| `hk_end2_small` (Hk:577) | for every `δ > 0` one box size serves all `t ≥ 2` |
| `su2ScalingSeed_of_heatStepTo` (Main:213) | T3 from the step for `t < 2` and the first step; `M > 0`, `L₀ ≥ 4096`, `10⁻³ ≤ δ ≤ 0.0385` |
| `exists_box_heatStepTo` (Main:218) | the same for any `0 < δ ≤ 0.0385`, on boxes from some `L₁(δ)` on |
| `heatStepTo_of_heatStep` (Main:75) | HK's `HeatStep` implies the new step on the same boxes |
| `seed_iff_firstStepTo` (Main:225) | given the new step, T3 is equivalent to the new first step for some `j` |
| `near_defect` (Near:472) | the general bound: `log f = β₀ ht + r`, `r` with oscillation `ω` and Lipschitz constant `ℓ`, passes if `12 (CC(6ω) β₀ + ℓ) < 1` and `β₀ ≤ 1/3` |
| `defect_8` (Width:139) | positive type and width at most `1/8`: defect at most `10⁻³` for `L ≥ 4096` |
| `su2ScalingSeed_of_tunedStepAbove_8` (Width:214) | T3 from `TunedStepAbove` with `w ≤ 1/8`, `L₁ ≥ 4096` |

**Schedule.** The constants go through for every end `T ≥ 1`: `remT` replaces `rem`, and the length bound `two_pow_remT_le` (Main:103) has `Lam M T⁻¹` in place of `Lam M 2.7⁻¹`.
The box of the first step changes with `T`, so `FirstStepTo 2` and HK's `FirstStep` are different statements.

## Method

- One link has the law `exp(⟨a,u⟩ + g(u))`. Track CA has `g = 0` and the constant `1/4`. With a tilt of oscillation `Ω` it becomes `CC Ω = 1/4 + 3η/4 + η²/2`,
  `η = (e^Ω - 1)/2` (`cov_tilt`, Tilt:178). A change of the tilt costs its sup norm (`sens_tilt`, Tilt:323). Gauge fixing (12 neighbours) is Track C's.
- At `t ≥ 2`: `β₀ ≤ 0.20237`, `ω ≤ 0.0201`, `ℓ ≤ 0.01975`, so the row sum is at most `12 · 0.0807 = 0.969`. All numbers by `norm_num` and polynomial bounds in `e^{-t}`, `e^{-3t/2}`.

## Why not 1.3

- MM integrates links out by moving them through the ball. That needs an energy linear in each link, and `log hk` is not. Its first ratio agrees with Wilson's at `16/25` for `t ≈ 1.23`, but that is not enough.
- `hk` is not a positive mixture of Wilson weights either: such a mixture is log-convex in the trace, and `log hk` has negative second derivative at trace 0 there [paper].
- One-link comparison ends at `β = 1/3` for Wilson (Track CA). The matching first ratio is `t ≈ 1.66`, the best to hope for here [paper, leading order].
- The constants used here fail at `t = 1.95`: row sum 1.06, and 1.007 with the exact Lipschitz constant [computed].

## Missing, and where to resume

1. **`t` between about 1.85 and 2** [guess]: in `sens_g`, bound the covariance with the quadratic part `-c x²` in L² instead of sup norm; in `cov_weight`, use the variance of the tilt. Then redo the numbers in `Hk.lean`.
2. **Below 1.66**: a block version of MM with a nonlinear remainder. It needs new recursions for covariances and a new certificate. Not started.
3. **Width above `1/8`**: `scalar_bound` (Width:89) has about 4% room, so little more without item 1.
4. `scripts/audit TrackHE` was run afterwards by the lead: pass. The files are not imported by a root module.

## Credit

Tracks CA, D (one-link sensitivity), C, CN, ES (gauge fixing, general weights), HK, TD (schedule). The comparison follows the vendor files `Dob*` (MIT, José Cláudio da Silva Junior).
