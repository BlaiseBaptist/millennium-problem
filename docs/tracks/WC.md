# Track WC: the step inequality at fixed boxes and weak coupling

Status: **proved for SU(2) in four dimensions, with no hypothesis, for a bounded number of steps and bounded boxes.** For `b = 2` or `3`, every `L₀ ≥ 8` and every `K`, there is a `β₀(K, L₀)`
such that for all `β ≥ β₀` and all `n, m ≤ K`

`D(f_n, b^(m+1) L₀) < D(f_(n+1), b^m L₀)`,

strictly and without `δ` (`YangMills/TrackWC/Main.lean:115`, `:121`). Here `f_n` is the `n`-times decimated Wilson weight and `D(f, L) = 2 log Z(L × (2L)³) - log Z((2L)⁴)`.

**`β₀` depends on `K`.** T3 needs `n` and `m` up to order `β`. That is the infrared problem and nothing here touches it.

Files: `YangMills/TrackWC/*.lean`, 25 modules; import order in the part number of each heading; `Main.lean` is the last. Numerics `num/fixed_box.py`. `scripts/audit TrackWC`: 914 declarations, axioms only
`propext`, `Classical.choice`, `Quot.sound`.

## Proved

| Statement | Where |
|---|---|
| `step_two`, `step_three`: the inequality above, `b = 2`, `3`, `L₀ ≥ 8` | `Main.lean:115`, `:121` |
| `step_bounded`: the same for every `b ≥ 2` with `Dec b L₀` (the constant falls under `b` from `L₀` on) | `Main.lean:108` |
| `dec_two`, `dec_three`; `Dec.mul`: products, so every `b = 2^i 3^j` at `L₀ ≥ 8`; `dec_big`: every `b` with `192 b³ L₀⁵ < 6^(L₀-1)` (`b = 5`: `L₀ ≥ 14`) | `Main.lean:42`, `:43`, `:69`, `:48` |
| `step_loss_bounded`: also with a loss `k ≤ K`, box `b^(m+1+k) L₀` on the left | `Main.lean:85` |
| `stepTo_bounded`: `StepTo b δ L₀ N` for every bounded `N`, every `δ` | `Main.lean:127` |
| `step_limit`: `D(f_n, aL) - D(f_n', L) → hS(aL) - hS(L)` for all `a, L ≥ 1`, all `n, n'` | `Main.lean:29` |
| `defect_limit`, `defect_lt`: the same for the Wilson theory itself | `OneLoop.lean:275`, `Main.lean:134` |
| `asymp_upper`, `asymp_lower`: leading asymptotic of `Z` on any fixed torus | `Asymp.lean:123`, `:229` |
| `AN_eq_cube`, `AN1_eq`: the Gaussian constant is `√V (2π)^(3(V-1)/2) / det' Δ`, cubed | `FP.lean:271`, `:490` |
| `hS_two`, `hS_three`, `hS_lt`: signs of the constant | `Modes.lean:411`, `:425`, `:441` |
| `AW_decW`: each fixed `f_n` is asymptotically a Wilson weight at the SAME coupling | `Weights.lean:412` |
| `AW.defect`: `D(f_β, L) - D(Wilson β, L) → 0` for every such family | `Compare.lean:226` |

## The argument

1. Full axial gauge. A lattice Stokes estimate bounds every link by the action, up to the four constant modes.
2. The flat connections have 16 central backgrounds (4 directions), all equal by symmetry. **The brief said 8. That is the number of spatial backgrounds; the integral has 16.** It cancels only in part,
   since `D` contains `2 log 16 - log 16`, but it is the same number at `L` and `bL`.
3. With the constant modes held exactly, the other variables are exactly Gaussian to leading order. The integral over the constant modes diverges slowly (the `log log β` term). It depends only on the shape
   of the box, so it cancels between `L` and `bL`. No asymptotic for it is needed, only that it diverges.
4. The rest is a lattice Laplacian determinant. The time product is a Chebyshev polynomial, which gives `hS(L) = 3 Σ_(κ≠0) log(1 + 4/P_L(μ_κ)) = 6 Σ_(κ≠0) log coth(L ω_κ/2)`, over the `(2L)³ - 1` nonzero
   spatial momenta.
5. `hS(bL) < hS(L)`: each old mode falls. One lowest mode falls by at least `1/(30 L²)`, and the new modes together add less, being exponentially small in `L`.
6. The step `f ↦ (f^(b²))^(*b²)` returns the coupling `β` to leading order at each fixed `n`. The one-loop shift of the coupling is of order 1, and changes `D` by `o(1)` at a fixed box.

## Table

`h(L) = hS(L) + 9 log 2`. The formula and the limit are proved for all `L`. The decimals are numerical.

| L | h(L) | h(2L) - h(L) | h(3L) - h(L) | sign |
|---|---|---|---|---|
| 1 | 16.98888 | +6.00619 | +2.33403 | numerical |
| 2 | 22.99507 | -6.95918 | -9.53744 | numerical |
| 3 | 19.32291 | -5.86528 | -6.72278 | numerical |
| 4 | 16.03589 | -3.27481 | -3.68070 | numerical |
| 5 | 14.30517 | -1.81418 | -2.05646 | numerical |
| 6 | 13.45764 | -1.10244 | -1.26523 | numerical |
| 7 | 13.01576 | -0.73941 | -0.85681 | numerical |
| 8 | 12.76108 | -0.53481 | -0.62365 | **proved, kernel** |
| 12 | 12.35520 | -0.21777 | -0.25646 | **proved, kernel** |
| 16 | 12.22627 | -0.11936 | -0.14097 | **proved, kernel** |
| all `L ≥ 8` | | < 0 | < 0 | **proved, kernel** |

## Assumes

Nothing.

## What this does not give

- **Uniformity in `n` and `m`.** The margin at the box `b^m L₀` is of order `(b^m L₀)^(-2)`, and the errors are not explicit. With `m` of order `β` the running coupling on the large box is of order 1 and
  the expansion around flat connections is no longer the right one. So this is not `OneStep`, `StepLoss` or `StepTo` with `N` of order `β`.
- **The crossover near `κ = 2`**, where Track OS finds numerically that `b = 2`, `L₀ = 8` probably fails. That is at `n` of order `β`, so there is no conflict.
- **Anything about confinement.** By Track OS, U(1) satisfies the corresponding weak-coupling statement.
- **A rate or an explicit `β₀`.**
- **`TunedStep` for bounded `n, m`.** Not done. Missing, in order: (a) at fixed `n` the tuned power tends to 4 as `β → ∞`; (b) `AW` for real powers with a convergent exponent (`AW.pow` has natural powers).
  Then `AW.defect` and `Dz_limit` finish it as in `step_limit`.

## Failed

- `L₀ = 1`: `h(2) > h(1)`, so the inequality without `δ` fails there in the limit. Numerical, not formalized.
- `L₀ = 2` to `7`: the bound on the new modes is too weak. The first step from each is a finite check with at most `(6L)³` modes, by certified logarithms. Boxes from 8 on are covered.

## Next

1. `TunedStep` at bounded `n, m`, (a) and (b) above.
2. Explicit errors, to let `K` grow with `β`. The natural limit is boxes on which the running coupling is still small. That needs a one-loop bound uniform in the box, so a multiscale argument.

## Credit

Torons and the small-volume expansion: González-Arroyo, Jurkiewicz, Korthals Altes, Coste, Lüscher. Decimation: Migdal, Kadanoff. General `b` and the bounded loss were asked for by the coordinator.
