# Track NB: numerics for the one-step inequality

Status (2026-12-28, runs finished): **evidence only, nothing proved.** For scale factor 3 the step inequality passes at every step and box measured, through the
crossover. At the tightest step `s = -0.17` on 30⁴, and about -0.10 to -0.13 for `N → ∞` **if** lattice errors fall like 1/N². With 1/N the sign of the limit is open.

**Machines.** `bigarch` crashed with an uncorrected CPU error after these runs. **[B]**: computed on `bigarch` only, not confirmed. **[L]**: computed or repeated on
`littlearch` with new seeds. Confirmed so far: `n = 19` at N = 6 and 8. Measured on `littlearch` itself: 30⁴, and section 2.

Code and data: `YangMills/TrackNB/num/`. Notation as in `OS.md`: `f_n` the decimation orbit, `κ_n` its inverse width, `a_n` its lattice spacing.

## 1. Step scaling at b = 3 (`gf.rs`, `gs.py`, data `flow_b3_{bigarch,littlearch}.csv`, all `c` in `flow_b3_table.txt`)

`s = log(a_(n+1) / (3 a_n))`; `s < 0` is what the inequality needs in the scaling region. `g_n(L)` is the gradient-flow energy over its tree value at `√(8t) = cL`. `L*` solves
`g_n(L*) = g_(n+1)(N)` and `s = log(L*/(3N))`. Orbit of Wilson `β = 8`. Errors: scatter of independent chains, so autocorrelation is included. Values at `c = 0.3`, plaquette / clover energy:

All rows [B] here; `n = 19` is repeated below.

| n | κ_n → κ_(n+1) | N = 6 (18⁴) | N = 8 (24⁴) | two-point 1/N² limit |
|---|---|---|---|---|
| 16 | 3.15 → 2.85 | -0.375(13) / -0.283(12) | -0.333(13) / -0.294(14) | -0.28 / -0.31 |
| 17 | 2.85 → 2.55 | -0.372(13) / -0.297(14) | -0.307(12) / -0.282(11) | -0.22 / -0.26 |
| 18 | 2.55 → 2.25 | -0.342(8) / -0.291(8) | -0.265(7) / -0.249(8) | -0.17 / -0.20 |
| 19 | 2.25 → 1.95 | -0.287(10) / -0.271(10) | -0.203(8) / -0.202(8) | **-0.10 / -0.11** |
| 20 | 1.95 → 1.64 | -0.342(3) / -0.383(3) | -0.288(2) / -0.353(2) | -0.22 / -0.31 |
| 21 | 1.64 → 1.34 | -0.786(1) / -0.852(1) | -0.699(1) / -0.805(2) | -0.59 / -0.74 |

- The sign is the same for `c = 0.25` to `0.4`. On 24⁴ the two energies differ by up to 0.10 for `n = 16` to 19 (0.01 at `n = 19`), and by 0.04 to 0.11 for `n = 20, 21`. This is systematic error, larger than the statistical one.
- Perturbation theory gives about -0.30 at weak coupling, in agreement with `n = 16, 17`.
- The last column is an extrapolation from two sizes with an assumed form. It is not a measurement.
- At `κ < 2` the lattice is so coarse that "same physics, other spacing" is itself doubtful. There `s` says little about the inequality.

**The tightest step, `n = 19`, `c = 0.3`:**

| N | bigarch | littlearch, new seeds | all data |
|---|---|---|---|
| 6 | -0.287(10) / -0.271(10) | -0.288(15) / -0.271(15) | -0.283(6) / -0.266(6) |
| 8 | -0.203(8) / -0.202(8) | -0.196(10) / -0.195(11) | -0.199(7) / -0.199(6) |
| 10 | (10⁴ only) | -0.167(12) / -0.171(11) | -0.168(8) / -0.172(9) |

- The machines agree. Of seven lattices compared directly (`cmp.py`), six agree within 1.5σ and `f_20` on 8⁴ differs by about 2σ.
- The coordinator predicted about -0.16 at N = 10 from the N = 6 and 8 values, before the run. It agrees.
- 1/N² fit (`extrap.py`), `c = 0.3, 0.35, 0.4`: plaquette -0.099(11), -0.105(13), -0.099(15); clover -0.116(11), -0.127(12), -0.126(16). At `c = 0.25` the plaquette fit is bad (`χ² = 10.9`, one degree of freedom).
- 1/N fit, same `c`: between -0.07 and +0.02. The flow has O(a²) errors, so 1/N² is expected, but three sizes do not prove it. N = 12 (36⁴) would test it.
- Only this step was extrapolated with three sizes, and only on one orbit (`β = 8`).

## 2. Direct defects at b = 3, L = 2 against 6 [L]

`nb.rs` with `BB=3`, data `defects_b3_littlearch.csv`. `D[f_2](6)` against `D[f_3](2)`, integrated from `β = 2.1`, where `D[f_2](6)` is set to 0. Selected rows:

| β | κ of f_2 | D[f_2](6) | D[f_3](2) | margin | σ |
|---|---|---|---|---|---|
| 2.31 | 1.63 | 0.0(5) | 1.07(4) | +1.1(5) | 2.3 |
| 2.45 | 1.77 | 0.6(7) | 4.29(5) | +3.7(7) | 5.5 |
| 2.59 | 1.91 | 1.6(8) | 9.90(5) | +8.3(8) | 10.5 |
| 2.73 | 2.05 | 6.5(9) | 13.63(6) | +7.1(9) | 8.3 |
| 3.08 | 2.40 | 9.5(9) | 16.02(6) | +6.6(9) | 7.3 |

It holds, by more than 5σ at every measured `β ≥ 2.45`. Lattice errors at `L = 2` are large and help, so this is weaker evidence than section 1.

## 3. Direct defects at b = 2 (`nb.rs`, `an.rs`, data `defects_bigarch.csv`) [B]

`dD/dβ` is integrated along `β` with a cubic spline, from a start where the leading character term is negligible. Exact Schwinger-Dyson identities reduce the variance.
Smallest margin `D[f_(n+1)](L) - D[f_n](2L)` in the range where the right side is above 3:

| n | L → 2L | β range | margin |
|---|---|---|---|
| 0 | 2 → 4 | 2.00 to 2.60 | +6.8(3) at 2.60 |
| 1 | 2 → 4 | 2.15 to 2.55 | +4.6(3) at 2.15 |
| 2 | 2 → 4 | 2.40 to 2.80 | +3.2(3) at 2.40 |
| 1 | 3 → 6 | 2.40 to 2.50 | +1.3(7) at 2.40 |
| 2 | 3 → 6 | 2.65 to 2.75 | +0.7(7) at 2.65 |

So it holds for `n = 0, 1, 2` at 2 → 4, more than 9σ. At 3 → 6 the margin is positive but below 3σ over most of the range: undecided. No violation was seen anywhere.
Lattice errors help at these sizes (`OS.md`, item 1), so this does not test the crossover problem at large `L`.

## 4. Not measured

`L = 4 → 8`, `β` from 3 to 6, U(1), 5D, and `b = 2` at 24⁴ (the last dropped by instruction). By the exact constants in `OS.md`, U(1) and 5D also satisfy the inequality on small boxes. So those boxes
cannot tell SU(2) from the controls, and passing there is weak evidence.

## 5. Checks [B]

- 2D, exactly solvable: 6 values of `<H>` for `n = 0, 1`, `χ² = 6.5` (`check_2d_and_bd.csv`).
- Track BD's plaquettes at `(L, β) = (2, 2.2), (3, 2.2), (4, 2.4)`, and its defect curve for `n = 0`, `L = 4`.
- Track OS's flow couplings (scalar code, on the Mac) at `n = 21`, `N = 8` and `n = 22`, `N = 6`: within 1.5σ. This tests the program on another machine, but not the b = 3 numbers.
- Weights are Chebyshev fits of degree 11: weighted rms error of `log f` below `3·10⁻⁴`.

## Next

1. `n = 19` at N = 12 (36⁴ against 12⁴), to separate 1/N² from 1/N. Estimate: about 40 minutes on `littlearch` with 3 threads.
2. Repeat the other b = 3 steps on a second machine, `n = 18` and 20 first, with N = 10.
