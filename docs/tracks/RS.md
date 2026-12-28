# Track RS: the step inequality in two-dimensional spin models

2026-12-28. Numerics only [computed] unless marked. Nothing is proved, and nothing here is about 4D directly.

## Verdict

1. **O(3) and O(4): the step inequality holds through the crossover, for the plain step and for slack `M = 5`.** No violation at any width or box. No slack is needed: the least `M` is about 0 or below.
2. **The defect itself is on the good side**, not only the length: `L = 4, 8, 16` against `2L`, boxes up to 6 correlation lengths.
3. **O(2) breaks the inequality clearly when it is put on the O(3) schedule**, and there no fixed slack is enough. For the plain step the violation in O(2) is certain only on paper. It is too small for this test, which did not see it.
4. **This is weaker support for 4D than it looks.** In 2D the plain step has 20 to 24% to spare at weak coupling, in 4D 3 to 5%. And the crossover pushes the other way: in 2D it helps, in 4D it hurts.

## Set-up

Bond weight `f`, `f(1) = 1`, width `k = d log f/dt` at `t = s·s' = 1`. Step `f → (f^z)^(*b)`; plain `z = b`; tuned as in `TD.md` with `Psi = (2πk - log(1+k))/(n-2)` and the slack for `β → ∞`.
`f_n` is the plain orbit at width `k`; tuned orbits give the same weight at equal width (rms of `log f` below `2·10⁻³`).
- **Test A**: `X = D(f_n, 2L) - D(f_(n+1), L)`, needed `≤ 0`. `D` by gluing two `L × 2L` boxes column by column (cluster and local moves).
- **Test B**: `s`, the excess in log length, from (second-moment length)/`N` on `N × N`. Needed `≤ 0`; theory at weak coupling: `-margin`.

Criteria and power: `num/criteria.txt`, written before production, with dated additions.

## O(3) and O(4)

`s` at the largest `N` (16 to 64). Statistical errors at most 0.014; interpolation errors at most 0.004.

| O(3): k | ξ | plain | margin | M = 0 | M = 5 | | O(4): k | ξ | plain | margin | M = 0 | M = 5 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.7 | 1.8 | -0.306 | 0.064 | -0.270 | -0.459 | | 1.0 | 1.9 | -0.266 | 0.155 | -0.146 | -0.432 |
| 1.0 | 6.4 | -0.224 | 0.123 | -0.132 | -0.328 | | 1.4 | 5.2 | -0.207 | 0.165 | -0.064 | -0.322 |
| 1.1 | 11 | -0.186 | 0.132 | -0.074 | -0.273 | | 1.6 | 9.1 | -0.185 | 0.167 | -0.029 | -0.274 |
| 1.2 | 19 | -0.155 | 0.138 | -0.027 | -0.221 | | 1.8 | 16 | -0.177 | 0.169 | -0.010 | -0.241 |
| 1.35 | > 41 | -0.129 | 0.145 | +0.007(9), N = 32 | -0.168 | | 2.0 | 29 | -0.169 | 0.170 | -0.000(3) | -0.208 |

- `s` does not depend on `N` from 16 to 64 within errors, so this is not a lattice effect of the box. `b = 3`, plain: `s` between -0.32 and -0.63.
- Below ξ of about 2 the length is a lattice quantity and `s` says little.

`X` for the plain step and `M = 5` (σ; interpolation error at most 0.015, and 0.025 at O(4) `k = 1.6`, `L = 16`, `M = 5`):

| | k | 2L/ξ at L = 16 | L = 8, plain | L = 16, plain | L = 8, M = 5 | L = 16, M = 5 |
|---|---|---|---|---|---|---|
| O(3) | 1.0 | 5.0 | -0.289(16) | -0.078(24) | -0.419(16) | -0.169(24) |
| | 1.1 | 3.0 | -0.225(11) | -0.212(29) | -0.300(11) | -0.318(28) |
| | 1.2 | 1.7 | -0.096(10) | -0.116(25) | -0.133(10) | -0.192(25) |
| | 1.35 | < 0.8 | -0.060(7) | -0.073(14) | -0.073(7) | -0.093(14) |
| O(4) | 1.6 | 3.5 | -0.291(14) | -0.218(40) | -0.411(14) | -0.359(40) |
| | 1.8 | 2.0 | -0.188(13) | -0.273(28) | -0.245(13) | -0.365(28) |
| | 2.0 | 1.1 | -0.138(12) | -0.187(17) | -0.162(12) | -0.228(17) |

- All other widths have the right sign at `L = 4` and 8 too. Undecided for lack of power: O(4) `k = 1.4`, `L = 16`, plain -0.001(30) and `M = 5` -0.059(29); O(3) `k = 0.9`, `L = 16`, `M = 5`. Both sides are close to `δ` there.
- `M = 1` has the right sign wherever the test has power; at `L = 16`, and at `L = 8` for O(3) `k ≥ 1.5`, several points are undecided. **`M = 0` is undecided by construction** (no margin); its worst value is `X = +0.028(25)`.
- **Least slack.** From `D` at `L = 16`: between -1.0(4) and +0.4(6). From the length: at most about 0.5 for O(3) and 0.1 for O(4), at 2σ. At `L = 4` and 8 it is negative, partly because lattice errors help.

## O(2)

Massless from `k` of about 0.75 [guess: there the length ratio stops falling with `N`].

**On the O(3) schedule** (the group is not seen by the schedule, as in `TD.md`): refuted, and again with new seeds.

| k | X, M = 0, L = 8 / 16 | X, M = 5, L = 8 / 16 | repeat, M = 5 | least M at L = 4 / 8 / 16 |
|---|---|---|---|---|
| 0.65 | +0.78(1) / +1.10(2) | +0.19(1) / +0.45(2) | L = 8: +0.158(12) | 7.9(8) / 15(2) / 23(3) |
| 0.7 | +0.47(1) / +0.95(2) | +0.10(1) / +0.25(2) | L = 8: +0.088(10) | 6.4(8) / 23(26) / 28(25) |
| 0.8 | +0.11(1) / +0.18(2) | +0.044(10) / +0.082(20) | L = 8: +0.042(10); 16: +0.074(21) | 10(3) / 27(66) / none found |

It starts at `L = 4` for `M = 0` and at `L = 4` to 8 for `M = 5`. The needed slack grows with the box, which is the sign of a real failure.

**Plain step: not seen.** The step loses only `k - k'` = `4·10⁻³` at 0.7, `1.4·10⁻³` at 0.8, `1.5·10⁻⁴` at 1.0, `9·10⁻⁶` at 1.25.
- [paper, given the Coulomb phase] For large `L` both defects tend to the Gaussian value, which grows with the stiffness, so `X → +(k-k')/(2k)` roughly, and up to 1.57 when a step crosses the transition. Against the lattice term `-0.48/L²` this needs at least `L` of 23 at 0.8, 79 at 1.0, 370 at 1.25.
- Measured with the length ratio, `Y = log R(f, 2N) - log R(f', N)` at `N = 64`: -0.0022(6) at 0.75, +0.0011(6) then +0.0005(4) in a fresh sample at 0.8, +0.0013(8) at 0.9. Undecided. **So for the plain step O(2) is not a working control here**: a violation below about 0.001 in `Y`, or 0.04 in `X`, would be missed in O(3) as well.

## Against 4D SU(2)

| | 2D O(3), O(4) | 4D SU(2) (`RT.md`, `TN.md`) |
|---|---|---|
| Margin of the plain step, weak coupling | 0.14 to 0.17 of log 2 = 0.69 | 0.022 to 0.030 |
| `s` at `M = 0` in the crossover | 0 falling to -0.3: helps | +0.15 at `κ = 2.25`: hurts |
| Least slack | about 0 | 1.2 to 1.7 |

The inequality is not refuted as a general property, and people need not move off it for this reason. But 2D does not reproduce the feature that makes 4D hard, so it does not show that `M = 5` is enough there.

## Checks and one error

- **An error, found and corrected.** The first set of defects was biased by up to -0.2, towards the inequality: the choice between moves depended on past cluster sizes. Small exact checks passed. It showed only against the exact Gaussian value for O(2). Those rows are void (`void_defects.txt`); I had seen them before the rerun. The criteria did not change.
- After the fix: 12 exact values (rings, transfer matrices) within 2σ; Gaussian `D` and `R` up to 32 × 32 within 1.7σ; O(3) in the crossover by energy integration, 1.56(6) against 1.597(4) and 2.133(20) against 2.147(4).
- Not done: `D` for `b = 3`, `L = 32` against 64, a fully tuned orbit, a second program.

Files in `YangMills/TrackRS/num/`: `rs.rs`, `jobs.py`, `jobs2.py`, `jobs_extra.txt`, `an.py`, `o2.py`, `loss.py`, `free.py`, `gauss.py`, `criteria.txt`, `rows*.txt`, `orbit.txt`, `result.txt`, `check_*.txt`.
Rerun: `rustc -O -C target-cpu=native rs.rs`, `python3 jobs.py > jobs`, `rs run jobs rows.txt 3`, `python3 an.py`.
