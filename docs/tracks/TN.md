# Track TN: a numerical test of `TunedStep` on a fully tuned orbit

**Correction (Track NM, 28 December 2026).** The flow step used here was slightly too coarse below `t = 1`. No verdict changes, but several large-box limits at `M = 5` are weaker than printed below. Corrected values: `NM.md`, section on the flow step.

## Criterion (written before any run)

`s = [ln u(f_(n+1), N) - ln u(f_n, 2N)] / (d ln u / d ln L)`, `u = E(t)/E_tree(t)` at `sqrt(8t) = cN`, both sizes with the same `c`; the slope comes from `f_n` at sizes up to `2N`.
The inequality needs `s <= 0`; two-loop theory predicts `s = -margin`.
Orbit: Wilson start far above the widths tested, slack in the limit `β → ∞` (the two terms of `Slk` with `β` dropped). This is the limit that `TunedStep` is about, and the least margin.

For each `κ` and `M`: primary value `N = 8`, `c = 0.3`, mean of plaquette and clover. `σ` = statistical error.
`sys` = the largest of: half the plaquette-clover difference; the change from `N = 6` to `N = 8`; the change from `c = 0.25` to `c = 0.3`.
- **Refuted at (κ, M)**: `s > 3σ` for both definitions and at both `c` for `N = 8`, and `s - sys - 2σ > 0`.
- **Supported at (κ, M)**: `s + sys + 2σ < 0`.
- **Undecided** otherwise.
- **Power**: the test has power at `κ` if `2σ + sys` is below the predicted margin.
- Overall: refuted if refuted at any `κ`; supported only on the range where every `κ` is supported.
- Box value: refuted if `D(f_n, 2L) - D(f_(n+1), L) > 3σ` with the right side above `δ`; supported if below `-2σ`.
- Control U(1), same width schedule (that is what `orbit` does for every group), `κ` in the Coulomb phase: `u` does not run, so the test is on `Δ ln u` itself.
  The control works if `Δ ln u > 3σ` for both definitions. If not, no power there.

## Log of the runs

- The first run (host `bigarch`, 4 threads) died at 04:31 on 28 December, when the machine crashed with an uncorrected CPU error. Fourteen jobs were complete, which is all of `κ = 4.5`. The output
  ended in zero bytes; that tail and the one partial job (`κ = 3.5`, `12⁴`) were dropped.
- The rest runs on a Mac (3 threads, `/tmp/ym-tuned`), in the order: `κ` from 1.75 to 3.5 at `M = 5`, then `M = 10`, control, box values, then `κ` = 1.35, 1, 6, 8. The criterion is unchanged.
- The Mac build gives the same weights to `3·10⁻¹⁰` and plaquettes 0.60248(8) at `β = 2.3`, 0.65233(6) at 2.5.
- Six of the old `κ = 4.5` rows were repeated there with other seeds; rule: the old rows are used only if the repeats agree within errors.
- All 198 remaining jobs finished at 06:19. **Nothing was cut and no point is missing.** The six repeats agree with the old rows, the decisive one (`16⁴`) at full length: 2.157(4) against 2.154(2) at `c = 0.3`.
  So the old rows are used, together with the repeats.

## Result

**Not refuted anywhere. By the criterion: supported at `M = 5` for `κ` from 4.5 down to 1, and at `M = 10` from 6 down to 1. Undecided above that.** This is for the pair of boxes 8 and 16, by a proxy
for the length, not by the defect. For larger boxes `M = 5` is open at `κ` of about 2.75 to 6 (see "Limits").

`s` at `N = 8`, `c = 0.3`, mean of the two definitions. "Error" is `2σ + sys`. The predicted value is minus the margin.

| κ | M = 5: s | σ | error | margin | verdict | M = 10: s | σ | error | margin | verdict |
|---|---|---|---|---|---|---|---|---|---|---|
| 8 | -0.031 | 0.020 | 0.175 | 0.038 | undecided, no power | -0.053 | 0.018 | 0.171 | 0.071 | undecided, no power |
| 6 | -0.064 | 0.011 | 0.104 | 0.058 | undecided, no power | -0.115 | 0.011 | 0.102 | 0.107 | supported, power marginal |
| 4.5 | -0.077 | 0.006 | 0.063 | 0.088 | supported | -0.148 | 0.006 | 0.062 | 0.156 | supported |
| 3.5 | -0.112 | 0.005 | 0.047 | 0.124 | supported | -0.203 | 0.005 | 0.041 | 0.209 | supported |
| 2.75 | -0.146 | 0.007 | 0.058 | 0.166 | supported | -0.256 | 0.009 | 0.053 | 0.267 | supported |
| 2.25 | -0.159 | 0.005 | 0.063 | 0.208 | supported | -0.285 | 0.006 | 0.056 | 0.317 | supported |
| 1.75 | -0.375 | 0.001 | 0.050 | 0.266 | supported | -0.445 | 0.001 | 0.042 | 0.381 | supported |
| 1.35 | -0.608 | <0.001 | 0.028 | 0.330 | supported | -0.632 | <0.001 | 0.020 | 0.443 | supported |
| 1 | -0.657 | <0.001 | 0.014 | 0.402 | supported | -0.669 | <0.001 | 0.009 | 0.505 | supported |

All values by definition, flow time and `N` are in `num/s.txt`. The systematic error dominates everywhere; more statistics alone would not give power at `κ ≥ 6`, `M = 5`.

**The orbit has forgotten its start.** Start at `β` about 20 (47 steps before `κ = 8`). A start at 30 gives the same weight at equal width (rms difference of `log f` at most `4·10⁻⁹`). `M = 5` and 10 also
give the same weight at equal width, to `2.3·10⁻⁴` or better. So `f_n` is shared by both `M`, and the orbit is in effect one curve in `κ`.

**Box value** (`num/box.txt`), `D(f_n, 2L) - D(f_(n+1), L)`, `M = 5` (`M = 10` is lower by at most 0.25):

| κ | L = 2 → 4 | L = 3 → 6 |
|---|---|---|
| 2.25 | 10.7 - 16.1 = -5.4(6) | 7.0 - 11.6 = -4.6(17) |
| 2.75 | 11.8 - 17.6 = -5.8(7) | 9.0 - 13.5 = -4.5(18) |
| 3.5 | 13.0 - 18.9 = -5.9(7) | 9.7 - 14.8 = -5.1(19) |
| `κ → ∞` (exact) | -6.96 | -5.87 |

All have the right sign, but the values at different `κ` share one integration path and are not independent. The limit in the last row comes from lattice errors, which help the inequality at small `L`. So this
is a weak test: it says little about `L ≥ 8`, where the limit is only -0.53. `D` is set to 0 at `κ = 0.4` (`L = 2`), 0.7 (`L = 3`), 1 (`L = 4`) and 1.35 (`L = 6`). The quadrature error at `L = 6` was not
measured. `L = 4 → 8` was not run: about 20 thread-hours on `bigarch` for an error of 1.5.

**Control U(1)**: `Δ ln u` at `c = 0.3`, plaquette / clover; the inequality needs a value of at most 0.

| κ | N = 6 | N = 8 | `ln(κ/κ')` |
|---|---|---|---|
| 8 | +0.046(8) / +0.044(9) | | 0.032 |
| 4.5 | +0.070(9) / +0.065(9) | +0.063(7) / +0.061(8) | 0.053 |
| 2.75 | +0.106(10) / +0.095(10) | +0.103(8) / +0.100(8) | 0.077 |
| 1.75 | +0.167(6) / +0.149(7) | | 0.101 |

The control works: the failure shows at more than 4σ at every width. It is a coarse failure (no running at all), so it does not show that the test would see a small one.

## Limits

- **Trend in the box size (not part of the criterion, computed afterwards).** At `M = 5` the mean `s` rises from `N = 6` to 8. A `1/N²` extrapolation from these two sizes gives, for `c = 0.3` / `0.25`:
  -0.054(16) / +0.015(11) at `κ = 4.5`; -0.063(12) / +0.004(9) at 3.5; -0.088(17) / -0.019(13) at 2.75; -0.092(13) / -0.024(9) at 2.25. So at `M = 5` the sign in larger boxes is not settled.
  `M = 10` stays negative: between -0.06 and -0.23 for `κ` from 2.25 to 4.5. Two sizes are too few to trust the extrapolation. `N = 12` against 24 would decide it.
- **`κ ≤ 1.75`**: the correlation length is about a lattice spacing or less, and `s` is close to its floor `-log 2`. The flow coupling is then no longer a measure of a length. The sign is right, but this is weak evidence.
- The slack is taken in the limit `β → ∞`, the least margin. At finite `β` the margin is larger.
- `u` is a proxy. A sign of `s` says something about `D` only if `D` decreases in the physical size.

## Checks

- Plaquette at `β = 2.3`: 0.60248(8), literature 0.6022.
- Track RT's `f_22` on `8⁴`: 7.298(11) / 7.384(12), theirs 7.296(20) / 7.372(22).
- With Track RT's two-point slope, `s` at `κ = 2.25`, `M = 5` is -0.190 / -0.185; theirs is -0.200(12) / -0.195(13). The table uses the local slope near `2N`, which is steeper, so `|s|` is smaller.
- The polynomial used for `log f` in the updates has an rms error of at most `3·10⁻⁴`.

Files: `num/tn.rs` (program; lattice core from Track NB), `jobs.py`, `an_s.py`, `an_d.py`, `box.py`, `rows.csv` (raw rows), `orbit.txt`, `s.txt`, `box.txt`.
Rerun: `tn prep w`, `jobs.py > jobs`, `tn run jobs out.csv 3` (70 minutes on the Mac; `jobs.py` leaves out the `κ = 4.5` jobs of the first run, whose rows are in `rows.csv`).
