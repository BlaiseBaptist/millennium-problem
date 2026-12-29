# Track NM: two attempts to refute the step inequalities by numbers

**Verdict (2026-12-28): neither inequality is refuted. This is evidence, not a proof, and part of it is weak.** All numbers [computed].

| Test | Step | Result | Verdict |
|---|---|---|---|
| A, defect, 4 → 8 | `M = 5`, width 2.25 | `Δ` = -2.01 ± 0.33 (stat) ± 0.28 (sys) | supported after the extension; undecided on the planned data |
| A | `M = 5`, width 2.75 | `Δ` = -0.93 ± 0.37 ± 0.33 | **undecided**, before and after |
| B, flow, 12 → 24 | `M = 5`, width 2.75 | `s∞` = -0.118 ± 0.008 ± 0.034 | supported |
| B | `M = 5`, width 4.5 | -0.054 ± 0.012 ± 0.078 | **undecided**, no power |
| B, flow, 12 → 36 | scale 3, `n = 19` | -0.131 ± 0.008 ± 0.020 | supported |

**What the data do not say.**
- **Test A at 2.75 cannot tell SU(2) from U(1).** The measured -0.93 is what the U(1) formula gives there (-0.98), and U(1) has no gap. By the second reading fixed in advance, `Δ + 3.275` = +2.35 ± 0.37 ± 0.33: this step passes only
  through lattice errors. Caution: 3.275 is the limit of infinite width, and its corrections at 2.75 are not known.
- Sides 4 and 8 are below the range of `TunedStep` (`L₀ ≥ 8`). The defect at side 16 was not measured.
- Test B measures a length by a proxy, not the defect. Its limits come from fits with poor `χ²`.
- Only `M = 5`, only these widths, and for scale 3 only one step of one orbit. Widths of 4.5 and more stay open for `M = 5`.

## Plan and criteria (written 2026-12-28 after two pilots, before the production runs)

**Weakest points of the evidence.**
1. `D` was never measured at sides 8 and more; only a flow coupling was.
2. `TunedStep`, `M = 5`: two box sizes (N = 6, 8); extrapolated, the sign is open at widths 2.25 to 4.5.
3. Scale factor 3, `n = 19`: N = 6, 8, 10 give -0.10 with 1/N² and about 0 with 1/N.
4. Small boxes pass for U(1) too, by lattice errors.

**Test A, direct.** `Δ = D(f_n, 8) - D(f_(n+1), 4)`, `M = 5`, widths 2.25 and 2.75. New method: `D` is the free energy between one time ring of length 2L and two rings of length L, at one weight,
with no start at strong coupling. Slow ramps in both directions at two speeds; fit `D + b · (dissipated work)`. `sys` = the full size of the correction at the slower speed.
- Refuted: `Δ - 3σ - sys > 0` and `D(f_(n+1), 4) > δ`. Supported: `Δ + 2σ + sys < 0`. Otherwise undecided.
- Second reading, not a refutation: `Δ + 3.275` (the exact lattice term at weak coupling taken out). If it is above `3σ + sys`, the step passes there only by lattice errors.
- Power: expected `Δ` is -3.3 or lower; planned `σ` 0.45, `sys` 0.3. So a failure is seen only if it is large.
- Side 4 is below the `L₀ ≥ 8` of `TunedStep`. The first true instance, 8 → 16, would take about 60 thread-hours per width for an error of 1, and expects about -1. Not run.
- Control that must fail: `D(f, 8)` against `D(g, 4)` for `g` much further down the orbit (widths 1.82, 1.58). The program must give a positive difference there.
- U(1): the exact constants give `Δ = -1.09 + 1.5 log(κ/κ')`, about -0.98 at 2.75. **U(1) passes at this size, so Test A cannot tell SU(2) from U(1).** The program itself does not work for U(1) in 4D (pilot: 15.4(4) at side 4, expected 10.3; flux gets stuck).

**Test B, larger boxes for the flow coupling.** `s` as in `TN.md`, `NB.md`: `s > 0` is against the inequality. New sizes: N = 12 against 24 (`M = 5`, widths 2.75 and 4.5) and N = 12 against 36 (scale 3, `n = 19`).
Fit `s = s∞ + b/N²` over all N. `s∞`: `c = 0.3`, mean of plaquette and clover. `sys` = the largest of: half their difference; the change when N = 6 is left out; the change from `c = 0.3` to 0.25 (scale 3: to 0.35).
- Refuted: `s∞ - 3σ - sys > 0`. Supported: `s∞ + 2σ + sys < 0`. Otherwise undecided. "Robust" only if the 1/N fit is also below `-2σ`.
- Power: planned `σ` of `s∞` 0.015 to 0.02. Predicted `s∞` -0.166 (2.75), -0.088 (4.5), about -0.15 to -0.3 (scale 3). Good at 2.75 and scale 3, marginal at 4.5.
- Control U(1), width 2.75, N = 12: `Δ ln u` must be above 3σ.

**Added after the planned data of Test A were seen (planned verdict: undecided at both widths; `Δ` = -1.56 ± 0.60 ± 0.44 and -0.99 ± 0.61 ± 0.46).** One extension: 8 more runs per width with ramps twice as slow.
Same criteria, all data in the fit, `sys` from the slowest runs. No further data after that, whatever comes out. The planned verdict is reported as well.
**Test B, `M = 5`: first version void.** The flow step 0.2 copied from Track TN is unstable (limit 0.157) and blows up on 20⁴ and 24⁴. Repeated with step 0.14, same criteria.

## The flow step of older results [computed, read in the code]

The third-order scheme is stable for a step below `2.51/λ`, `λ` the largest mode: 16 in 4D (limit 0.157), 12 in 3D (limit 0.209).

| Program | Largest step | Box, time | Valid? |
|---|---|---|---|
| TN `tn.rs` | **0.2** for `t ≥ 1`, 0.1 below | up to `16⁴`, `t ≤ 2.88` | Yes. Unstable at `N = 12, 16`, but rounding noise (`10⁻⁷`) grows only by `3·10³`. At `N ≤ 8`, `c ≤ 0.3` the step 0.2 is never used |
| S3 `s3.rs` (3D) | **0.2**, same steps | up to `16³`, `t ≤ 5.1` | Stable in 3D, close to the limit. Not rerun; its step error is not measured |
| OS `step.rs`, and RT, TD, which run it | 0.15 | up to `16⁴` | Yes, stable |
| NB `gf.rs` | 0.15 | up to `30⁴` (`36⁴` here) | Yes, stable |
| GF; RM, OL | 0.1; 0.05 | | Yes, stable |
| NM, first version | **0.2** | `20⁴`, `24⁴` | **No.** Void, repeated with 0.14 |

**Reruns on the Mac, `N = 8`, `c = 0.3`, plaquette / clover.** TN row `s5_2.75n`: published 5.322(5) / 5.396(6); same seed here, old step 5.337(12) / 5.413(14), step 0.14 5.341(12) / 5.415(14).
NB row `n = 20`: published 14.60(8) / 14.65(9); old step 14.526(140) / 14.574(141), all steps times 14/15 14.527(140) / 14.574(141). On `16⁴` (width 2.75, equal configurations) steps 0.2 and 0.07 differ by less than `10⁻⁴`.

**A smaller, ordinary step error in TN.** Its step 0.1 at `t < 1` lowers `u` on `8⁴` by up to 0.3% (plaquette, `c = 0.25`). This moves `s` against the inequality. **No verdict in TN changes.** Corrected values, all in `num/flowstep.txt`:

| TN, `M = 5`, width | `s` published → corrected | two-size limit, `c = 0.3` | two-size limit, `c = 0.25` |
|---|---|---|---|
| 8 | -0.031 → -0.012 | (-0.037) → -0.013 | (-0.002) → +0.076 |
| 6 | -0.064 → -0.053 | (-0.038) → -0.018 | (+0.021) → +0.082 |
| 4.5 | -0.077 → -0.071 | -0.054 → -0.040 | +0.015 → +0.055 |
| 3.5 | -0.112 → -0.108 | -0.063 → -0.054 | +0.004 → +0.030 |
| 2.75 | -0.146 → -0.144 | -0.088 → -0.083 | -0.019 → -0.004 |
| 2.25 | -0.159 → -0.159 | -0.092 → -0.090 | -0.024 → -0.018 |

Brackets: not printed in TN, computed from its rows. TN says that at `M = 10` the limits lie between -0.06 and -0.23 for widths 2.25 to 4.5; corrected, -0.02 to -0.23.

## Test B: result [computed]

`s` at `c = 0.3`, mean of plaquette and clover for the limit; `s > 0` is against the inequality. Rows N = 6, 8 (and 10) are from TN and NB; N = 12 is new. The step error of the TN rows is removed.

| Step | N = 6 | N = 8 | N = 10 | N = 12 (plaq. / clover) | `s∞`, σ, sys | Verdict |
|---|---|---|---|---|---|---|
| `M = 5`, width 2.75 | -0.224 / -0.158 | -0.157 / -0.131 | | -0.149(6) / -0.138(7) | -0.118, 0.008, 0.034 | **supported** |
| `M = 5`, width 4.5 | -0.202 / +0.013 | -0.118 / -0.023 | | -0.104(14) / -0.065(18) | -0.054, 0.012, 0.078 | **undecided** |
| scale 3, `n = 19` | -0.283 / -0.266 | -0.199 / -0.199 | -0.168 / -0.172 | -0.170(5) / -0.178(5) | -0.131, 0.008, 0.020 | **supported** |

- **Nothing is refuted. All measured `s` at N = 12 are negative**, at `c = 0.25` too.
- 1/N fits: -0.083(13), -0.032(22), -0.062(14). So the open question of NB (1/N or 1/N² at `n = 19`) no longer decides the sign: both are negative.
- **The fits are not good.** `χ²` for the 1/N² fit is 6.0 (one degree of freedom) at 2.75, 7.8 (two) at scale 3; at 2.75 with `c = 0.25` it is 50. The 1/N fits are worse. `s` is flat from N = 8 or 10 to 12,
  so N = 6 is outside the simple form and the quoted `σ` of the limits is too small. The verdicts rest on the flat values as much as on the fits.
- At 2.75 with `c = 0.25` the poor 1/N fit gives +0.013(9). At 4.5 the predicted value (-0.088) is about the size of the error: no power there, as feared.
- Control U(1), width 2.75, N = 12: `Δ ln u` = +0.073(6) / +0.072(6), tree value 0.077. It fails by 12σ, as it must.
- The first, void data gave "supported" at 4.5 as well. That was the flow instability, not physics.

## Test A: result [computed]

`D(f, 8)`: width 2.25: 7.26(69), 7.66(50), 6.88(31); width 2.75: 10.18(70), 9.71(48), 10.07(36), for ramps of 2000, 8000, 16000 steps. Fit: 7.03(31) and 9.87(35), slope 0.013(27), `χ²` 2.0 for 3 degrees of freedom.
`D(f_(n+1), 4)` = 9.04(13) and 10.79(13), after removing a bias of 0.08 and 0.09.
- **The planned criterion decided nothing** (see above). The verdict at 2.25 needs the extension, which was chosen after seeing the first data. Read it with that in mind.
- The control works: against widths 1.82 and 1.58 on side 4, `Δ` is +4.1 to +9.9, more than 10σ. So the program sees a large failure. A failure below about 1.5 would not be seen.
- Checks: exact 2D values 0.4779, 1.3525 (U(1)), 0.0190 against 0.477(2), 1.353(1), 0.019(1). Side 2 in 4D: 17.41(6), Track TN 17.55(12). U(1) in 4D at side 4 with slow ramps: 10.5(5), expected about 10.3. So the
  remark in the plan that the program fails for U(1) holds only for fast ramps. A U(1) run at side 8 with a useful error was not done.
- Fast ramps bias `D` upward by about 5% of the dissipated work (side 4: 13.3, 12.0, 11.4 for ramps of 100, 400, 1600 steps).

## Next

1. The defect at 8 → 16 needs a better method, or about 60 thread-hours per width for an error of 1.
2. N = 16 against 48 at `n = 19`, to see whether `s` stays near -0.17.
3. A test that U(1) fails at the size used. Without it, a pass on small boxes says little.

Files (`YangMills/TrackNM/num/`): `nm.rs` (Track TN's program with a stable flow, and the ring method), `jobs.sh`, `go.sh`, `go2.sh`, `an_swap.py`, `an_a.py`, `an_b.py`, `flowstep.py`; data `swap_rows.csv.gz`, `flow_g.csv`, `flow_b3.csv`;
output `testA_stage1.txt`, `testA.txt`, `testB.txt`, `flowstep.txt`. Scale 3 uses Track NB's `gf.rs` unchanged. All runs on `littlearch`; highest reading 91 C, once, so the stop rule did not act.
