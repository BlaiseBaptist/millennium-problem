# Track HT: does a box heal a rough boundary?

Numerical evidence only. Nothing here is proved. Program: `YangMills/TrackHT/num/heal.rs` (Rust, no dependencies).
Sections 1 and 2 were written before any run of parts B and C.

## 1. Set-up

- SU(2), Wilson action, torus of extent `(Nc + 1) D`. Cells have side `D`. A link belongs to the cell of its base site, as in `linkCell`.
  The cells with a coordinate 0 are the outside: their links are fixed. The other `Nc⁴` cells are the box.
- One unit is one heat-bath sweep and 3 or 4 overrelaxation sweeps.
- **The `-1` pattern.** On the outside layer next to a face with normal `a`, the links in direction `a+2` are `-1` where the coordinate
  `a+1` is odd. All plaquettes in the plane `(a+1, a+2)` of that layer are then `-1`. `face`: one face. `all`: eight faces.
- **Pin.** The links along the face with base in a cube of side `s` are multiplied by `exp(iφσ_a)`, with `φ = π/2` unless stated.
- **Response.** Colour tensor `Σ v vᵀ` of the vector parts `v` of the links along the face, first box layer, in the block of side 2 at the
  opposite corner. `r` is the probability that its largest diagonal entry is the pinned axis. No influence gives 1/3. By colour symmetry
  the influence is at least `I = (3r - 1)/2`. For boundaries without the symmetry, `I = P(axis 1 | pin 1) - P(axis 1 | pin 3)`.

**Roughness of a cell** (`s_p = 1 - ½ tr U_p`)

- `R1 = β Σ s_p`. The excess is taken over the same box with a trivial boundary, or over the thermal mean, as stated.
- `R2 = β Σ s_p` after 0.1-stout smearing of the whole torus, with `round(10 (D/2)²)` steps: flow time 1.0, 2.3, 4.0 for
  `D = 2, 3, 4`. For the outside, the box is filled with trivial links first.
- `R3 = β Σ max(0, s_p - ½)`. It counts strong defects only.

For the outside, R1 and R3 use the plaquettes with fixed links only. For the box they use those with at least one dynamic link.

## 2. Criteria, fixed in advance

**B.** `Δh(d)` is the mean roughness at distance `d` cells from the face, minus the same with a trivial boundary. `H` is the roughness of an outside
cell on a rough face, minus the trivial one. `ρ` is the mean of `Δh` over the box, divided by `H`. It estimates `Σ c_j`. For a given roughness the
test **passes** if, for every boundary and `D`:

1. `Δh(2)/Δh(0) ≤ 1/4`, within two errors, on the side of the rough face;
2. `ρ + 2σ < 1`;
3. `ρ` at `D = 4` is not above `ρ` at `D = 2` by more than two errors.

It **fails** if `ρ - 2σ > 1` for some boundary, or if 3 fails and the trend passes 1. Otherwise it is undecided.

**C.** A roughness **passes** if there is a `K` above the 99% quantile of thermal cells such that every tested boundary whose cells all have roughness
at most `K` has `I < 0.1` within two errors. It **fails** if a boundary within the thermal 99% quantile has `I - 2σ > 0.1`. The whole repair is
plausible only if one and the same roughness passes B and C.

**Amendment after part A, before any run of B or C.** `I` is replaced by `|I|`. Part A showed that a pin can make the layer avoid the pinned axis
(`r` near 0). That is influence too, and the definition above missed the sign. The list of B runs was also cut to fit the time limit: `D = 3, 4` have
two seeds, `β(D=2) = 4` has `D = 2` only, and `thermalall` is not run at `D = 4`.

**After B and C** a supplement was run (thinned patterns, weak pins, flow roughness of the faces). It was designed after seeing the results, so it is
exploratory. The criteria were not changed.

## 3. Validation

- Plaquette on `8⁴`: 0.24307(21) at `β = 1`, 0.60327(36) at 2.3, 0.65265(36) at 2.5. At `β = 1` strong coupling gives
  `u + 4u⁵ = 0.2434` with `u = I₂(1)/I₁(1) = 0.2402` (one plaquette, plus the four cubes on it), up to higher orders. That is 1.5σ away. The other two agree with the usual values 0.602 and 0.652, quoted from memory, not looked up.
- Heat-bath distribution against Bessel functions at six couplings: deviations -1.6, -0.5, -0.2, 2.8, 0.1, -1.8 σ.
- Fixed boundary (`face`, Haar): heat bath with overrelaxation against an independent Metropolis update, nine means, largest deviation 1.7σ.
- Detailed balance with fixed boundary: nine antisymmetric correlations `E[f(U)g(U') - g(U)f(U')]`, all within 1.0σ of 0.

## 4. Part A: the response is real

`r`, face pattern, pin of side `s` with its corner at offset `o` from the edge. Eight runs per entry: four cold, four hot, two pinned axes. No influence
gives 0.333.

| `β`, `L` | `s` | `o = 0` | `o = 1` |
| --- | --- | --- | --- |
| 20, 8 | 1 | 0.310(32) | 0.676(21) |
| 20, 8 | 2 | 0.730(27) | 0.085(9) |
| 20, 8 | 3 | 0.044(6) | 0.781(20) |
| 20, 8 | 4 | 0.086(9) | 0.922(7) |
| 20, 8 | 5 | 0.964(4) | 0.965(5) |
| 20, 12 | 2 / 3 / 4 | 0.594(64) / 0.066(21) / 0.066(19) | |
| 40, 8 | 2 / 3 / 4 | 0.896(16) / 0.007(2) / 0.013(6) | |

- The referee's numbers for `s = 2` are reproduced at `L = 8` (0.763, 0.706 at `β = 20`; 0.930, 0.935 at `β = 40`). At `β = 20`, `L = 12` mine is lower:
  0.594(64) against 0.78, 2.9σ. The runs there scatter much, so the error is itself uncertain.
- Cold and hot starts agree, except at `β = 20`, `L = 8`, `s = 2`, `o = 0`: 0.785(29) and 0.676(24), 2.9σ. Slow modes may be left.
- **Side 3 does respond.** The layer *avoids* the pinned axis (0.044), and moving the pin by one step turns this into 0.781. So the effect depends on how the pin
  sits on the alternating pattern, not on the side alone. A test that looks only for `r > 1/3` misses it.
- For `s = 3, 4` there is no loss from `L = 8` to 12. For `s = 2`, `I` goes from 0.60(4) to 0.39(10): not decided.

## 5. Part B: healing

Coupling: `β = 2.30, 2.461, 2.576` for `D = 2, 3, 4` (fixed cell size by the two-loop formula), and `20, 20.15, 20.26` in the same way. `β = 4` for
`D = 2` only. Box of `5⁴` cells. Three runs per entry for `D = 2`, two for `D = 3, 4`.

`ρ` (statistical errors are at most 0.002 for R1):

| Boundary | R1, `β ≈ 2.3-2.6`, D = 2 / 3 / 4 | R1, `β ≈ 20` | R2, `β ≈ 2.3-2.6` |
| --- | --- | --- | --- |
| one face `-1` | 0.056 / 0.049 / 0.049 | 0.044 / 0.041 / 0.040 | 0.003 / 0.000 / 0.000 |
| all faces `-1` | 0.323 / 0.204 / 0.181 | 0.235 / 0.157 / 0.151 | 0.036 / 0.004 / 0.001 |
| Haar | 0.180 / 0.105 / 0.072 | 0.148 / 0.087 / 0.061 | 0.220 / 0.184 / 0.181 |
| abelian | 0.577 / 0.325 / 0.222 | 0.437 / 0.255 / 0.180 | 0.146 / 0.039 / 0.015 |
| thermal | 0.200 / 0.097 / 0.063 | 0.117 / 0.064 / 0.046 | 0.92(7) / 0.71(12) / 1.00(27) |
| thermal, one face `-1` | 0.150 / 0.087 / 0.062 | 0.051 / 0.045 / 0.042 | 0.43(4) / 0.83(6) / 1.18(20) |
| thermal, all faces `-1` | 0.242 / 0.154 / not run | 0.228 / 0.151 / not run | 0.45(2) / **2.57(10)** / not run |

- **The roughness falls within one cell.** For R1 on one `-1` face, `Δh` at `β = 2.3` is 15.8, 0.27(9), -0.06(5) at distances 0, 1, 2; at `β = 20` it is
  108.5, 0.07(7), 0.05(10).
- **R1.** Criteria 2 and 3 hold everywhere. The largest `ρ` is 0.58. Criterion 1 fails as written for "thermal, one face": 0.345, 0.29, 0.275 at the lower
  couplings. The reason is the baseline: the other seven faces are thermal, not trivial. Against the thermal box the ratio is 0.007(7), 0.012(1), 0.02(2).
  I count this as **undecided by the letter**, and as healing in substance.
- **R2 fails** (criterion 2: `ρ = 2.57(10)`; criterion 3: rise to 1.18(20)). Thermal noise on the `-1` pattern makes the flow remove most of it, so the boundary
  looks smooth (`H = 2.2`), while the box has an excess of 5.6 per cell. That is a bounded amount, which the constant `C` of the drift
  condition could absorb. So this refutes the ratio test for R2, not the drift condition.
- **R3 fails.** The abelian boundary has R3 = 0 but gives an excess of 9.4, 30, 68 in the next cell for `D = 2, 3, 4`. No `c_j` can account for that, and the
  constant would grow with `D`.
- **R1 has a uniformity problem.** Its thermal mean per cell is 88, 425, 1321 for `D = 2, 3, 4`, about `D⁴`. So `C` is not uniform in the spacing unless the
  mean is subtracted. The excess fluctuates by about `D²`. The mean of R2 is 2.3, 1.7, 1.4: uniform.
- One thermal run at `D = 4`, `β = 20.26` has an R2 lump inside (up to 4.0 per cell, against 0.1). It may be a topological object or poor equilibration from the cold start. The
  R2 value `ρ = 2.9(2.4)` there means nothing.

## 6. Part C: order at moderate roughness (`β = 20`, `D = 2`, `L = 8`)

Four boundaries per entry. `|I|` is the largest change of the three axis probabilities when the pin changes from axis 1 to 3. This maximum has a noise level of about
0.02. "Largest cell" is the largest R1 on the face without the pin. Pin `φ = π/2`.

| Boundary | Largest cell | `\|I\|`, mean and range |
| --- | --- | --- |
| thermal | 70 | 0.01 (0.00 to 0.03) |
| diluted at random, `q ≤ 0.5` | 370 to 560 | 0.02 (0.00 to 0.05) |
| `q = 0.6` / `0.7` / `0.8` / `0.9` | 560 | 0.08 / 0.09 / 0.20 / 0.37 (at 0.9: 0.06 to 0.75) |
| full pattern | 560 | 0.63 |
| full pattern, links also shaken by angle 0.1 / 0.2 / 0.3 | 580 / 640 / 740 | 0.04 / 0.02 / 0.01 |
| full pattern times thermal links | 605 | 0.01, 0.01, 0.00 and **0.79** |
| *thinned, half of the columns* | 400 | 0.53 |
| *thinned, half of each column* | 280 | 0.55 |
| *thinned both ways* | **200** | 0.44 |

(*Italics*: supplement.)

- Random dilution kills the response at `q` about 0.6 to 0.8. **Regular thinning does not**: a face with every cell at R1 ≤ 200 still orders.
- With the weak pin `φ = 0.3` both boundaries of a pair stay below the same `K`. Then `|I|` is 0.005 for thermal faces (cells ≤ 99), 0.13(4) for the pattern thinned
  both ways (≤ 200), 0.10(1) for half columns (≤ 280), 0.59 for half of the columns (≤ 400).
- Thermal cells in equilibrium: R1 has mean 73, 99% quantile 91, maximum 107. So **`K` must lie between about 91 and 200**. The factor is only about 2.
- The `0.79` is a near tie of two axes: the mean colour shares move by 0.09 only. It is still influence in the sense of the definition.
- R2: thermal 99% quantile 0.21; the ordering patterns have 250 to 660. R3: thermal 0; the ordering patterns have 127 or more. Both separate well at `β = 20`.
- `r` for the full pattern at `β = 2.5, 4, 6, 8, 10, 14`: 0.327(4), 0.330(12), 0.385(10), 0.424(27), 0.481(36), 0.601(46). No order at couplings used in practice.

## 7. Verdict

| | B | C |
| --- | --- | --- |
| R1 (action) | undecided by the letter; heals in substance; not uniform without subtraction | pass, with a narrow window |
| R2 (flow) | fail | pass |
| R3 (defects) | fail | pass at `β = 20` only as tested |

**No candidate passes both parts, so the test does not show the repair to be plausible.** Nor does it refute it: healing is fast, and typical boundaries do not order. The best
candidate is R1 with the thermal mean subtracted.

**Against the criterion of `Excursion.md`.** It needs `K/B` of about `R^48`. The window seen here is a factor of about 2. The cost of a `-1` pattern grows like
`β` and thermal R1 does not, so the window should widen as `β` grows, but only slowly. The `h` proposed there was not tested. The thinned patterns support the worry of
`RefereeExcursion.md` section 2 about sparse patterns.

## 8. Weaknesses

- Part C is at one coupling and `D = 2`, with `L = 8` and a few runs at 12. Sparser regular patterns were not tried, so the upper end of the window may be below 200.
- Order behind a strong abelian face was not tested. `Excursion.md` calls it the dangerous case.
- `ρ` estimates a sum of coefficients for five kinds of boundary, not the supremum over all.
- The influence is a lower bound, read from one observable. Boundary noise can saturate the "largest axis" and hide influence; the colour shares agree with it here.
- Two or three seeds in B, four boundaries in C. The `D = 4` thermal boundaries had only 40 units of equilibration from a cold start.
- At `β = 2.3` to `2.6` the two-loop formula is not accurate.

## 9. Reproduce

`rustc --edition 2021 -O -C target-cpu=native -o /tmp/ym-heal/heal heal.rs`, then `xargs -L1 /tmp/ym-heal/heal < jobs_A.txt > A.csv`, and the same for `BC` and `S`.
Tables: `response_mean.py`, `healing.py`, `response_pairs.py`, `thermal_baseline.py`. Running time about 62 minutes on two threads.
