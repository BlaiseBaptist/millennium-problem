**Verdict: undecided.** The U(1) control (massless, `β = 2`) does not separate from SU(2) at `β ≥ 2.3` on the same boxes. **The mass gap is not proved.**

# Track CP: can two typical boundaries be coupled?

Numerical evidence only; simulation is never proof. Program: `YangMills/TrackCP/num/couple.rs` (Rust, no dependencies).
Sections 1 to 3 were written before the main runs, after short tests of the program.

## 1. The number

- SU(2), Wilson action, `β = 4/g²`. Cells of side `D`. A link belongs to the cell of its base site (`linkCell`). The box has `n⁴` cells, `n = 2R + 1`.
- By translation, the clause of `GradedContracts` for typical pairs, without the roughness term, is `ρ(n) = n⁻⁴ ∑_y ∑_z k(y,z) ≤ 1 - δ`. `y` runs over the outside cells, `z` over the box.
- About `4n³` cells `y` lie below a face, `4n³` above one, and `12n²` at edges. If `χ = ∑_z k(y,z)` stays finite, then `ρ(n) ≈ 4(χ_below + χ_above)/n`, plus `12χ/n²`. So **the clause for typical
  pairs is the statement that `χ` is finite**, and the box needed is about `n* = 4(χ_below + χ_above)`.
- Below and above differ, because a link belongs to its base site.

## 2. Method: total variation instead of coupled dynamics

- Boundary pair: a thermal torus. The cell `y` is drawn twice from equilibrium given the rest of the outside. So both boundaries are typical.
- `G = S_V - S_U` involves only the plaquettes between `y` and the box. For a set `A` of cells, the two laws restricted to `A` have density ratio `E_U[e^G | ξ_A]`, up to a constant.
- With the law at the midpoint action `(S_U + S_V)/2`, and `F = E[G | ξ_A]`, the ratio is `e^F` up to third order in `G`. The variance `s²` of `F` comes from two inner averages with `A` frozen, so inner noise does not bias it.
  Then `TV(A) ≈ erf(s/√8)`. This is concave in `s²`, so the mean over pairs is at most its value at the mean of `s²`.
- `a(q)` is the total variation on all box cells with squared distance above `q` from `y`, in cell units.
- **Upper bound.** One coupling attains `P(some difference beyond q) = a(q)` for all `q` at once (Goldstein's maximal coupling, quoted from memory). So `χ ≤ χ_up = ∑_z a(q_z)`, `q_z` the last level below `z`.
- **Lower bound.** Disjoint sets of cells need at least the sum of their total variations. By the Markov property a full layer around `y` has the same total variation as everything beyond it.
  So for every coupling `χ ≥ χ_low = ∑ a` over disjoint layers.
- **Gauge.** `F` is a gauge invariant function, and each conditional law contains the random interior gauge. So the optimal coupling is included, and it compares links, as the Lean clause does. No gauge fixing is needed.
- The coupled heat bath of the task is run as well: maximal coupling per link, common random numbers followed by one maximal sweep, each with and without a gauge repair.
  The repair is legitimate: a random interior gauge transformation, common to both copies, restores both laws and keeps equal links equal.

## 3. Criterion, fixed in advance

At one `(β, D)` the clause for typical pairs is **seen** if

1. *decay:* `a(q)` fits `C e^(-d/ξ_a)`, `d = √q`, on the levels with `s²` above two errors, with `ξ_a` below 1.5 cells;
2. *finite sum:* the fitted tail beyond the last level is less than 1/3 of `χ_up`.

**Supported** overall needs also:

3. *box size:* at `β = 2.3`, `D = 1`, the values of `a(q)` for `n = 4, 6, 8, 10` agree within two errors at the levels used;
4. *scaling:* the physical size `n* D a√σ` agrees within a factor 1.5 for cells of about equal physical size: `(β, D) = (2.3, 1), (2.5, 2)`, and `(2.2, 1), (2.4, 2), (2.5, 3)`;
5. *control:* U(1) at `β = 2` (massless phase) fails 1 or 2 with the same analysis, and U(1) at `β = 0.5` passes.

**Not supported:** `χ_low` grows with the box without saturating, or `n* D a√σ` grows by more than 2 from coarse to fine in both groups of 4. **Undecided** otherwise.
Contraction is called *direct* if `ρ(n) < 1` at the simulated `n` itself, and *extrapolated* if it uses `n*`.

**Amendment during the main runs, before any U(1) result was seen.** `Infrared.md` section 2 proves that in every gauge theory, gapped or not, one observable tested against one shell has small influence at some shell.
So a small influence of one cell is weak evidence by itself. Control 5 is therefore made stricter:

- U(1) at `β = 2` is run on **every box type used for SU(2)**: `(D, n) = (1, 4), (1, 6), (1, 8), (1, 10), (2, 5), (3, 4)`, with the same levels, statistic and analysis. `β = 1.2` (massless, nearer the transition at about 1.01) and `0.9` (confined) are added on `(1, 8)` and `(2, 5)`.
- The SU(2) result counts as evidence for contraction only on boxes where U(1) at `β = 2` **clearly fails**: it fails 1 or 2 there, and its decay rate is below that of SU(2) by more than two combined errors.
- If U(1) passes on the same boxes, the test does not discriminate, and the verdict is **undecided** whatever SU(2) does.

## 4. Verdict: undecided

**The test does not separate SU(2) at weak coupling from massless U(1).** On the same boxes, U(1) at `β = 2` gives the same decay as SU(2) at `β = 2.3` to `2.5`, within errors, and it even passes criteria 1 and 2 on some of them.
By the rule fixed in the amendment, the SU(2) numbers at `β ≥ 2.2` are **not evidence for contraction**. They are not evidence against it either.

- **Largest `β` with contraction seen and a failing control:** `2.0`, at `D = 1`, `n = 8`, extrapolated. The control fails there only narrowly for `y` below (tail 0.34 of the sum, limit 0.33). This is at or below the crossover, not the scaling region.
- **Direct contraction** (`ρ(n) < 1` at the simulated `n`): never shown, not even at `β = 0.5`, where the upper bound is `n* ≈ 10` with `n = 8`.

| Criterion | Result |
| --- | --- |
| 1, 2 at `β ≥ 2.3` | 1 holds wherever there is a fit. 2 fails in most cases: the tail is 1/3 to 2/3 of the sum |
| 3 box size | `n = 6, 8, 10` agree. `n = 4` is lower (`y` below, `q = 3`: 0.086(10) against 0.228(41)), so it fails as written |
| 4 scaling | first group 154 and 162: holds. Second group 138, 237 and no fit: not met |
| 5 control | **fails**: U(1) at `β = 2` is not clearly different |

## 5. SU(2) and U(1) side by side

`s²(q)`: variance of the log density ratio, on cells beyond squared distance `q`. The last column is the difference of the decay rates of `s²`, in combined errors. `n = 8`, `D = 1`, unless stated.

`y` **above** the box (less noise):

| | `s²(2)` | `s²(5)` | `s²(12)` | `s²(2)/s²(12)` | `ξ_a` | `χ_up` + tail | Rate minus U(1) `β=2` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SU(2) 1.5 | 0.0078(9) | 0.0000(1) | 0.0000(1) | | 0.21 | 2.2 + 0.0 | +8.5σ |
| SU(2) 2.0 | 0.115(12) | 0.0072(9) | 0.0004(2) | 317 | 0.60 | 10.4 + 1.5 | +6.4σ |
| SU(2) 2.2 | 0.170(19) | 0.029(4) | 0.0010(3) | 171 | 0.86 | 19.3 + 10.7 | +3.4σ |
| SU(2) 2.3 | 0.123(15) | 0.030(4) | 0.0026(4) | 48 | 1.09 | 19.2 + 23.4 | +1.2σ |
| SU(2) 2.4 | 0.120(12) | 0.031(5) | 0.0046(7) | 26 | 1.28 | 20.1 + 40.8 | 0.0σ |
| SU(2) 2.5 | 0.123(14) | 0.029(5) | 0.0047(8) | 26 | 1.25 | 19.3 + 37.4 | +0.1σ |
| SU(2) 6 | 0.097(10) | 0.024(3) | 0.0040(5) | 24 | 1.29 | 18.9 + 38.6 | -0.1σ |
| U(1) 0.9 (confined) | 0.033(6) | 0.0011(3) | 0.0000(1) | | 0.48 | 4.7 + 0.2 | |
| U(1) 1.2 | 0.035(8) | 0.0075(19) | 0.0012(2) | 29 | 1.22 | 10.0 + 18.8 | |
| **U(1) 2.0** | 0.021(6) | 0.0053(14) | 0.0008(3) | 28 | 1.27 | 7.9 + 17.0 | |

All boxes, `χ_up` + fitted tail. "pass" means criteria 1 and 2 both hold:

| `D`, `n` | `y` | SU(2) | U(1) `β = 2` | Rate difference |
| --- | --- | --- | --- | --- |
| 1, 4 | below / above | `β=2.3`: 25.4+5.3 pass / 15.9+11.3 fail | 26.0+2.7 **pass** / 7.6+4.0 fail | -1.1σ / -1.4σ |
| 1, 6 | below / above | `β=2.3`: 37.9+31.0 fail / 19.8+26.2 fail | 30.3+10.4 **pass** / 9.9+11.4 fail | -1.2σ / -0.6σ |
| 1, 8 | below / above | `β=2.3`: 38.6+23.4 fail / 19.2+23.4 fail | 38.5+19.8 fail / 7.9+17.0 fail | -0.3σ / +1.2σ |
| 1, 10 | below / above | `β=2.3`: 39.4+30.1 fail / 19.1+21.7 fail | 40.6+27.5 fail / 9.3+16.5 fail | -0.3σ / +1.5σ |
| 2, 5 | below / above | `β=2.5`: 44.4+15.1 pass / 25.9+22.0 fail | 56.9+11.0 **pass** / no fit | -0.8σ / - |
| 3, 4 | below / above | `β=2.4`: 24.5+0.8 pass / 20.0+2.0 pass | 57.0+22.1 **pass** / no fit | +1.0σ / - |

- The test does see confinement at strong coupling: U(1) at 0.9 and SU(2) up to 2.0 decay much faster than massless U(1).
- SU(2) at `β = 2.4, 2.5` equals SU(2) at `β = 6` here. So the boxes see only the short-distance, gluon-like regime. The reach is about 3.5 lattice steps at `D = 1` and 6 at `D = 2`, which is about `0.7/√σ` and `1.1/√σ` at `β = 2.5`.
- For a power law `χ_up` has no finite value. The exponential tail in the U(1) rows is then wrong, and nothing in these data tells us that it is right for SU(2). **So `n*` at `β ≥ 2.2` must not be read as a box size that works.**
- This agrees with `Infrared.md` section 2: a small influence at some distance comes for free in every theory. The sum over `z` is what matters, and it is decided by the tail, which was not reached.

## 6. What the numbers still say

**Boxes must be fairly large, whatever the coupling.** `χ_low` holds for every coupling and saturates with `n`. From it, a box needs at least about `n = 4(χ_low,below + χ_low,above)` cells per side:

| `β` | 2.2 | 2.3 | 2.4 | 2.5 |
| --- | --- | --- | --- | --- |
| `D = 1` | 7.8 | 7.6 | 7.2 | 7.7 |
| `D = 2` | 11.1 | 11.5 | 11.6 | 12.2 |
| `D = 3` | | 12.3 | 13.1 | 13.7 |

So `R` is at least about 4 to 6 for typical boundaries. These are estimates, not rigorous bounds.

**Coupled heat bath: upper bound useless.** Mean number of differing cells out of 1296 (`n = 6`, `D = 1`), maximal coupling per link:

| `β` | 0.1 | 0.2 | 0.3 | 0.5 | 1 | 2.3 |
| --- | --- | --- | --- | --- | --- | --- |
| differing cells | 0.3 | 1.7 | 298 | 819 | 1219 | 1291 |

Gauge repair changes this by at most about 1%. Common random numbers with one maximal sweep are worse at small `β` (273 at 0.1). At `β = 0.5` the true influence is confined to the nearest cells, so this is a defect of the dynamics.
Equal and independent starts agree.

**Rough boundaries** (`β = 2.3`, `D = 2`, `n = 5`, 7 to 14 pairs). `s²` for `y` below at `q = 3`, and above at `q = 2`:

| | thermal | full `-1` | sparse `-1` | abelian, flux 1/6 |
| --- | --- | --- | --- | --- |
| below, `s²(3)` | 0.43(7) | 0.04(2) | 0.17(4) | 0.51(9) |
| above, `s²(2)` | 0.57(7) | 0.26(3) | 0.68(11) | **1.53(20)** |

The `-1` patterns do not raise the influence here. The abelian face raises `s²` by about 2.7 for `y` above. This is at a coupling where `HT.md` finds no order, so it says nothing about large `β`.

## 7. Validation

- Plaquette, `8⁴`: SU(2) 0.24328(22), 0.60282(63), 0.65281(48) at `β = 1, 2.3, 2.5`, as in `HT.md`. U(1) 0.5858(12) at `β = 1`.
- Midpoint action: heat bath with overrelaxation against Metropolis, eight means (SU(2) and U(1)), largest deviation 1.3σ. No separate detailed balance test was run; the update is the one tested in `HT.md`, with a changed staple.
- Midpoint rule against the exact difference `E_V F - E_U F` with three Gauss points: 2.893(44) and 2.841(94); 0.482(24) and 0.533(27); 0.015(13) and 0.021(6); 0.011(6) and 0.020(2). The last two may show a small upward bias from the start of the inner runs.
- Coupled copies against each copy alone, six means: they differ by at most 0.034 on values from 0.7 to 1.5. No error was computed for the coupled means.

## 8. What the data cannot show

- **Box sizes.** The boxes have at most 10 cells per side (`D = 1`), 5 (`D = 2`) and 4 (`D = 3`). The lower bound already asks for about 7 to 14. At `β ≥ 2.2` only `n = 8` and `10` at `D = 1` are above it, barely; the boxes for `D = 2, 3` are too small to contract by this estimate. Every `n*` is an extrapolation.
- **Distances.** The last level is `q = 12, 8, 5` for `D = 1, 2, 3`: 3.5, 5.7 and 6.7 lattice steps. An exponential and a power law both fit there. The data cannot show that the sum `χ` is finite.
- **The coupling.** `χ_up` belongs to one coupling, optimal for each distance but not for the number of differing cells. It is an upper bound only. A large or growing `χ_up` is no evidence against the clause.
- **The clause itself.** Nothing here concerns untypical boundaries, the roughness term, or uniformity in the spacing.

## 9. Weaknesses

- **The reach is too short to tell a gap from a power law.** This is the main one. A useful run needs `s²` at distances of 2 to 3 `/√σ`, where it is far below the noise reached here.
- `D = 2, 3` have 12 to 14 pairs per type at `β ≥ 2.2` and fewer below. U(1) with `y` below has large errors, so "within errors" is a weak statement there.
- The erf formula assumes a Gaussian `F`. Outer samples are correlated. The mean over pairs is replaced by an upper bound.
- `χ_up` counts all cells up to the farthest difference, so it may be far too large. The true optimum lies between `χ_low` and `χ_up`, a factor of 20 or more.
- `y` sits at the middle of a face. Edges and corners were not measured.
- Only typical pairs were tested. The clause is for all pairs, with an error linear in the roughness. It also asks for uniformity in the spacing.
- String tensions `a√σ = 0.47, 0.369, 0.266, 0.188` at `β = 2.2` to `2.5`, and the U(1) transition at about 1.01, are from memory.

## 10. Reproduce

`rustc --edition 2021 -O -C target-cpu=native -o couple couple.rs`, then each line of `jobs.txt` and `jobs_u1.txt` as arguments, output joined to `tv.csv`. Jobs stop by time, so the number of pairs depends on the machine.
`python3 analyse.py tv.csv > tables.txt`, then `python3 compare.py`. `chains.csv`, `chains_check.csv`: mode `couple`. About 70 minutes on five threads of `littlearch`, highest temperature 87 C.
