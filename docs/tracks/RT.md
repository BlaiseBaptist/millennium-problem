# Track RT: referee report on `TunedStep` and `TunedStepAlong`

**No proof refutes either inequality for all constants. Both are constrained.** On paper they are false for `δ ≤ 0`. The numerics say that they are
false for `M ≤ 1` at `L₀ = 8`. For `δ > 0` and `M ≥ 5` I found no fault. Both ask for more than their conclusions.

Files: `YangMills/TrackRT/Main.lean`, `YangMills/TrackRT/num/`, and `MassGap/RefereeTuned.lean` in the other project. Nothing here was proved about the
truth of the inequality for SU(2). Notation: `D` the defect, `f_n` the tuned weights, `N` the number of steps, `κ_n` the target widths.

## 1. Constraints on the constants

| Constraint | Kind | Reason |
|---|---|---|
| `δ > 0` | paper | See below. Both theorems allow `δ ≤ 0`: `TrackTD/Main.lean:249`, `MassGap/TunedAlong.lean:531` |
| `M` above about 1.5 at `L₀ = 8` | numerics, indirect | Crossover, see below |
| A larger `δ` asks for less | Lean, `TunedStep.mono` | So `δ = 0.0385` is the best choice |
| `k₀` does not help at the crossover | Lean + paper | The free steps sit at `κ = β`. `orbit_margin_le`: later margins are at most `M · dens β κ' · (κ - κ')` |
| `k₁` does not help either | Lean, `margin_le_along` | The published slope forces the drop per step to `log 2` (`le_drop`), so at fine spacings only `M` gives slack |

**`δ ≤ 0`.** Every `f_n` has nonnegative character coefficients, so `D ≥ 0`. In the last step both weights are at strong coupling, where
`D(f, L) ≈ c L³ u^(4L)` with `u` the fundamental coefficient (tubes around the short side). The step needs `D(f_(N-1), 2L₀) ≤ D(f_N, L₀)`, so about
`u_(N-1)² ≤ u_N`. But `u_N` is at most about `w/4` (`w = endWidth L₀`, about `5·10⁻⁹`) and at most `(8 u_(N-1))⁴`. So it fails. A cluster expansion
would make this rigorous; it is not in Lean. A very small positive `δ` can fail in the same way.

**Crossover.** Track OS finds that a plain step at `κ ≈ 2.25` coarsens by 7 to 8% more than a factor 2. I measured one tuned step there: `f` is
Track OS's `f_22`, and the tuned step is taken with slack `M`. The table gives `s`, the excess in the logarithm of the length, from the gradient-flow coupling on `8⁴` against `16⁴` at
`c = 0.3`. `s > 0` is against the inequality. Errors are statistical.

| M | 0 | 1 | 2 | 3 | 5 | 10 |
|---|---|---|---|---|---|---|
| plaquette | +0.148(12) | +0.050(16) | -0.045(13) | -0.110(11) | -0.200(12) | -0.329(12) |
| clover | +0.155(13) | +0.055(17) | -0.040(14) | -0.106(12) | -0.195(13) | -0.325(13) |

- `c = 0.35` and `0.4` give the same signs. Interpolating Track OS's data, the least `M` is 1.2 to 1.7 at `κ = 2.25`, 0.4 to 1.4 at 2.51, and undetermined (-0.6 to 1.5) at 2.77.
- Lattice error: `s` for the plain step rose by about 0.05 to 0.08 from `2N = 12` to 16. It may rise further. `M = 2` is therefore not safe; `M = 5` has 0.20 in hand.
- At `L₀ = 8` this step is visible: by Track OS's model, `D(f, 16) ≈ 0.2 > δ`. That is an estimate, not a measurement. From `L₀` of about 10 on, `δ` hides this step and `κ` of about 2.5 and above decides.
- `M` costs only a constant factor in the box, so the theorem survives. Track TD's "`M = 0` is undecided" (`TD.md:97`) is now settled against `M = 0` at this width.
- The same holds for `TunedStepAlong`, since `L₀ = 2, 4, 8` all contain the pair of boxes 8 and 16.

## 2. Edges where I found no fault

- **First steps, fixed boxes, `β → ∞`** (paper + own computation, `cap.py`). `D = (3/2) log κ + log log κ + h(L) + o(1)`, so the sign is that of `h(2L) - h(L)`: -0.53, -0.12, -0.03 at
  `L = 8, 16, 32`, and -7.0, -3.3 at `L = 2, 4`. Good sign. It is `+6.0` at `L = 1`, which both theorems exclude.
- **Free steps.** Width unchanged, box doubled. The change from Wilson to heat-kernel shape also helps.
- **Large boxes, small `n`.** The inequality then compares lengths. The margin is `M` times a density of at least `1/(κ(1+κ))`. The unknown three-loop term has order `1/κ²`, so a large enough `M`
  beats it. Below some `M` of order one the sign is not known.
- **Last steps, `δ > 0`.** Both defects are far below `δ`.
- **Quantifiers.** The constants come before `β`, or before `p` and `N`. As `β` grows, the grid of widths takes every offset, so the inequality is
  tested at every width of order one. "Infinitely many `N`" only chooses offsets. If the coupling drifts without bound in `p`, `TunedStepAlong` fails, but so does `SeedAlongCouplings`.

## 3. Is it T3?

Stronger, as far as I can tell. In Lean:
- `scalingSeed_iff_wilsonLine`: T3 holds if and only if, for some `k₀`, `D(Wilson, 2^N L₀) ≤ δ` at large `β`. This is true for every `M > 0`, `L₀ ≥ 8`, `0 < δ ≤ 0.0385`.
- `orbit_passes_of_tunedStep`: `TunedStep` gives this for **every** `f_n`, not only `n = 0`. `orbit_passes_of_tunedStepAlong` is the same for the other inequality.
- `lastSteps_iff_orbit_passes`: at `δ = 0.0385`, the steps with `n + m + 1 = N`, the only ones that the proof uses, are equivalent to that.

So the extra content is (a) a seed for each `f_n`, `n ≥ 1`, and (b) the small boxes. T3 does not mention the `f_n`, and I found no converse. On paper, `TunedStep` would follow from three
more facts: `D` is a decreasing function of `L/ξ(f_n)` with small lattice errors; `log ξ(f_n)` follows two loops up to `O(1/κ)`; and `M` is large. None of them is standard as a theorem.

## 4. Definitions and notes

No junk value matters. For `M > 0`, `β > 0` the width exists and is unique, so `choose` is harmless. The set of powers contains 0 and is compact. All denominators are positive. `steps` rounds a positive number once `β ≥ 1`.

| Where | Problem |
|---|---|
| `docs/tracks/TD.md:31` | "`κ ≪ √M`: margin close to 100%, close to plain monotonicity" is false below `κ ≈ 0.40`. There the cap `ζ ≤ 8` binds and the weight falls like `κ⁴`, whatever `M` is. Lean: `tune_close`. Harmless for `δ > 0` |
| `docs/tracks/TD.md:85` | "The bound on the width is attained" fails there too. `flow.rs` stops at `κ < 1` and never tested it |
| `TrackTD/Main.lean:261` | `orbit_margin` is about target widths, not the widths of the weights. The docstring does not say so |
| `TrackTD/Main.lean:13` | The docstring lists arguments `G T L₀ δ g κ' m`; the definition has `G T δ g κ' L` |
| `MassGap/TunedAlong.md`, "Couplings too strong at unit scale" | "`drop` is smaller and the margin larger" is true, but at a fixed width the gain vanishes as the spacing does (`margin_le_along`) |

Also: `TunedStep` at `L₀` does not obviously give it at `2 L₀`, because `endWidth` and `N` change with `L₀`. For `OneStep` this is a theorem.

## 5. Recommended weaker form (stated only; Track LB proves it)

For fixed `J`, with `0 < δ ≤ 0.0385` and `M > 0`: for large `β` there are losses `k_n ≥ 0` with `Σ k_n ≤ J`, such that for all `n + 1 ≤ N` and `n + m + 1 ≤ N + J`

`D(f_n, 2^(m+1+k_n) L₀) ≤ max (D(f_(n+1), 2^m L₀)) δ`.

- One loss at each of a few crossover steps covers the measured excess, even for small `M`.
- Keep all `m`. If only the last boxes are kept, the form is equivalent to "every `f_n` passes", which is a seed under a new name.

## Not done

- No direct measurement of `D` at `L ≥ 8`, no continuum limit of `s`, and no numerics for `L₀ > 8`.
- The tuned step was applied to a plain orbit, not to a fully tuned one.
- The case `δ ≤ 0` is not in Lean.
- I did not check the published existence theorem or the proofs in the files that these two import.

Checks: `scripts/audit TrackRT` passes with 25 declarations. The four theorems of `RefereeTuned.lean` use only `propext`, `Classical.choice`, `Quot.sound`. Rerun the numerics with `num/crossover.sh`, `num/crossover.py`, `num/cap.py`.
