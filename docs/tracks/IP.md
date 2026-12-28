# Track IP: the step inequality by interpolating the plaquette moving

Status: **the route is dead as a source of a sign, for `OneStep` and for the bounded-loss form, at `b = 2` and `b = 3`.** The identity behind it is exact and proved.
The sign it needs fails between the end points (numerics and a paper argument, not a Lean refutation). The integrated sign is the step inequality itself, so nothing is gained.
`OneStep`, `StepLoss` and `StepTo 3` are not refuted by this. They stay open.

Files, in import order: `YangMills/TrackIP/{Glue,Decimate,Interp,Main}.lean`; numerics `num/{interp,gauss}.rs`, raw output `num/results.txt` (part of the runs; the others are only in the tables here).
`scripts/audit TrackIP`: 182 declarations, axioms only `propext`, `Classical.choice`, `Quot.sound`.

## Set-up

Weights `f^(a_p)` on the fine box, `a_p = 1 + s(ζ-1)` if both coordinates transverse to `p` are even (receiving), `1 - s` otherwise (moved). `D_s` is the defect, `V = Σ v_p log f(U_p)`,
`v_p = da_p/ds`. Then `D_0 = D(f, 2L)`, `D_1 = D(Tf, L)`, and
`dD/ds = 2⟨V⟩_half - ⟨V⟩_full`, `d²D/ds² = 2 Var_half V - Var_full V`. **Sign needed: `∫₀¹ dD/ds ≥ 0`.**

## Proved (Lean)

| Statement | Where |
|---|---|
| `glue_four`: the four interior links of all blocks integrate to `g^{*4}` of the outer loops | `Glue.lean:138` |
| `endpoint`: **after the moving, the decimation is exact in 4D**, every group, every even box. Left open in Track F | `Decimate.lean:349` |
| `DI_zero`, `DI_one`: the end points, real power `ζ` | `Interp.lean:205`, `:214` |
| `hasDerivAt_slope`: the second-order formula | `Interp.lean:232` |
| `defect_sub`: `D(Tf, L) - D(f, 2L) = ∫₀¹ dD/ds` | `Interp.lean:241` |
| `slope_zero`: at `ζ = 4` the first order at `s = 0` vanishes, every group and box | `Interp.lean:312` |
| `oneStep_iff`: `OneStep δ L₀ A ↔ SlopeIntegral δ L₀ A` | `Main.lean:71` |
| `stepLoss_iff`: the same for `StepLoss 2` | `Main.lean:154` |
| `oneStep_of_slopeSign`: the pointwise sign would suffice | `Main.lean:90` |
| `slope_neg_of_dip`, `slope_lt_of_dip`: a dip of depth `c` at `s` forces a slope below `-c/s` | `Main.lean:106`, `:118` |
| `noSeed_slope_neg`, `z2_slope_neg`: no seed, no sign; ℤ₂ at every `β ≥ 1` | `Main.lean:169`, `:187` |
| `trace_sign_neg`, `trace_sign_pos`: positive transfer matrix, symmetric insertion: both signs of `2Var(n) - Var(2n)` occur | `Main.lean:215`, `:225` |

The Lean end point and `stepLoss_iff` are for `b = 2`. `b = 3` was only simulated. The ℤ₂ statement is about any sequence of powers that ends at strong coupling; plain Migdal-Kadanoff does not end there for ℤ₂.

## Why the sign fails

Paper, leading order. Let `x = (1-s)κ` be the coupling of the moved plaquettes, of order one, with the receiving ones stiff.
- `b = 2`: the receiving weight is `4κ - 3x`, so after gluing the coarse coupling is `κ - (3/4)x + h(x)`. The moved plaquettes give back stiffness only through a full `2 × 2` tile parallel to the
  coarse plaquette, so `h(x) ≈ 8 (I₂(x)/I₁(x))⁴ = O(x⁴)`: 0.03 at `x = 1`, about 0.3 at `x = 2`. **The coupling dips by about 0.7 to 1.2.**
- `b = 3`: `κ - (8/9)x + O(x⁹)`. The dip is larger.
- The two ends differ by 0.0075 (`b = 2`) or 0.112 (`b = 3`). So the sign of the integral is what is left of two terms about 10 to 150 times larger.
- The cause is that a weakly coupled plaquette loses its stiffness before its share has reached the receiver. No group property enters: U(1) and ℤ₂ dip too.

## Second order at `s = 0`

- Strong coupling (tubes, fine time length `M`): `D_s ∝ ½[((1+3s)(1-s))^(2M) + (1-s)^(4M)]`. Second derivative `16M² - 12M > 0`; but `D_s → 0` at `s → 1` at this order, so the sign fails near `s = 1`. `δ` hides this.
- Gaussian, fixed box, `β → ∞` (`gauss.rs`, exact sums, torons left out), per colour: -1.72, +7.80, +4.88, +2.44, +0.90, +0.48 at `M = 2, 4, 6, 8, 12, 16`, about `124/M²`. Good sign for `M ≥ 4`, but a lattice
  error, the same for every group.
- Monte Carlo, `β = 2.4`: `-56(27)` at `M = 2`; undetermined at `M = 4`.
- The `1/κ` term at large `M`, the first that sees the group, was not computed.

## Numerics (evidence only; statistical errors from 20 bins, no autocorrelation study)

`dD/ds`, SU(2). `n = 0` is Wilson.

| b | boxes | weight | most negative slope | Rest of the curve |
|---|---|---|---|---|
| 2 | 1 → 2 | Wilson 2.4 | -17.6(4) at `s = 0.3` | dip 6.1(4) |
| 2 | 2 → 4 | Wilson 2.4 | -38.6(88) at 0.2; second seed -26.3(39) at 0.15 | `D` falls by 6.3(21), then ends 8.5(28) above `D_0` |
| 2 | 2 → 4 | Wilson 2.5 | -46.2(50) at 0.3 | +58.9(58) at 0.7 |
| 2 | 2 → 4 | `f_1`, `β = 2.4` | -38.3(61) at 0.3 | |
| 2 | 2 → 4 | `f_22`, `κ = 2.25` | **none seen**: 3(5), -1(5), 12(5) at 0.15, 0.25, 0.35 | |
| 2 | 2 → 4 | Wilson 4 | **none seen**: 5(4), 12(5) at 0.6, 0.7 | lattice errors help at a small box |
| 3 | 1 → 3 | Wilson 2.4 | -26.4(33) at 0.23 | dip 6.7(7), end `+3.5(9)` |
| 3 | 2 → 6 | Wilson 2.5 | -50.1(101) at 0.1 | about 0 at 0.2, 0.3 |
| 3 | 1 → 3 | `f_20`, `κ = 1.95` | -50.1(66) at 0.23 | dip 9.0(14), end -1.1(17) |
| 3 | 2 → 6 | `f_20`, `κ = 1.95` | -72(23) at 0.35, -59(25) at 0.15 | 11(24) at 0.25 |

At `β = 2.4`, `L = 2 → 4` the inequality holds with room (6.3 against 15.8, Tracks BD and ME), and the slope is still negative: the theory in the middle is more confined than both ends.
The dip at weak coupling and large `L` is the paper argument only.

## The bounded-loss form

By `stepLoss_iff`, a loss of `k` doublings lets the integral be negative by `D(Tf, L) - D(Tf, 2^k L)`, the descent of the decimated theory. That is itself unproved.
- **What the margin does.** It moves the end point, not the dip. In `κ` the dip is about 1, one doubling is 0.2575 and one factor 3 is 0.408. Bounding the negative part alone would cost 3 to 5 doublings at EVERY step, a
  total of order `β`; `J` must not depend on `β`. The margin of 0.112 at `b = 3` means the two parts must still cancel to about 10%.
- **What it gives for `κ` between 1 and 3: nothing.** There `x`, `κ` and the dip are all of order one, no expansion applies, and the only input specific to SU(2) is the net value of the integral, which is the statement to be proved.

## Controls

| Theory | Result |
|---|---|
| ℤ₂ | sign fails, Lean (`β ≥ 1`, sequences ending at strong coupling). MC `β = 1`, 1 → 2: -7.2(6) at `s = 0.7`, not monotone. 2 → 4: errors too large |
| U(1) | MC `β = 1.5`, 1 → 2: -11.1(10) at `s = 0.6`. 2 → 4 at `β = 1.1`: errors too large. Lean only if U(1) has no seed (`noSeed_slope_neg`) |
| SU(2), 5D | not run |

The sign fails for the controls, as it should, but for the same reason as for SU(2) in 4D. So the failure does not separate them.

## Failed or not done

- Other paths. Any path must trade receiving against moved coupling. If `D` increases in both, raising first and lowering later gives two known signs and no comparison; a path along which `D` is monotone exists exactly when the inequality holds.
- A Lean refutation of `SlopeSign` for SU(2). It needs a bound on `D` at an intermediate `s`.
- Reflection positivity gives `D_s ≥ 0` on paper, not a sign for the slope (`trace_sign_neg`).

## The missing lemma

`SlopeIntegral` (`Main.lean:59`), equivalent to `OneStep`; for the loss form the right side of `stepLoss_iff`. **There is no smaller lemma on this route.** Do not fund it further. `endpoint` and `defect_sub` are reusable.

## Literature

[Ito-Seiler](https://arxiv.org/abs/0711.4930) object to missing links in Tomboulis's [argument](https://arxiv.org/abs/0707.2179), [reply](https://arxiv.org/abs/0712.2620). Only search excerpts and the abstract page were seen here;
Track F has the details. Those bounds are for `log Z`. The search showed no interpolation bound for a ratio like `D`; it was one search.

## Credit

Bond moving: Migdal, Kadanoff, Tomboulis; Track F. Monte Carlo and decimation code adapted from Track ME. Bounded loss: Track OS. ℤ₂ input: Tracks BF, TD.
