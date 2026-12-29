# Track SX: a certified side-2 box near `β = 1`

**Correction (Track BX).** The chain also needs lower bounds for the twisted traces, which are missing below. BX's pilot at `β = 0.70` did not reach the accuracy the forecast assumes.

**Verdict. No certificate; production was not started.** A new design, the doubling chain, removes the obstacle that Track CB saw. It passes its 3D pilot. At `β = 0.94` it misses the
stop rule: forecast width 0.0105 (allowed 0.005) and about 15 days (allowed 1). The forecast puts its end near `β = 0.84` in one day of this Mac, and near 0.92 with two weeks.
The proved range stays `β ≤ 16/25`. All of this is strong coupling at fixed spacing, not the continuum.

`D(β,2) = 2 log Z(2×4³) - log Z(4⁴)`, threshold 0.0105, `u = I₂(β)/I₁(β)`, `q = u⁸`. Leading value `D = 480 q`. Files: `YangMills/TrackSX/`; criteria `num/plan.txt`.

## The design

**Upper bound of `Z(2×4³)` [paper].** For a positive transfer matrix, `tr_e T⁴ ≤ (tr_e T²)²` in each sector `e` of the centre symmetry. Double one side at a time:
`2⁴ → 4×2³ → 4²×2² → 4³×2`. The sector traces are partition functions with twists, and another channel supplies them. So **the only upper bound needed is `log Z(2⁴)`**, with and without twists;
it enters `D` with factor 16. Excited levels are subtracted, and for them lower bounds are enough.
**Lower bound of `Z(4⁴)` [paper].** `λ₀ ≥ ⟨v,Tv⟩/⟨v,v⟩` with `v = M^{1/2}` (dressed), in four directions in turn. What remains is an open `2⁴` cube, exact, against 3D and 2D pieces.

Loss at leading order, counted by hand: `4·326 q` (second doubling), `2·680 q` (third), about `140 q` (3D part): 2800 `q`. With the levels subtracted to first order: about 340 `q` [estimate].

**Base torus `2⁴`.** `tr T² = Σ k_s k_s' |⟨s|M|s'⟩|²` on the `2³` slice, `s` spin networks, `k_s = Π u`. Keep `s, s'` with at most `E` units of flux. The rest is bounded with `∫M²`, not with a norm.

## Pilot 1: the same chain in 3D (floating point) [computed]

| `β` | chain minus independent value of `log Z(2×4²)` | predicted | `D₃(β,2)` at most |
|---|---|---|---|
| 0.8 | 44.9 `q` | 40 `q` | 0.00026 |
| 1.0 | 48.7 `q` | 40 `q` | 0.00137 |
| 1.3 | 59.2 `q` | 40 `q` | 0.00910 |

The bound held each time, and the sector traces of the two channels agree up to the cut. 16 s in all. The independent value is itself cut from below, so the excess is slightly overstated. All three criteria passed.

## Pilot 2: the base torus [computed]

- One end fixed: rigorous error 0.054 at `β = 0.8` and 0.12 at 0.94, true error about `10⁻⁴`. The error falls too slowly with the cost. Useless.
- Both ends fixed: one element takes 5 s at 0.8 and 12 s at 0.94, bounds 0.0017 and 0.0064 for the vacuum element. The known value lay inside the bound in all 8 cases.
- My first form of that bound was wrong, and this test caught it (`plan.txt`). The corrected bound is argued only in a code comment.

## Forecast (levels subtracted) [estimate, not a bound]

| `β` | true `D` | `E ≤ 6`: `D` at most, days | `E ≤ 8`: `D` at most, days |
|---|---|---|---|
| 0.70 | 0.0004 | 0.0009, 0.02 | 0.0007, 5 |
| 0.80 | 0.0010 | 0.0045, 0.03 | 0.0021, 6 |
| 0.85 | 0.0016 | 0.0117, 0.04 | 0.0038, 8 |
| 0.94 | 0.0034 | 0.079, 0.07 | **0.0139, 15** |
| 1.00 | 0.0053 | 0.30, 0.1 | 0.041, 22 |
| 1.05 | 0.0076 | 0.93, 0.1 | 0.11, 29 |

- Memory is small (under 1 GB per thread [estimate], at most `4·10⁶` states). Orbits of pairs: 2,100 for `E ≤ 6`, `4·10⁵` for `E ≤ 8`, `7·10⁷` for `E ≤ 10`, if the full symmetry group of order 3072 can be used.
- It rests on one guess: `∫M²ψ_s² ≤ 2 ∫M²`. With factor 1 or 4 the end for `E ≤ 8` moves to 0.944 or 0.898. The errors of the single elements are not included.
- **The estimate to blame:** pairs with both states outside the cut are bounded through `∫M²`, which costs `e^{4.7}` at 0.94. At `E ≤ 10` the width is still 0.0067, and the time is `10^{3.4}` days.

## The other designs, at `β = 0.94`

| Design | Misses by | Because of |
|---|---|---|
| Cut `T` directly on the slice `2×4²` | needs flux on about 19 links (CB: 59 with a norm); more than `6·10⁹` states [estimate] | `∫M²` on 96 plaquettes, `e^{19}` |
| Expansion on this torus only, tail in absolute value | about 40 powers of ten on 128 sites | see below |
| Integrate `dD/dβ` from 16/25 | needs the difference of two plaquette means to about `10⁻⁵`; the general bound is `|D'| ≤ 1536 · O(D)`, the truth about `8 D/β` | no bound for how local an excitation is |
| Chessboard bound for flux | flux networks in 3D cost at best `u = 0.227` per link; their sum diverges at 0.218 | the area of the surfaces is lost |

**Does a finite torus help the expansion of the difference? No, with this tail.** A single plaquette then weighs `w = 2u‖χ‖₆ = 0.59`. The sum of absolute values over closed sets is at least a `ℤ₂` gauge
sum with weight `w`, and that is in its ordered phase once `w > √2 - 1`, that is for `β > 0.645`. The sum is finite but of size `e^{0.7}` per site. The true sum is small only through signs [paper].

## Proved [Lean], `YangMills/TrackSX/Chain.lean`

| Theorem | Statement |
|---|---|
| `sq_sum_le_of_levels` | one doubling with known levels: `Σa² ≤ (S - Σ_F b)² + Σ_F b²` |
| `defect_two_le` | `defect β 2 ≤ 16 log Z(2⁴) - log Z(4⁴)`, every group, `β ≥ 0` (no sectors, so useful only at tiny `β`) |
| `uniform_gap_of_enclosure` | `hi ≥ log Z(2×4³)`, `lo ≤ log Z(4⁴)`, `2 hi - lo ≤ 0.0105` give the gap in every volume |

Compiled alone with `lake env lean`; axioms `propext`, `Classical.choice`, `Quot.sound`. `scripts/audit TrackSX` was run afterwards by the lead: pass. Not imported by a root module.

**Only on paper:** the sector form of the chain and its twisted channels, the four-step lower bound, the loss counts, the bound of the omitted pairs, the error bound of one element.
**A kernel-checked certificate would need** those in Lean, the spin network basis with its recoupling factors, and the elements in rational or interval form. Thousands of elements of `10⁶` terms each are out of reach for `decide`.

## What could move this

- **A sharper bound for pairs outside the cut.** Without that loss the forecast at 0.94 would be `D ≤ 0.006` plus the errors of the elements.
- **A real run at `β` about 0.83.** Hours of machine time by the forecast, and just past the 0.822 where walk bounds end. It still needs the twisted base runs, the level subtraction in 4D, the symmetry
  reduction, a proved replacement for the guess above and interval arithmetic. None of that is written.

## Credit

Tracks CB (criterion, leading count), TR (cut in the state, reflection positivity), CAP (state counts), ME and X (thresholds, purity). The spectral form `Syl.Spec` is from SYLforge and José Cláudio da Silva Junior (MIT).
