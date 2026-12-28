# Track I: the defect as a function of β

Write `plaq = 1 − Re tr U_p/d`, `P_box(o)` for its mean in orientation `o`, `A = Σ_p plaq`.
All theorems are in `YangMills/TrackI/`; each headline depends only on `propext`,
`Classical.choice`, `Quot.sound`.

## Proved

**Item 1** (`Derivative.lean`), for `0 ≤ β` and `L ≥ 1`:
- `defect_zero_beta`: `defect G 0 L = 0` (every `L`, including 0).
- `defect_eq_integral_sum`: `defect G β L = ∫₀^β Σ_{p ∈ (2L)⁴} (⟨plaq p⟩ − ⟨plaq (cov p)⟩_{L×(2L)³})`.
- `defect_eq_integral`: `= ∫₀^β 16 L⁴ Σ_{6 orientations} (P_{(2L)⁴} − P_{L×(2L)³})`.
- `defect_eq_integral_two`: axis permutations leave three numbers,
  `= ∫₀^β 48 L⁴ (2 P_{(2L)⁴} − P^time_{L×(2L)³} − P^space_{L×(2L)³})`.

**Item 2** (`Mixing.lean`, `Criterion.lean`):
- `defect_le_integral`: `P_{(2L)⁴}(o) − P_{L×(2L)³}(o) ≤ e(t)` on `[0, β]` gives
  `defect ≤ ∫₀^β 96 L⁴ e(t) dt`. Only the upper side is needed.
- `TimeMixing G β n S ε` (hypothesis, on `ymMeasureG` of the box `n × S`):
  `|⟨plaq_p g⟩ − ⟨plaq_p⟩⟨g⟩| ≤ ε(R) ⟨|g|⟩` for every plaquette and every continuous `g` depending
  only on links at periodic time distance `≥ R` from `p`.
- `meanPlaq_compare` (`L ≥ 3`): `TimeMixing` in the one box `2L × S` gives
  `|P_{L×S}(o) − P_{2L×S}(o)| ≤ ε((L−1)/2)`, constant 1.
- `seedAt_of_timeMixing`: with `ε(R) = C e^{−R/ξ}`, `ξ ≥ 1`, for all `t ∈ [0, β]` in the `(2L)⁴` box,
  the seed holds if `L ≥ 256`, `K ≥ max(1, 4966 β C)`, `L ≥ 16 ξ log(16 ξ) + 4 ξ log K`.
- `seedUpTo_of_timeMixing` (T1), `su2AllCouplings_of_timeMixing` (T2 from `C(β₁), ξ(β₁)` uniform in `L`).
- `defect_le_of_scaling`, `su2ScalingSeed_of_plaquette` (T3): if the summed difference is at most
  `A L⁻⁴ (ξ(t)/L)^p` and `ξ(t) ≤ ξ(β) e^{−c(β−t)}`, then `defect ≤ 16A/(cp) (ξ(β)/L)^p`.

**Check of the hypothesis** (`Strong.lean`), by the vendored Dobrushin comparison:
- `timeMixing_strong`: `TimeMixing G β n S (8 s · s^{−R})` whenever `s ≥ 1`, `18 β s < 1`.
- `seedUpTo_of_lt`: `SeedUpTo G β₁` for every gauge group and every `β₁ < 1/18`. No hypotheses.

**Item 3** (`Z2Count.lean`, `Z2Nonmono.lean`):
- `not_monotone_defect_z2`: `¬ MonotoneOn (fun β => defect z2 β 1) (Ici 0)`.
  Every nonflat configuration on `2⁴` has action `≥ 12` (`act_gap_big`); on `1 × 2³` one has action 8.
  So the defect tends to its `β → ∞` limit from above.

**Item 4** (`Variance.lean`), `c = Var(A)/#plaquettes`:
- `hasDerivWithinAt_plaqDiff`: `defect″ = 96 L⁴ (c_{L×(2L)³} − c_{(2L)⁴})`.
- `defect_eq_integral_specHeat` (`L ≥ 5`): `defect = ∫₀^β 96 L⁴ (β−t)(c_{L×(2L)³}(t) − c_{(2L)⁴}(t)) dt`.
- `seedAt_of_specHeat`: `c_{L×(2L)³} − c_{(2L)⁴} ≤ v` on `[0, β]` and `48 L⁴ β² v ≤ 0.058` give the seed.

## Assumes

- `TimeMixing` in `seedAt_…`, `seedUpTo_…`, `su2AllCouplings_of_timeMixing`. Unproved for `β ≥ 1/18`.
- `su2ScalingSeed_of_plaquette`: `hξ1`, `hgrow`, `htwo`, `hdiff`. All unproved for SU(2).

## What the size count says

- Averaged over `[0, β]`, the plaquette difference must be at most `0.058/(96 β L⁴)`.
- Clustering for all `t ≤ β` does give the seed at `L` of order `ξ log ξ`. That is enough for T1 and T2.
  It is not enough for T3: with `ξ ~ twoLoopLength`, `log ξ ~ 3π²β/11`, so `L/twoLoopLength` grows like `β`.
  The logarithm comes from paying `L⁴` against `e^{−L/2ξ}`; `defect_le_of_scaling` shows what removes it.
- `TimeMixing` is stronger than ordinary clustering. The `L¹` norm is needed because `g` is the density
  of the `L` box relative to the `2L` box, whose only free bound is `⟨g⟩ = 1`. With an `L²` norm
  (what a transfer gap gives) this proof would pay up to `exp(O(β L³))`.
- Clustering at `β` alone is not enough for this proof: it needs every `t ≤ β`, so it cannot cross a
  bulk transition.

## Monotonicity: numerics (evidence only)

Scripts in `YangMills/TrackI/scripts/`. `F′ = dF/dβ`.
- 2D tori, exact character sums, areas 2 to 128, `β ≤ 40`: SU(2), ℤ₂–ℤ₅, S₃, Q₈ show no decrease
  beyond rounding.
- `1×2³ → 2⁴`, Monte Carlo: ℤ₂ `F′(0.5) = −12.9(1)`; Q₈ `F′(1.5) = −19.8(3)`;
  binary tetrahedral `F′(3) = −9.6(2)`; SU(2) positive at all nine couplings from 0.5 to 14.
- `2×4³ → 4⁴`, SU(2): positive at the six couplings run from 1.4 to 3.2 (weakest: 0.49(18) at 1.4).
- `2×4×1×1 → 4×4×1×1`, SU(2): **negative**, `F′(1.8) = −0.44(1)`, `F′(2.0) = −0.31(1)`. A shorter run
  also gave `F′(2.0) = −0.43(7)`. This box is not of the target shape `L × (2L)³`.
- ℤ₂ on `L×S×1×1`, exact: `F′` reaches −1.4 to −2.2 near `β = 0.5` for `(L,S) = (2,4), (3,6), (4,8)`.

So monotonicity is false for general groups, and no box-independent argument can prove it for SU(2) if the
`2×4×1×1` result is right. For SU(2) on `L × (2L)³` it remains open. Errors are batch errors; no
autocorrelation study was done.

## Failed or not done

- Non-monotonicity for ℤ₂ is proved only at `L = 1`.
- The SU(2) decrease on `2×4×1×1` is numerical, not proved.
- `TimeMixing` was not derived from ordinary (`L²` or local-observable) clustering.

## Next lemma

Replace the `L¹` hypothesis: bound `Cov(plaq, h)` for the actual density `h` from clustering of local
gauge-invariant observables, with a loss polynomial in `L` rather than `exp(O(β L³))`.
