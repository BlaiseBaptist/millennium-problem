# Track CV: is the seed stronger than the gap?

**Yes, by exactly one ultraviolet bound.** Seed = uniform gap + UV, as an equivalence, for every gauge
group. At fixed `β` the UV part is not removable by the methods here: the provable bound `O(L³)` is not
beaten by `m L`. Nothing here proves T2, T3 or a new gap.

Files: `YangMills/TrackCV/{Spectral,Seed,Flux,Abstract}.lean`. Check: `scripts/lean-slot scripts/audit TrackCV`.

Notation: `slab T n = 2 log Z(T × n³) - log Z(2T × n³)`, so `defect L = slab L (2L)`;
`cubeDef T = 256 log Z(T⁴) - log Z((4T)⁴)`; `HasGap n m` is Track A's gap on the slice `(ℤ/n)³`.

## Proved, every gauge group, `β ≥ 0`

One slice (`Spectral.lean`):
- `slab_shift`: gap `m` and `2 ≤ T₀ ≤ T` give `slab T n ≤ 2 (exp(slab T₀ n) - 1) exp(-m (T - T₀))`.
- `slab_two_le`: `slab 2 n ≤ 48 β n³`, no hypothesis.
- `hasGap_iff_slab`: `HasGap n m` **iff** `slab T n ≤ 2 exp(48 β n³ - m (T - 2))` for all `T ≥ 2`.
  So with no UV input a gap controls only long boxes, `T ≫ n³ / m`. The box test has `T = n / 2`.

Seed (`Seed.lean`):
- `defect_le_of_gap`, `seed_of_gap`: gap `m` on side `2L` and `slab T₀ (2L) ≤ U` give
  `defect L ≤ 2 exp(U - m (L - T₀))`, hence the seed once `L ≥ 256` and `m (L - T₀) ≥ U + 4`.
- `slab_le_cubes`, `slab_four_le`: the slab bound follows from two hypercubes, `slab T (4T) ≤ cubeDef T / 2`.
- `seed_iff_gap_uv`: `(∃ L, SeedAt G β L) ↔ UniformGap ∧ SubUV`.
- `t2_iff`: T2 iff at every `β ≥ 0` SU(2) has `UniformGap` and `SubUV`.
- `t3_iff`: T3 iff `ScalingGap ∧ ScalingUV`. `ScalingGap` is the conclusion of `TrackA.scaling_gap_of_T3`.

ℤ₂ and flux (`Flux.lean`):
- `twist_of_gap` (any group with `-1`): gap `m` on side `n` forces
  `Z_twist / Z ≥ 1 - 4 exp(48 β n³ - m (T - 2))` on `T × n³`, for all seven twists.
- `z2_twist_le`: for ℤ₂, `Z_twist / Z ≤ ε = T n³ (6 e^(-2β))ⁿ`, any `T` (Track BF's argument).
- `z2_sector`: each of the eight electric flux sectors carries at least `(1 - 7ε)/8` of `Z(T × n³)`.
- `z2_gap_le`: `m (T - 2) ≤ 48 β n³ + 2` whenever `ε ≤ 1/4`, so for `T` up to `exp(c n)`.
- `z2_not_uniformGap`: ℤ₂ has no uniform gap for `β ≥ 1`. **No UV hypothesis is used.**

Obstruction (`Abstract.lean`):
- `symSpec_gap_not_imp_seed`: `Z(a,b,c,d) = 2^a + 2^b + 2^c + 2^d` has axis symmetry and a positive trace
  in all four directions, and gap `log 2` on every slice, but defect at least `2 L log 2`. So no proof of
  "gap implies seed" can use only `Syl.SymSpec`, which is all that purity uses.

## Hypotheses, all open for SU(2) at large `β`

- `SubUV G β`: for every `ε > 0`, `cubeDef T ≤ ε T` at arbitrarily large `T`. A bound `U` along a
  sequence of `T` suffices (`subUV_of_bounded`). Known: it follows from a seed, so it holds for SU(2) at
  `β < 1/3`. The proof of `seed_of_gap_uv` really needs only `slab T (4T) ≤ (m - δ) T` at one large `T`.
- `ScalingUV`: for every `ε`, `K` there is `K'` such that for large `β` some `T` between `K` and `K'` times
  `twoLoopLength β` has `cubeDef T ≤ ε T / twoLoopLength β`. A `β`-independent bound at sides of
  arbitrarily large physical size suffices (`scalingUV_of_bounded`).
- `UniformGap`, `ScalingGap`: the gaps themselves.

`ScalingUV` is not Track BH's `UV`, which asks for a bound at one physical size and aspect ratio 2. One size
is not enough here: passing to larger slices multiplies the bound by the volume, and the gap gains only
an exponent linear in the side.

## Why the crude bound does not close T2

`log Σ (λ_i/λ₀)²` is at most `C(β) L³`, and the gap gains `m L`. The cubic term wins. Using the gap in all
four directions does not repair this in general: `symSpec_gap_not_imp_seed` has it in all four.
On paper, not in Lean: that example is a local model. Each site has a direction `μ` and a sign; neighbours
must share `μ`, and must have equal signs along the three directions other than `μ`. Then
`Z = Σ_μ 2^(N_μ)`. It is a spin model with hard constraints, not a gauge theory. Wilson weights are strictly
positive, so it does not show that `SubUV` can fail for SU(2). A proof would have to use that positivity.

## The ℤ₂ check

ℤ₂ fails the *gap*, not merely the UV part. The states are the lowest ones in the seven nonzero electric flux
sectors: with the crude bound, their splitting from the vacuum is at most of order `β n³ / T` for `T` up to
`exp(c n)`. (`z2_sector` gives the weights and `z2_gap_le` the gap; naming the individual levels is the
paper step.)

SU(2) contains `-1` and has the same seven sectors, so it could fail this way: exactly if, at some `β`, a
twist ratio stays away from 1 at times much longer than `n³`. Nothing proved here excludes it. It would be
a deconfined phase at zero temperature; it is not expected for SU(2). If SU(2) has a uniform gap,
`twist_of_gap` shows that it cannot happen.

## What it means for the target

- The box test is not false for a reason separate from the gap, unless `SubUV` / `ScalingUV` fails.
- A route to the gap that does not pass through the box test may skip UV. The box test needs both parts.
- UV carries none of the confinement: it is expected to hold for ℤ₂ too (not proved).
- The gain from the box test is that it is one finite box; the gap statement is about all volumes.

## Next lemma

`SubUV` from `UniformGap` for strictly positive local weights. The first step to try is a bound on
`log Z` differences of tori by the correlation decay that the gap gives.
