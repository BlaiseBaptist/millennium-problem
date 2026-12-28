# Track GU: does a uniform gap give the seed?

**Not decided for SU(2).** The question is reduced to one number per slice. Track CV's `SubUV`, a bound on
all states of a hypercube, follows from additivity of the vacuum energy alone. So the seed is a uniform
gap plus `VacAdd`, exactly. A paper example (below, not in Lean) indicates that `VacAdd` does not follow
from the gap by strict positivity, locality, axis symmetry and reflection positivity alone.

Files: `YangMills/TrackGU/{Volume,Main}.lean`. Check: `scripts/lean-slot scripts/audit TrackGU`.

Notation: `T_n` is the transfer operator on `(ℤ/n)³`; `vac n = log ‖T_n‖`; `bulk` is the infimum of
`log Z(n⁴)/n⁴`; `exc n = log Z(n⁴) - n⁴ bulk ≥ 0`; `cas n = vac n - n³ bulk ≥ 0` (the Casimir energy);
`vacDef n = vac n - vac (2n) / 8`.

## Proved, every gauge group, `β ≥ 0`

No gap assumed (`Volume.lean`, and `subUV_of_vacAdd` in `Main.lean`):
- `double_le`: doubling a torus in one direction adds at most `T` times the vacuum energy density of any
  smaller cubic slice, times the slice volume. Excited states only help.
- `exc_double`: `exc (2n) ≤ exc n + 15 n cas n` for `n ≥ 2`. (Double the four sides in turn: `1+2+4+8`.)
- `cas_le_exc`: `n cas n ≤ exc n`.
- `subUV_of_vacAdd`: `VacAdd` implies `SubUV`.

With the gap (`Main.lean`):
- `seed_iff_gap_vac`: `(∃ L, SeedAt G β L) ↔ UniformGap ∧ VacAdd`.
- `t2_iff_vac`: T2 iff at every `β ≥ 0` SU(2) has `UniformGap` and `VacAdd`.
- `seed_of_gap_cas`: a gap `m` on all slices and `cas ≤ m / 4000` along one doubling sequence give a seed.
- `gap_dichotomy`: a gap `m` on all slices and no seed force `vacDef n > m / 5000` at arbitrarily large `n`.
- `cas_of_seed`: after a seed at `L`, `cas n ≤ 16 / n` for `n ≥ 2201 L`.
- `t3_iff_vac`: T3 iff `ScalingGap ∧ ScalingVac ∧ UVOne`.

## Hypotheses, all open for SU(2) at large `β`

- `VacAdd`: `log ‖T_n‖ - log ‖T_{2n}‖ / 8 → 0` as `n → ∞`. It holds wherever there is a seed, so for SU(2)
  at `β < 1/3`. A massless free theory is expected to satisfy it too (Casimir energy of order `1/n`), so
  it is not a disguised gap.
- `ScalingVac`: for every `ε` there is `K` with `vacDef n ≤ ε / twoLoopLength β` for all large `β` and all
  `n ≥ K twoLoopLength β`.
- `UVOne`: `exc T ≤ U` at one `T` of physical size of order one, uniformly in `β`. With `ScalingVac` one
  physical size is enough; `ScalingUV` needed arbitrarily large ones. It is a bound on `exc`; it has not been
  derived from Track BH's `UV`, which bounds the defect.
- `UniformGap`, `ScalingGap`: the gaps.

## Why the gap has not given `VacAdd`

The gap compares states on one slice. `VacAdd` compares ground states on slices of different size. On paper,
`d vac n / dβ` is minus the mean vacuum action of a slice, so `vacDef n (β)` is an integral over `[0, β]` of
`n³` times the difference of the vacuum plaquette on sides `n` and `2n`. To show that it is small one
needs the vacuum plaquette to forget the side of the slice faster than `n⁻³`. Two obstacles:
- Decay in a spatial direction is the gap of a slice that contains the time direction, at finite length
  `n` in the transfer direction. That again needs a count of excited states, which is what `SubUV` was.
- The integral runs over all smaller couplings. A gap at `β` says nothing about them.

### An example against the general statement (paper sketch, not in Lean)

A positive, local version of Track CV's `Zmax`. Each site carries `(μ, σ)`, `μ ∈ {0,1,2,3}`, `σ = ±1`. The
weight of a bond in direction `ν` is `ε + δ(μ,μ')` if `μ = ν`, and `ε + δ(μ,μ') δ(σ,σ')` if `μ ≠ ν`.
- Weights are strictly positive and nearest-neighbour, each bond matrix is positive semidefinite, and
  permuting the axes together with `μ` is a symmetry.
- Flipping `σ` at all sites with `μ = ν` in one layer perpendicular to `ν` is an exact symmetry.
- For small `ε` a Peierls / Pirogov-Sinai argument should give four coexisting layered phases with equal free
  energy, and `Z(a,b,c,d) ≈ e^(fV) (2^a + 2^b + 2^c + 2^d)`.
- Then the top eigenvalue on a large slice is about `2 e^(f n³)` and the next about `e^(f n³)`: a uniform gap
  near `log 2`. Small slices have a gap by Perron-Frobenius. But `cas → log 2`, so there is no `VacAdd` and
  no seed.

The contour estimate has not been written out. If it holds, it also shows that these do not suffice: a gap
on slices with unequal sides, or a gap on an interval of couplings that does not reach a seeded one (here
the gap holds for all small `ε`). It is not a gauge theory, so it does not show that SU(2) can fail.

### A gap uniform on `[0, β]`

This is the natural next hypothesis: one `m > 0` for all couplings in `[0, β]` and all slices. For
Hamiltonian spin systems a gap along a whole path gives a quasi-local flow of ground states (Hastings-Wen;
Bravyi-Hastings-Michalakis; from memory, not checked for this note), which should give `VacAdd`. That
uses Lieb-Robinson bounds. No such bound is known to us for the transfer operator in discrete time, so this
version is **not proved**. A gap at each coupling separately, with no common `m`, looks too weak: at a
first-order transition the gap can close at couplings that depend on `n`.

## The ℤ₂ check

ℤ₂ at `β ≥ 1` has no uniform gap (`TrackCV.z2_not_uniformGap`) and no seed (Track BF), so it satisfies
`seed_iff_gap_vac` with the gap side false. `subUV_of_vacAdd` applies to ℤ₂ and does not produce a seed,
because it does not assert a gap. `VacAdd` is expected for ℤ₂ there, but not proved.

## What it means for the target

- The box test is exactly the gap plus `VacAdd`. If SU(2) has a uniform gap, the box test can fail only if
  the vacuum energy keeps a finite-size part comparable to the gap on arbitrarily large slices.
- That would be exotic: layered coexisting phases in the example above. It is not expected for SU(2), so the
  box test looks like the right target. This is a judgement, not a theorem.
- A route to the gap that also controls the vacuum energy density to `o(n⁻³)` gives T2. Excited states need
  no separate count.

## Next lemma

`VacAdd` from a gap uniform on `[0, β]`: show that the vacuum plaquette on `(ℤ/n)³` and `(ℤ/2n)³` differ by
`o(n⁻³)`, with a bound integrable in the coupling. The missing tool is spatial decay of vacuum correlations
from the gap, for the discrete-time transfer operator.
