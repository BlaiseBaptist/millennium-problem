# The universal covering group

This page is about one part of the assumed data `FluxCover g`: the simply connected cover of a compact connected matrix group.
It does not prove the mass gap, and it does not build a full `FluxCover g`.

## In Lean

No `sorry`. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

`UnivCover.lean`, for a connected, locally path connected topological group `G`. The condition `LoopNull G` says that loops at `1`
inside some neighbourhood of `1` are null-homotopic in `G`. A simply connected neighbourhood is enough (`LoopNull.of_simplyConnected`).

- `exists_univCover`: there is a simply connected topological group `E` and a surjective homomorphism `p : E →* G` that is a covering
  map. The kernel is discrete, central and isomorphic to the fundamental group of `G` at `1`.
- `exists_compact_univCover`: if `G` is also compact Hausdorff with finite fundamental group, then `E` is compact Hausdorff and the
  kernel is finite.

`UnivCoverGauge.lean`, for `G = g.image` with `g : GaugeGroup`:

- `UnivCover.loopNull_image`, `UnivCover.locallyPathConnected_image`: the local conditions hold for every `g`.
- `exists_univCover_image`: the first theorem for `g.image`. The only hypothesis is that `g.image` is connected.
- `exists_compact_univCover_image`: the second theorem for `g.image`. It also needs a finite fundamental group.

## The proof

- Paths from `1` form a topological group under the pointwise product. The null-homotopic loops are a normal subgroup.
  `UnivCover G` is the quotient, and `UnivCover.proj` is the end point map.
- The end point map is open because `G` is locally path connected. Its kernel is discrete because small loops are null-homotopic.
  Mathlib then gives the covering map.
- A path `γ` from `1` lifts to `s ↦ [t ↦ γ (s * t)]`, which ends at `[γ]`. So if the lift is a loop, then `γ` is null-homotopic.
  Hence `UnivCover G` is simply connected.
- A discrete normal subgroup of a connected group is central. Mathlib identifies the kernel with the fundamental group.
- With a finite kernel the covering map is proper, so `UnivCover G` is compact.
- For a matrix group, `exp (s • log u)` contracts a neighbourhood of `1`. This uses `IsGroup.exp_near` from `FluxCoverLocal.lean`.

## Not proved here

- The fundamental group of `g.image` is finite when the Lie algebra is simple (Weyl). This is a hypothesis, `Finite (FundamentalGroup g.image 1)`.
- `E` is a matrix group, that is, `E` is `H.image` for some `H : GaugeGroup` (Peter and Weyl).
- The fields `torus` and `ext` of `FluxCover`. Part of `ext` is that the second homotopy group vanishes.
