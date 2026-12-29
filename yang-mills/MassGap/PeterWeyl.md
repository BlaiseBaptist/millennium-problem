# Finite covers as matrix groups

A `TextbookCover` asks for the covering group `H` as a closed group of unitary matrices (`GaugeGroup`).
Topology gives only a compact topological group. These files close that gap.

## Proved in Lean

Only `propext`, `Classical.choice` and `Quot.sound` are used.

| Name (`YangMills.PeterWeyl`) | File | Statement |
| --- | --- | --- |
| `exists_unitary_ne_one` | `PeterWeyl.lean` | `H` compact Hausdorff, `h ≠ 1`: a continuous homomorphism `ρ` to unitary matrices has `ρ h ≠ 1`. |
| `exists_injective` | `PeterWeylMatrix.lean` | `H` compact Hausdorff, with a continuous homomorphism to unitary matrices that has finite kernel: then `H` has a continuous injective one, and it is a closed embedding. |
| `ofClosed` | `PeterWeylMatrix.lean` | Every closed subgroup of a unitary group is a `GaugeGroup`. |
| `exists_gaugeGroup` | `PeterWeylMatrix.lean` | `H` covers `g` with finite kernel: then `H` is isomorphic to the group of a `GaugeGroup`, and the covering map goes over. |
| `textbookCover_of_cover` | `PeterWeylCover.lean` | The same `H`, with `sphere` and `torus` below: then `g` has a `TextbookCover`. |

## Proofs

**Points are separated.** `H` acts on `L²(H)` by translations `U c`. Choose `F` with `U h F ≠ F`.
The operator `(B u)(x) = ⟪U x F, u⟫` is compact by Arzelà-Ascoli and commutes with translations.
So `B† B` is compact and self-adjoint, and its eigenspaces for nonzero eigenvalues are finite dimensional and invariant.
If `h` acted trivially on all of them, then `B (U h u) = B u` for all `u`, and so `U h F = F`.
Hence `h` acts nontrivially on one eigenspace. An orthonormal basis of it gives `ρ`.

**The kernel is finite.** Take one `ρ` for each element `≠ 1` of the kernel. The block sum with the given map is injective.

**The Lie algebra.** It is no extra input. If `exp (t X)` and `exp (t Y)` stay in a closed group, then
`(exp (t X / n) exp (t Y / n)) ^ n` stays in it and converges to `exp (t (X + Y))`.

**The kernel is central.** The case `n = 0` of `SphereExt` makes `H` connected. A finite normal subgroup of a connected group is central.

## Not proved here

`textbookCover_of_cover` has these hypotheses:

- `H` and `π`: a compact Hausdorff group and a continuous surjective homomorphism to `g` with finite kernel;
- `sphere`: maps from spheres of dimension at most 2 to `H` extend to balls;
- `torus`: a continuous homomorphism from some `ℝ^r` to `H` has the kernel of `π` in its image.

For a compact connected simple group all of them are classical. So `GradedAll.CoversAssumed` is still assumed, but only these parts of it.
The matrix group must be unitary, as in `GaugeGroup`. Groups of general invertible matrices are not treated.

The proofs are written for this project. No code was copied.
