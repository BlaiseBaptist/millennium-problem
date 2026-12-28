# One torus for the path clause: dropped

**The mass gap is not proved.** Labels: [Lean] checked, [paper] argued here only, [number] floating point, not certified.

## 1. Decision

**Option (b): the path route is dropped.** Steps that change a ball of cells are not refuted, but they are not better than `ClassSeed` (`FluxSeedGap.lean`).

1. Path clauses do not see the relative weight of the flux classes (section 4). `ClassSeed` contains information about it. So a path clause on one torus would need a second
   number on the same torus.
2. The gluing clause stays open and is global. Its constant must grow more slowly than exponentially in the size of the torus (section 3).
3. It needs a density bound for hybrid fields at short distances. `ClassSeed` has no gluing and no density bound. It is one inequality on one box.
4. A result on one torus would still have to pass through `ClassBridge` to reach all tori. So nothing is saved there.

## 2. One-cell steps

**The one-torus version with one-cell steps dies by `joins_bound`**, for the same reason as `PathCore`: the corner link is held by its plaquette.

`StepsDown` alone fails too, for the massive free field on a fine lattice [paper]. By `steps_separate` [Lean], the laws of a box for the two boundary conditions must overlap, or
the charge of the pair is of order `1/τ`. A cell face carries about `D³` modes, and the box next to it sees them. Bounds on the overlap for a typical pair at one face, with `D` sites per cell side:

| cell side | `D = 8` | `D = 16` | `D = 32` | `D = 64` |
| --- | --- | --- | --- | --- |
| 10 correlation lengths | `e^-1.8` | `e^-22` | `e^-212` | `e^-1814` |
| 15 correlation lengths | `e^-1.1` | `e^-18` | `e^-199` | `e^-1775` |

[number], one face, Dirichlet modes. Larger `R` or smaller `δ` does not help, since one box next to the changed cell is enough. A density bound exponential in `D³` would avoid it, but then the constants depend on the spacing.

## 3. Steps that change a ball of radius 1

Tested against the same arguments [paper]:

- **`joins_bound`.** The bound on the number of steps survives. The hypothesis `short` fails, because all links of a plaquette can move in one step.
- **Links on the edge of the ball.** In that step they are held by links outside, so they move little. But a ball centred one cell further contains them and their plaquettes in its
  interior. `short` has to hold for every step, so the edge gives no refutation.
- **`steps_separate`.** It needs a step that changes the outside of a box and not the inside. A ball across the face changes both. If the pair differs in a ball that only touches
  the box, the path must use shifted balls. These change cells outside the box that did not differ, so the density must be taken relative to a larger box.
- **What is left open.** A hybrid field (`V` on the part already swept, `U` elsewhere, a layer resampled between) must have bounded density. The cost lives on the whole surface. With cells of side `L` and
  mass `m`, a factor `exp(c e^{-mL} · surface)` is expected. Contraction beats it only if the logarithm of the gluing constant is small against the number of update steps. A bound that loses a fixed factor for
  each cell is not enough.

No refutation was found, and no proof.

## 4. What path clauses cannot see

The heat baths inside a class do not change if the weight of one whole class is multiplied by a constant. So a clause that compares only allowed pairs inside classes does not control the
relative weights.

`OneCellFiniteControl.lean` shows this in a model [Lean]. It has independent spins and a set `F` of label links, which lie all in `S` or all in `Sᶜ`. The first class has weight `lam`.

- `steps_class`: `StepsDown` with `M = 1`, `τ = 0`, all boundary conditions typical. `δ` is the least number of boxes over a cell.
- `joins_class`: `Joins` off `F` with `τ = 0`, charge at most the number of cells `n`, density `n + 1`. It also joins configurations of different classes.
- `any_share`: the first class has any given probability in `(0, 1)`, for a suitable `lam`. The constants above do not depend on `lam`.
- `steps_example`: the hypotheses of `steps_class` can be met.

Hypotheses: `0 < μ S`, `0 < μ Sᶜ`, `0 < lam`; for `steps_class` also that no cell contains all of `F`.

This is the positive control that was asked for: two classes, with allowed one-cell changes in each, and real contraction. It is an easy one. The spins are independent, so it says nothing about short distances, where
the clause fails. A weakly coupled model was not done.

For the flux classes the conclusion is [paper]: the bounds in `Joins` must hold for each pair of classes separately, and then they survive the change of weights.

## 5. Removed

Two drafts were taken out. One had the abstract theorem for ball steps (correct, but its clause is open and no longer needed). The other proved the overlap bound, which `steps_separate` covers.

## 6. Checks

`OneCellFiniteControl.lean` was checked alone with `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake build`, `check.sh`.
Suggested audit lines: `YangMills.OneCell.Control.steps_class`, `joins_class`, `any_share`. Import: `MassGap.OneCellFiniteControl`.
