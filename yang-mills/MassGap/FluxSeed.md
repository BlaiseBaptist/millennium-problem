# A box test for SO(3)

**The mass gap is not proved.** Labels: [Lean], [paper] (a sketch, not checked by Lean), [guess].

## 1. Verdict

- Repair (a), the lift to SU(2), passes the regluing test.
- The box test closes for SO(3). One good box in the flux class zero is enough. No criterion on large tori is needed.
- Two inputs remain: `ClassSeed` (**open**, the physics) and `ClassBridge` ([paper], structure only, no gap in it).

## 2. Does the sheet count as disagreement? No.

- Fix one sheet of signs `η` for each class. Two configurations that are compared always carry the same sheet.
- In a box that does not wind, `η` is the boundary of signs `z` on links [paper, standard: `H²(box) = 0`]. The box law with the sheet is the
  box law without it, seen through `u ↦ z u`.
- This map is one bijection on each link, the same for both boundary conditions. So a cell differs after the map if and only if it differed before
  [Lean: `dis_act`]. The block contracts with the same constants [Lean: `block_twist`]. The roughness must be carried along by the same map.
- Why regluing does not come back [paper]: two configurations of different classes have different sheets. A box can remove both, but the map depends on
  the box. There is no single distance for the whole torus, so the steps do not chain. In terms of `U`, two fields that agree outside a tube have lifts
  that differ on a whole three-dimensional sheet. The lifted distance sees this and the distance of `AveragedSector.lean` does not.
- No observable is frozen in the lifted theory of one class [paper]. The class indicator is constant there.
- Monopoles [paper]: they have positive density, about a power of the spacing, so they are present on every large torus. They are short lines. The
  lift is `u` with signs equal to `η` times a local filling of the lines. This has range at most `(log D)²` steps, less than one cell.

## 3. Which quantity descends

- The full partition function does not: it tends to 8 light states, and a bound `log 8 + small` does not improve itself.
- A block of fixed magnetic flux does not: exchange of time and space turns "fix 12, 13, 23" into "fix 02, 03, 23".
- **The class zero does.** It is symmetric in all four axes. With the electric flux carried along, it is `1/8` of the trace of one positive operator in each
  direction. Its defect, with `log 8` added, tends to zero if there is a gap.
- With monopoles the operator depends on the direction, and the trace is right only up to an error `ε` (long lines). `ε` is below every power of the
  spacing. The descent makes about `P D` steps, so it needs `ε ≤ exp(-P - 8) / (120 P² D²)`. That holds for small spacing at fixed `P`.

## 4. Proved in Lean

- `FluxSeed.lean`, `defect_le`: the descent of `Purity/SylInd.lean` with four spectra that agree up to `ε`. Start: defect at most `0.05` at `L ≥ 256`.
- `FluxSeedTwist.lean`, `Twisted.all_close`: if the class zero has a small defect, all 64 classes have nearly the same partition function on the large
  torus. Three directions meet all six planes. In each one the twist is a sign on the states, and one state dominates.
- `FluxSeedGap.lean`, `block_trace_of_defect`: then each magnetic block has one light state.
- `pairDecay_of_traces`: `PairDecay` for any disjoint blocks with that bound. `LabelledCore` is not used.
- `SO3_massGapStrong_of_seed`: the strong goal from the published theorem, `PowerInsertions`, `ClassSeed` and `ClassBridge`. The rate is `1/(400 (K+1))` for a seed
  of size `K` units.

## 5. `ClassBridge` on paper

1. Choose a lift for each slice, with its monopole points filled by a local rule. The strip between two slices then has a flux `c` in `(Z/2)³`, one bit for
   each plane through the time axis. Off the core, take any symmetric rule.
2. If all lines are short, the `c` of the strips add up to the flux of the torus.
3. The step operator acts on functions of (slice, element of `(Z/2)³`) and shifts by `c`. It is self-adjoint, because `c` does not change under reflection. Its
   square is positive. That is why all sides are even. The shifts commute with it and have the eigenvalues `±1`.
4. The trace of an even power, times a shift, is 8 times the partition function of one class, up to the weight of long lines.
5. Long lines are rare on every torus with even sides between `2 D` and `P D`. Lean has this only for cubic tori (`sparseBy_compl_le`). The chessboard proof
   should carry over.
6. The class sets are Borel: they are finite unions of images of σ-compact sets.

Weak points: step 2 when a line crosses a slice and is closed there by the local rule, and step 5 for unequal sides.

## 6. Open

- `ClassSeed`: the class zero is close to one state on one torus `2L × (4L)³`, with `L` between 1 and `K` units. It is of the same kind as the seed for SU(2).
- A form by contraction [paper, not in Lean]: ask `BlocksGood` for the lifted class zero, with no sheet at all, on this one torus. Near independence of two
  lifted slices bounds the defect, because the lifted slice carries the electric flux. It needs `FiniteCriterion` for the lifted weight in place of `boltz`.
- `PowerInsertions` is a hypothesis here. It is proved for the published family elsewhere (`FluxSectors.md`, section 5).

## 7. Compared with `FluxPaths` (`OneCell.md`)

| | `FluxPaths` | `ClassSeed` |
| --- | --- | --- |
| Tori | every large period | one fixed physical size, seen on the small torus only |
| Asked | contraction by a fixed `δ` for one-cell pairs, along paths | one inequality between two partition functions |
| Gluing (`Joins`), density bound `A` | needed, open | not needed |
| Classes | all, for each magnetic flux | the class zero only |
| What is missing in Lean besides | nothing | `ClassBridge` |

So the open clause asks for less. The price is `ClassBridge`. Until that is proved, `FluxPaths` has the cleaner reduction. Neither clause is known to imply the other.
If `ClassSeed` is to be proved by contraction on one torus, the difficulty of a uniform `δ` comes back, but at one size only.

## 8. For the integrator

Add `MassGap.FluxSeed`, `FluxSeedTwist`, `FluxSeedSheet`, `FluxSeedGap`. Audit `defect_le`, `Twisted.all_close`, `block_twist`, `pairDecay_of_traces`,
`SO3_massGapStrong_of_seed` (namespace `YangMills.FluxSeed`).
