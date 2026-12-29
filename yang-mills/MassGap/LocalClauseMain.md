# Track LC, part 2: the strong goal from a box test that allows light centre fluxes

**The mass gap is not proved.** Labels: [Lean], [paper] (argued here, not formalized).

## 1. Result

The three pieces called "Missing 1, 2, 3" in `LocalClause.md` are proved, for any finite abelian group `A` in the centre of the gauge group. SU(2) did not have to come first. No hidden assumption was found.

**The clause (`TwistSeed`, OPEN).** For large periods and infinitely many spacings there are one box `2L × (4L)³` of bounded physical size and a subgroup `B` of `A` with

`2 log X(2L; (4L)³) - log X((4L)⁴) ≤ 0.05`, where `X = |B|⁻³ Σ_φ Z_φ` and `φ` runs over the twists by `B` in the six planes.

`B = 0` is the old test on the periodic partition function. `B = A` is the normalized sum over all twists. `TwoSeed` (OPEN) allows only these two. `B` may change with the period and the spacing.

| Theorem [Lean] | Content |
|---|---|
| `pairDecay_of_twist` | the clause gives `PairDecay`. It does not use `PowerInsertions`, a cover or a bound for rare events |
| `massGapStrongFor_of_two` | published family + `TwoSeed` gives the strong goal for that group |
| `SU2_massGapStrong_of_two` | the same for SU(2), with the actual centre `{1, -1}` (`centreSU2`) |
| `yangMillsMassGapStrong_of_twist_or_neutral` | the full strong goal, from `PublishedWithPowers` and, for each family, `TwistSeed` for some `A` **or** `ClassNeutralSeed` for some finite cover |

**The infrared problem is unchanged.** One still has to show, at one fixed physical size, that the neutral sector is close to one state. Nothing here is a step towards that.

## 2. How the pieces are proved [Lean]

1. **The exact twisted partition functions** satisfy `Twisted` with error 0 and `Covariant` (`twisted`, `covariant`). Rotations act on twists (`twPart_act`). So the box is cut only along axis 0 (`twPart_cut`), and covariance gives the other axes.
2. **Traces.** The trace of `T^k` times a centre twist is the twisted partition function (`hasSum_twisted`, `trace_box`). The twist commutes with the transfer operator and with the smeared words (`cutOp_comm`, `window_turn`, `word_turn`).
3. **Settling by sectors.** The clause gives one light state in each electric sector on the physical torus (`light_of_box`). Then pair moments settle (`smear_settle_twist`), and `PairDecay` follows as before.

## 3. What the clause still asks for

It asks for a gap and for **one local vacuum**. Several local vacua fail, although `PairDecay` allows them (`LocalClause.md`, section 5).

**Does it ask for confinement?** That depends on the centre. Assume a gap, and let `Λ` be the group of light fluxes (magnetic, electric). It is a Lagrangian subgroup of `A × Â`. The test for `B` passes on large boxes exactly when `Λ ∩ (B × B^⊥) = 0`. All of the following is [paper].

**Corrected after the second reading (`LocalClauseReferee.md`):** the table assumes that the centre names all light torus states, exactly one for each flux in `Λ`, and that the group is simply connected. A phase with a gap and extra topological order fails for every `B`.
Groups that are not simply connected can fail even with a centre of squarefree order (example: `SU(6)/Z3`).

| Centre | Result |
|---|---|
| prime order: SU(2), SU(3), SU(p), Sp(n), E6, E7 | one of the two alternatives passes, under this assumption. The clause does not ask for confinement |
| cyclic of squarefree order; `Z2 × Z2` (Spin(4n)) | some `B` passes, under this assumption. `TwoSeed` alone may not be enough |
| centre with an element of order `p²`: SU(4), SU(8), SU(9), Spin(4n+2) | a partly confined pattern, such as `Z2 × Z2` inside `Z4 × Z4`, fails for every `B`. The clause still excludes such patterns |

The last row corrects the plan I had, which said that a cyclic centre of prime power order is never a problem. So the main theorem **does not** fully reach "never asks for confinement" for all groups. It does for the first two rows.

**Groups that are not simply connected.** The disjunction in the main theorem is weaker than each part. It still excludes some phases that confine only in part (`LocalClauseReferee.md`, section 4).

**Finite centre.** `A` is finite by hypothesis, and it need not be the whole centre. That a simple group has a finite centre is not proved here. The theorems do not need it. The table does, since it takes `A` to be the whole centre.

## 4. Files and checks

- New: `LocalClauseBasis`, `LocalClauseTrace`, `LocalClauseSlice`, `LocalClauseZ` (piece 1), `LocalClauseTorus` (piece 2), `LocalClauseSettle`, `LocalClauseMain` (piece 3 and the theorems). No existing file was changed.
- Each file was compiled alone and built with `lake build` of its module. No `sorry`. Printed axioms: only `propext`, `Classical.choice`, `Quot.sound`.
- Not run: `check.sh`, a full build, an independent review.
- **For the integrator:** import the seven files (`LocalClauseMain` imports the others). Audit, in namespace `YangMills.LocalClause`: `exists_joint_basis`, `hasSum_twisted`, `twPart_act`, `twisted`, `covariant`, `cutOp_comm`, `window_turn`, `light_of_box`, `smear_settle_twist`, `pairDecay_of_twist`, `massGapStrongFor_of_two`,
  `SU2_massGapStrong_of_two`, `yangMillsMassGapStrong_of_twist_or_neutral`. In `LocalClause.md`, "Missing 1, 2, 3" are now done.
