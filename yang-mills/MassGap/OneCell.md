# A clause for groups with flux: one-cell changes and paths

**The clause below is false** for the published families [Lean: `OneCellRefereeWilson.lean`, notes in `OneCellReferee.md`]: its part `Joins` fails at small spacing. The theorems are correct but vacuous.

**The mass gap is not proved.** The text below was written before the refutation and calls the clause open. Labels: **[Lean]**, **[paper]**, **[guess]**.
Axioms in all files: `propext`, `Classical.choice`, `Quot.sound`.

## 1. The statement

Take one magnetic flux `m` and the weight `w` = sum of the densities of the flux classes with that flux (`labelWeight`). The clause has two parts.

- **`StepsDown`.** `U`, `V` are allowed, typical (`∈ G`), and differ in **one** cell. After one box update the two results are the ends of a random path of
  allowed one-cell changes. Summed over the `n` boxes, the mean charge of the path is at most `(n - δ) c(U,V)`. The charge `c` is at least 1 for a real change
  and may be larger at rough configurations.
- **`Joins`.** Two independent samples of `w` are joined by such a path, up to a change more than `Q/4` cells from the time slab `0`. Mean charge at
  most `K Q^K`.

In both parts a bad event is allowed where the steps are arbitrary (probability `τ c(U,V)`, or `τ`). The law of the intermediate configurations is at most `A` times
the heat bath law (or `w`). The order of the constants is `R, δ, a, K`; period; `τ`; `A`; `η ≥ w(Gᶜ)`; spacing.

| Demand | Why it holds |
| --- | --- |
| (i) class indicators untouched | an allowed one-cell change stays in the class, so the indicator has oscillation 0 [Lean: `label_step`] |
| (ii) typical boundaries suffice | intermediate configurations need not be typical, only have density `≤ A`. The loss is `η m (2A)^m` with `m` fixed by the period [Lean: `mean_loss`] |
| (iii) `PairDecay` per flux block | [Lean: `pairDecay_of_paths`] |

**The order `τ`, then `A`, then `η` is essential.** My first version had one `η` for both events, with `A` chosen before it. That is hopeless [paper]: already for
Gaussian fields the density of a glued configuration is unbounded, so `{density > A}` keeps a positive probability at small spacing. In the proof
`τ` is never multiplied by a power of `A`, so the two can be separated.

## 2. Tests

- **`fixed_const`** (the argument that killed the old clause) compares arbitrary pairs. Here pairs in different classes are never compared, so it gives nothing.
  A model with two classes satisfies `StepsDown` [Lean: `steps_tied`; the model is trivial, since it has no allowed one-cell change at all].
- **Electric flux.** `Joins` must join classes with the same magnetic flux. A path cannot change the class, so the difference is moved away from slab `0` [paper].
- **U(1)**: the conclusion is false (photon), so the clause must fail. The count of the damage is marginal: influence `r^-3` on `r^3` positions, summed over scales [paper].
- **Z_2**: the fluxes are labels, and decay in each block is consistent [paper].
- **Independent rings with a conserved value**: no allowed path joins two values and the labels are a fixed finite set, so `Joins` fails, as it must [paper].

## 3. What is proved [Lean]

| Name | File | Content |
| --- | --- | --- |
| `path_osc`, `joint_of_paths` | `OneCell.lean` | oscillation along one-cell pairs; comparison of two independent samples |
| `slabs_of_steps`, `block_tv_of_paths` | `OneCellBlock.lean` | far slabs nearly independent in total variation, for `Q ≤ P` cells of any size |
| `pairDecay_of_paths` | `OneCellGap.lean` | `PathCore` gives `PairDecay` |
| `exists_fluxLabels` | `OneCellGap.lean` | the labels for double covers by SU(2), with no open hypothesis |
| `massGapStrongFor_of_paths`, `SO3_massGapStrong_of_paths` | `OneCellGap.lean` | one group, from `FluxPaths` |
| `yangMillsMassGapStrong_of_paths` | `OneCellGap.lean` | all connected simple groups |

All of them assume the published theorem with `PowerInsertions`. The last one also assumes the covers and `Ultra.FreeUnit` for simply connected groups, and its clause
`CoverPaths` contains the labels, which are not proved for general covers.

## 4. What is not known

- `StepsDown` is as hard as the clause for SU(2): contraction by a fixed `δ`, uniform in the spacing. Nothing here makes it easier.
- `Joins` and the density bound `A` are expected but not proved. They need a gluing estimate across a cell of physical width, and that two fillings of a box with the
  same boundary are joined inside the box [paper].
- No proof that the clause is true, or consistent, for the Wilson family. The tests only exclude the known obstruction.
- Labels with mass below `√offCore` are left out. For the others `w(Gᶜ) ≤ η` is a conditional probability, so masses that vanish with the spacing would cost more.

## 5. For the integrator

Imports: `OneCell` → `OneCellBlock` → `OneCellGap`. Suggested audit lines: `YangMills.OneCell.pairDecay_of_paths`, `exists_fluxLabels`, `SO3_massGapStrong_of_paths`,
`yangMillsMassGapStrong_of_paths`. No existing file was changed.
