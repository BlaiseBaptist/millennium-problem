# The box test from typical boundaries at one fixed size

**The mass gap is not proved.** Track UV. `FiniteCriterion` is open.
Labels: [Lean] checked, [paper] argued here, not formalized, [guess].

## 1. Verdict

1. **The combination works.** If blocks contract between typical boundaries on one torus of fixed physical size, the box test passes.
   This gives `SeedAlongCouplings`, and the SU(2) goal from the published existence theorem [Lean].
2. **Exceptional boundaries may have a fixed probability.** It need not decay with a period or with the spacing [Lean].
3. **The permitted probability is `badBlock R δ`, for each block.** It is at least `4·10⁻¹⁵ (δ / log term)⁵` [Lean]. The radius `R` enters
   only through the logarithm. At `δ = 1/2` it lies between `10⁻²²` and `10⁻²¹` at `R` = 1, 10, 110 and 300 (computed from the definition, not Lean).
4. **Open:** contraction between typical boundaries at physical scale. Nothing here proves it for any group at weak coupling.

## 2. The criterion

`FiniteCriterion C R δ ℓ`. The numbers `R`, `δ` and the physical length `ℓ` are chosen before the period and the spacing.
For all large `p` and infinitely many `N`, at the coupling `beta N p`, there is a cell side `D ≤ ℓ · denominator N` with this property.

- The torus is that of the box test: time length `2 s D`, cross-section `(4 s D)³`, with `s = cells R δ`, a fixed number.
- It has `2 s` cells in each direction. A cell has side `D` in time and `2 D` in space.
- Each block `i` (radius `R` in cells) has a set `G i` of configurations with `P((G i)ᶜ) ≤ badBlock R δ`.
- The block contracts with margin `δ` between any two boundaries in `G i`. This is the inequality of `averagedOn_of_contraction`.

No roughness and no healing occur. Three points about the freedom:

- **The cell size is free**, up to `ℓ` units. The torus is not one of the tori of the family. So no period has to be divisible (`Sceptic.md`, section 4).
- **`G i` may be any event of the whole torus.** It need not be a condition on each cell. One set for all blocks is allowed (`blocksGood_of_global`).
- **One event for each cell** is the special case `blocksGood_of_cells`. Then each cell may be bad with probability `badBlock R δ / (2R+3)⁴`.
  The union is over the cells that the block reads, not over the `P⁴` cells of the torus.

## 3. The inequality

`localError s R δ q k ≤ 0.0142` is enough, for any number `k` of steps. With `n = (2s)⁴`, `localError` is

`2n exp(e(4R+3)⁴ k/n + 1/2 - s/(2R+1)) + 2n exp(-δ(2R+1)⁴ k/n) + 4 k q`.

The terms are finite speed, contraction and exceptional boundaries. The explicit choice (`FiniteSize.lean`) is

- `boxSize = (2R+1) (e(4R+3)⁴ / (δ(2R+1)⁴) + 1)`, of order `R/δ`;
- `boxTime = 5 log boxSize + 28`;
- `cells = ⌈boxSize · boxTime⌉`, `steps = ⌈(2 cells)⁴ boxTime / (δ(2R+1)⁴)⌉`, `badBlock = 0.003 / steps`.

| `R`, `δ` | `cells` | `badBlock` | log of its inverse | bad cell |
|---|---|---|---|---|
| 1, 0.5 | 2.9·10⁴ | 1.9·10⁻²² | 50 | 3·10⁻²⁵ |
| 110, 0.5 | 1.5·10⁶ | 5.4·10⁻²² | 49 | 2·10⁻³¹ |
| 110, 0.1 | 8.3·10⁶ | 1.1·10⁻²⁵ | 58 | 4·10⁻³⁵ |

The table is computed in floating point from the definitions. **Correction** (`FiniteReferee.md`, section 3): the rows show the numbers only. In a continuum limit cells next
to a changed boundary cell always differ, so `R` must be at least 107 for `δ` near 0, 119 for `δ = 0.1` and 215 for `δ = 0.5`. None of the three rows can occur there.

So for each cell the size is about `δ⁵ R⁻⁴` up to logarithms. The guess `(R/δ)⁻⁹` in the task was too pessimistic in `R`.

**Two changes against `joint_rare`** made this possible.

1. *One set for each block* (`local_osc`, `meanR_driftAt`). A step costs the probability of one bad block, not of a bad torus.
2. *Finite speed counted in blocks* (`block_cone`). `growth R` in `joint_rare` contains `e^(2R+1)` and counts cells.

`boxIndep_of_graded` keeps the form with roughness and healing. It uses `joint_rare` unchanged, so its constants are much worse.

## 4. The unequal torus

`siteCell` divides time by `D` and space by `2D`, so the cells are the sites of `(ℤ/2s)⁴`. The links of a plaquette lie in neighbouring cells
(`corners_close`), so the weight has the Markov property (`splitBox`). `boxIndep_of_joint` passes to the two slices of `BoxIndep`. No other trick was needed.

## 5. Why the known counterexamples do not apply

- `rare_set_is_charged` (track AV) uses an exceptional set whose probability does not vanish, against an error that must go to 0. Here the
  error must only be below 0.0142.
- The layers of `Sceptic.md` are typical cell by cell, but improbable jointly. A law of boundaries can be used against the criterion only if it
  charges `G i`. It surely does if each of its two marginals has density below `1 / (2 badBlock)`, about `10²¹`, on the whole torus. A pattern that costs a fixed
  factor in each of many cells has a much larger density, and `G i` may exclude it [paper].
- **This does not settle the layers.** A pattern on few cells, with total cost below about 49 in the exponent (about 69 if it can sit at any place of the boundary, `FiniteReferee.md`, section 5), stays in `G i`. The criterion
  then needs its influence to be local [paper].

## 6. Tests [paper, none in Lean]

| Model | Expected | Reason |
|---|---|---|
| Massive free field | meets it | See below |
| U(1) at weak coupling | must fail | The photon has no gap, so the seed is false. The theorem then excludes the criterion |
| Z2 at weak coupling, SO(3) in one sector | must fail | Flux sectors keep the two slices dependent at every size |
| Rings, that is, fields that wind around a short torus | must fail | They are ordered if the torus is shorter than the correlation length |

*Massive free field.* It meets the criterion, but with `R` of order `(log K)⁴`, not `log K`: each cell near the boundary is affected by many boundary cells. The choice still closes,
because `badBlock` depends on `R` only through a logarithm. With cells of 15 correlation lengths, `R = 220` and `δ = 0.5` are enough. Calculation: `FiniteReferee.md`, section 4 [paper].

## 7. What must hold for typical boundaries

At a cell size `ℓ` of several correlation lengths, for some `R` and `δ`:

1. Take two boundaries outside an event of probability about `10⁻²²`. Changing one boundary cell must influence the cells of the block with total weight
   below `1 - δ`, averaged over the positions of the block.
2. The bound must hold at all lattice spacings, in total variation for whole cells. So the short-distance part of a changed boundary must be
   forgotten inside one cell.
3. Fields of size `K` must be allowed up to `exp(-cost(K)) ≈ badBlock`. If `δ` falls as `K` grows, it may not fall as fast as `exp(-cost(K)/5)`.

**Contraction between typical boundaries is open.** Points 1 and 2 are the infrared and the ultraviolet problem at one fixed size. The
criterion is sufficient. I did not show that the gap implies it.

## 8. Names

| Result | Name | File |
|---|---|---|
| Cells, Markov property, mean | `siteCell`, `splitBox`, `slabMean_eq` | `FiniteTorus.lean` |
| Finite speed in blocks | `block_cone` | `FiniteLocal.lean` |
| Total variation with one set for each block | `joint_local`, `slabs_local` | `FiniteLocal.lean` |
| Explicit numbers | `localError_cells`, `badBlock_ge` | `FiniteSize.lean` |
| Two slices from blocks | `boxIndep_of_blocksGood` | `FiniteCriterion.lean` |
| Global set, one event for each cell, graded form | `blocksGood_of_global`, `blocksGood_of_cells`, `boxIndep_of_graded` | `FiniteCriterion.lean` |
| Seed, one slab | `seedAlongCouplings_of_finiteCriterion`, `oneSlab_of_finiteCriterion` | `FiniteCriterion.lean` |
| SU(2) goal | `su2_massGapStrong_of_finiteCriterion` | `FiniteCriterion.lean` |
| All connected simple groups, with local decay for those not simply connected | `yangMillsMassGapStrong_of_finiteCriterion_or_localDecay` | `FiniteCriterion.lean` |

**To add elsewhere** (not done, other files are not mine): the import of `MassGap.FiniteCriterion`, and audit lines for the names above.

**Checks.** `LEAN_NUM_THREADS=2 lake env lean MassGap/X.lean` on the four files, in the order `FiniteTorus`, `FiniteLocal`, `FiniteSize`, `FiniteCriterion`:
no errors, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: a full `lake build`, `check.sh`, `leanchecker`.
