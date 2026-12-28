# Track RF: second reading of the finite criterion

**The mass gap is not proved.** `FiniteCriterion` is open. Labels: [Lean] checked, [paper] argued here, not formalized, [computed] floating point.

## 1. Verdict

1. **The statement is sound.** I found no wrong quantifier, no hypothesis that is trivially true or false, and no wrong constant.
2. **It can hold:** `BlocksGood` is true at tiny coupling for every group, with explicit `β` [Lean].
3. **It can fail:** for `ℤ₂` at large `β` it is false for every `R`, `δ`, `D` and every choice of `G i` [Lean].
4. **The massive free field meets it, but the reason in `Finite.md` section 6 is wrong.** `R` must be of order `(log K)⁴`, not `log K`. It still closes,
   because `badBlock` depends on `R` only through a logarithm [paper, computed]. No repair of the statement is needed.
5. **None of the three rows of the table in `Finite.md` can occur** in a continuum limit: `R` is too small for the margin. See section 3 [paper].
6. For SU(2) I neither proved nor refuted it.

## 2. The statement

| Point | Finding |
|---|---|
| Order of quantifiers | `R δ ℓ`, then all large `p`, then infinitely many `N`, then `D`, then `G`, then `k`. `R δ ℓ` may depend on the family, not on `p` or `N`. This is what the seed needs |
| `G i` empty or null | Excluded, since `badBlock < 1`. `δ > 0` is required in the final theorems |
| `Coupling` | One joint law of the two heat baths for the whole block. All cells `z` use the same law. This is stronger than a bound for each cell separately, and it is used |
| `dis` | Whole links of a cell are compared. Gauge copies inside the block do no harm: a gauge change of the boundary is absorbed by the Haar measure, except in links next to the boundary |
| `k i y z` | The sum is over all `y` of the torus. Cells inside or far from the block may be given weight. That only costs, so it is harmless |
| `thick` | Neighbours in the sense of all four coordinates, so diagonal ones too. A block has `(2R+3)⁴ - (2R+1)⁴` boundary cells |
| `slabCell` | Slice A is at the start of cell 0, slice B at the start of cell `s`. A cell has side `D` in time and `2D` in space, so up to `2ℓ` units in space |
| No lower bound for `D` | Harmless. A small `D` makes the condition harder |
| `localError`, `badBlock`, `cells`, `steps` | As in `Finite.md`. The error is 0.0120 with these numbers, against 0.0142 |

Table, recomputed from the definitions [computed]. All three rows of `Finite.md` are right.

| `R`, `δ` | `cells` | `badBlock` | log of its inverse | bad cell |
|---|---|---|---|---|
| 1, 0.5 | 2.87·10⁴ | 1.91·10⁻²² | 50.0 | 3.1·10⁻²⁵ |
| 110, 0.5 | 1.52·10⁶ | 5.43·10⁻²² | 49.0 | 2.2·10⁻³¹ |
| 110, 0.1 | 8.30·10⁶ | 1.10·10⁻²⁵ | 57.5 | 4.5·10⁻³⁵ |
| 216, 0.5 | 3.09·10⁶ | 4.47·10⁻²² | 49.2 | 1.2·10⁻³² |
| 10⁶, 0.5 | 2.16·10¹⁰ | 5.57·10⁻²³ | 51.2 | 3.5·10⁻⁴⁸ |

## 3. The price of cells next to the boundary

**Influences add up** [Lean: `influence_count`]. Suppose that for each `y` in a set `N i` some good pair, different only in `y`, makes `z` differ with probability at least `t`
in every coupling. Then `t · ∑ #(N i) ≤ (1 - δ) · #blocks`. The pairs may be different for each `y` and need not occur together.

**The first layer** [paper]. As the spacing goes to 0, a changed cell `y` is seen by each cell `z` that touches it, also at an edge or a corner.
For the free field the shift has size `1/ρ` at distance `ρ` from the common part, so its energy density is `ρ⁻⁴`. The integral over `z` diverges like
`a⁻³` (face), `a⁻²` (2-dimensional edge), `a⁻¹` (line) and `log(1/a)` (corner). So the total variation tends to 1. The corner case is slow.
Averaged over positions, with `n = 2R + 1`, the count of touching boundary cells is exactly `81 - (3 - 2/n)⁴`, about `216/n`. So the cost is `O(1/R)`, with a large constant:

| Margin `δ` | 0+ | 0.02 | 0.1 | 0.5 |
|---|---|---|---|---|
| Least `R` | 107 | 110 | 119 | 215 |

At `R = 110` the margin is at most 0.027. The value 110 in `Sceptic.md` is the limit for margin 0.

**Longer range.** If a changed cell is felt with probability near 1 up to `r` cells away, a cell at depth up to `r` sees about `(2r+1)³` boundary cells.
So `R ≈ 4 r (2r+1)³ / (1 - δ)`, which is of order `r⁴`. Exact counts for `δ = 0.5`: 1999, 8230 and 23325 for `r` = 2, 3 and 4.

## 4. The massive free field, with constants [paper, computed]

Unit: the correlation length, `m = 1`. A cell has side `L` in time and `2L` in space.

1. **Shift.** Change the boundary field in `y` by `φ`. The mean in the block moves by `ψ(x) = ∫ P(x,s) φ(s) ds` over the face of `y`. The box kernel is at most that of the
   half space: `P = h g(ρ) / (π² ρ⁴)`, with `g(ρ) = ρ² K₂(ρ) / 2`, height `h` and distance `ρ`.
2. **Total variation** on all cells at distance at least `r` from `y`. With a cut-off `χ` that is 1 there and 0 near `y`, the energy of `χψ` is `H² = ∫ |∇χ|² ψ²`, since `ψ` solves
   the field equation. There is no divergence for `r ≥ 2`, because a full cell lies between. The total variation is at most `erf(H / 2√2)`.
3. **Size of `H`.** On a face the covariance of the field is at most `1/(2m)` as an operator. So `E H² ≤ ∫ |∇χ|² (1/2m) ∫ P² ds dx`, computed numerically.
4. **Typical fields.** `H` is a Gaussian seminorm, so it exceeds `(1+t)` times its root mean square with probability at most `exp(-t²/2)`. Put into `G i` all boundary cells and all
   distances, for `U` and `V`. With `badBlock` shared among them, `t` is between 11.9 and 13.2. So `K` is about 13, and it grows only like `√log R`.
5. **One coupling for all cells.** Couple from the deepest cells outwards. The chance of a difference at distance `r` is at most `2 ∑` of the total variations at distances `≥ r`.
   Changes in several cells are made one after the other. The bound on `H` is linear, so the intermediate fields need not be typical.
6. **Sum**, with weight 1 for touching cells:

| `L` | influence at distance 2, 3, 4 cells | An `R` that is enough, `δ = 0.5` |
|---|---|---|
| 1 | 1, 1, 0.48 | 32000 |
| 2 | 1, 0.33, 0.034 | 8000 |
| 5 | 0.77, 2·10⁻³, 6·10⁻⁶ | 2000 |
| 10 | 0.056, 7·10⁻⁷, 3·10⁻¹¹ | 400 |
| 15 | 2·10⁻³, 10⁻⁹, 10⁻¹⁷ | 220 |

The last column is the first success in a coarse list of `R`, not the optimum. The integral was sampled with 1500 points, so the influences have errors of some percent or more. Finite-torus corrections were neglected.

**Conclusion.** With cells of 15 correlation lengths, `R = 220` and `δ = 0.5`, the criterion holds for the massive free field. In general `R` is of order `(1 + log K / mL)⁴`.
This closes for every `L`. Large cells are far cheaper than large `R`.

**Correction to `Finite.md` section 6.** "A fraction of order `1/R` of the positions" counts the affected positions, but not the number of boundary cells that affect each of them.

## 5. Can a pattern steer a whole block? [paper]

- **The threshold is higher than 49.** `G i` must exclude a pattern at every place of the boundary. So only patterns with cost above `49 + log(8 (2R+1)³)` can be excluded,
  about 69 at `R = 215`. In `Finite.md` section 5, "below about 49" holds for a pattern at one given place.
- **A weak influence is already fatal.** If each boundary cell could steer the whole block with strength `t`, the condition needs `t < (1-δ) / (8 (2R+1)³)`, about `10⁻⁹` at `R = 215`.
  So yes: one kind of pattern that survives in `G i` and reaches across the block destroys the contraction.
- **It must be a pattern whose range is not logarithmic.** Let `r(q)` be the range of patterns of probability `q`. The condition needs `R ≳ 64 r(q)⁴` with `q ≈ 10⁻²² / (8 (2R+1)³)`.
  So it can always be met if `r(q)` grows like a power of `log(1/q)`. It fails for every `R` only if patterns of range `r` have probability at least of order `r⁻¹²`.
- **Example.** Suppose steering over `r` cells needs a pattern on `r³` cells, each of cost `c`. At `R = 2·10⁶` the range allowed is 13 and the threshold is about 99. So `c ≥ 0.05` is enough.
  If a line of `r` cells is enough, `c` must be about 8 at this `R`, and less at larger `R`.
- This answers the worry about layers only if every steering pattern costs a fixed amount for each cell. For SU(2) that is open. It is the infrared problem.

**A difficulty for a proof with SU(2).** Step 5 above changes one cell after the other. For gauge fields the intermediate boundary, `U` on some cells and `V` on others, is wild where they meet,
and it is not in `G i`. The criterion does not ask for it, but a proof has to fix the gauge near the boundary first, or treat all cells at once.

## 6. Lean

| Name | Content | File |
|---|---|---|
| `influence_count` | Influences of single cells add up | `FiniteReferee.lean` |
| `contractsAt_of_close` | Blocks of any size contract if their density is nearly constant | `FiniteReferee.lean` |
| `card_near` | At most `80 · #Y · D E³` plaquettes touch a set `Y` of cells | `FiniteReferee.lean` |
| `blocksGood_of_tiny` | `BlocksGood g s D β R (1/2) q` for `q ≥ 0`, all boundaries allowed, if `0 ≤ β` and `β · 2560 (2R+1)⁴ (2R+3)⁴ D⁴ ≤ 1` | `FiniteReferee.lean` |
| `boxIndep_of_tiny` | The same with `cells` and `badBlock`, and `BoxIndep` with 0.0142 | `FiniteReferee.lean` |
| `not_blocksGood_of_correlated` | Dependent slices exclude `BlocksGood`, any group | `FiniteRefereeControl.lean` |
| `not_slabIndep_Z2` | `ℤ₂`, large `β`: the holonomy is the same in both slices and has mean 0 | `FiniteRefereeControl.lean` |
| `not_blocksGood_Z2` | So `BlocksGood` is false there | `FiniteRefereeControl.lean` |

**Limits.** The bound for `β` in `blocksGood_of_tiny` shrinks like `D⁻⁴`, so it says nothing about a continuum limit. `β₀` in `not_blocksGood_Z2` depends on the torus and is not explicit.
The existing `blockContracts_wilson` and `excursionCondition_of_tiny` cover blocks of one cell on the cubic torus. `coupling_close` is reused from there.

**Checks.** Axioms `propext`, `Classical.choice`, `Quot.sound`. `FiniteReferee.lean`: `LEAN_NUM_THREADS=2 lake env lean`. `FiniteRefereeControl.lean` imports it, so I compiled the first file to a
temporary folder and checked the second against that. Not run: `lake build`, `check.sh`.
**For the integrator:** import both files in `MassGap.lean`. Audit lines: `influence_count`, `blocksGood_of_tiny`, `boxIndep_of_tiny`, `not_blocksGood_Z2`.
