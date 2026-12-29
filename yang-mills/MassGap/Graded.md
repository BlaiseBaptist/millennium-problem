# Track DP: a lower threshold for the box criterion

**The mass gap is not proved.** The criterion of [Excursion.md](Excursion.md) needed a level of roughness `K` with `K / B` of order `R^48`. Here:

- the same criterion works with `K / B` of order `R^12 / δ`. That is `R^8` over the relative margin (Lean);
- a weaker criterion has no level at all. The box may contract less well in proportion to the roughness. The amplification is
  of order `R^4` (Lean).

A smallness condition remains. Whether either criterion holds for SU(2) at weak coupling is **open**.

Labels: **[Lean]** proved in Lean, **[paper]** proved on paper, **[guess]** neither.

Files, in import order: `GradedCore`, `GradedTorus`, `Graded`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No text or code was
copied.

## 1. The graded criterion

Boxes, `h`, `B` and `c₀` are as in `Excursion.md`. `Heals` is unchanged. `PairContracts` is replaced by **`GradedContracts`**:

- Take any two configurations that differ next to the box. The two heat baths can be coupled so that the cell `z` differs with probability at most
  `∑_y k_i(y,z) d_y + ∑_j φ_i(j,z) (h_j(U) + h_j(V))`, with `j` within `R + 2` of the centre of the box.
- Averaged over the boxes that contain `z`, `∑_y k_i(y,z)` is at most `1 - δ`. Here `δ` is a **relative** margin.
- Averaged in the same way, `∑_j φ_i(j,z)` is at most `φ₀`.

The only smallness is **`amplify R c₀ · B · φ₀ ≤ δ`**. [Lean: `amplify_le`] `amplify R c₀ ≤ 24 (3000/(1-c₀))^4 / (1-c₀) · (R+2)^4`.

**Levels are special cases.**

| Hypothesis | `φ₀` | Needed `K / B`, up to constants | |
| --- | --- | --- | --- |
| Level `K` in the whole box (`PairContracts`) | `(2R+5)^4 / K` | `R^8 / δ` | [Lean] |
| Level `K` within `r` cells of the affected cell (`NearContracts`) | `(2r+1)^4 / K` | `(2r+1)^4 R^4 / δ` | [Lean] |
| Graded | free | no `K` | [Lean] |

`ExcursionCondition` implies `LevelCondition`, which implies `GradedCondition` [Lean]. So nothing is lost.

**Size.** Natural logarithm of the threshold, computed from the Lean formulas, for relative margin `1/2` and `c₀ = 1/2`:

| `R` | Old `K/B` | New `K/B`, whole box | New `K/B`, `r = 1` | `amplify / δ` |
| --- | --- | --- | --- | --- |
| 1 | 93 | 51 | 47 | 43 |
| 5 | 140 | 57 | 51 | 47 |
| 20 | 194 | 67 | 56 | 51 |
| 100 | 263 | 79 | 62 | 58 |

The constants are still very large. At moderate `R` they matter more than the power of `R`.

## 2. Where the 48 powers came from

The old proof followed `S_y^α`, with `S_y` a weighted number of differing cells.

| Source | Powers of `R` |
| --- | --- |
| Growth of `S` per sweep was about `R^8` and was compared with `1`. So `α` was `R^-8`, the decay rate of the weights `R^-9`, and their sum `R^36` | 36 |
| Number of boxes that contain a cell | 4 |
| Number of cells near a box, twice | 8 |

**The repair.** Count **occupied windows**, not differing cells. A window is a cube of `2R + 3` cells, and it is occupied if it contains a
difference. A box can only spread differences if its own window is occupied. Then it adds at most `(4R+3)^4 ≤ 16 (2R+3)^4` windows. A cell
is touched by about as many boxes as there are cells in a window. So the growth per touch is at most a constant, `16 e`, and `α` does not depend on
`R`. The weights decay at rate `const/R` and sum to `R^4`. The count of cells near a box moves into `φ₀`.

## 3. Can it go lower?

- **With a level in the whole box:** about `R^4 / δ` looks like the limit of this method. One must exclude a rough cell at any of `R^4`
  places [guess].
- **In the graded form** the remaining `R^4` counts the places from which a difference could have come.
- **No amplification at all** would mean: only `φ₀ B` times a constant must be below `δ`. I have no proof and no counterexample. One would follow the mean of
  `d_y H_j`. That does not close, because the error terms produce products `H_j H_j'`. If such products also heal, one may do better [guess].

So the threshold is lowered, not removed.

## 4. May `h` be replaced by `log h`?

**Yes in the theorem, but `Heals` must then be shown for `log h` itself.** The theorem holds for every `h` [Lean]. Healing of `h` does not
give healing of `log h`. Jensen only gives `E log h' ≤ log(B + ∑ c h)`.

**The exponential is no longer an option.** [RefereeExcursion.md](RefereeExcursion.md) shows that `h = exp(λX)`, with `X` the largest slab action, fails
`Heals` ([paper] for the free field, [guess] for SU(2)). A seam raises `X` by a factor `A > 1` for a fraction `1/R` of the positions. The
plain action `X = log h / λ` passes that test for large `R`, and so do powers `X^p` with `p` below about `log R / log A`.

**What it costs.** With `K/B` of order `R^n`, at large `R`:

- `h = X` allows actions up to `R^n` times the typical one;
- `h = X^p` with the largest allowed `p` allows about `A^n` times the typical one. This is the referee's count, with `n = 48`.

So a high power of the action is better than the action. The new values are `n = 8` for a level in the
whole box, `n = 4` if roughness acts only within a fixed distance, and `n = 3` for the ordered layer of section 5.

## 5. Influence against moments, and the ordered layer

**What is allowed** [Lean: `gradedContracts_of_budget`]. Choose weights `φ_i(j,z) ≥ 0` with mean sum `φ₀`, and call `∑_j φ_i(j,z)(h_j(U) + h_j(V))` the budget at `z`.

- Where the budget is below `1`, the influences must obey `k`, with relative margin `δ`.
- Where it reaches `1`, they may be anything.
- In between, `GradedContracts` allows an extra error up to the budget. So the error may grow **linearly in `h`**, and only the **first moment** of `h`
  under resampling is used. With `h = X^p`, the error may grow like `X^p`, against the `p`-th moment of the action `X`.

**An ordered layer does not enter as a sum over cells.** The extra error is a probability for the pair, so it is at most `1` at each `z`, however many
cells influence `z`. The number of cells is paid for in `amplify`.

**The count** [paper]. Let one changed cell of a face steer the whole layer behind it.

- It hits about `R^3` cells in each of about `R^3` positions, so `R^6` in all. The contraction gains only `δ R^4`.
- So the least one can ask is that the layer orders with probability at most about `δ / R^2`. If the layer orders only for `h ≥ h_ord`, Markov's inequality gives
  this when `h_ord / B` is at least about `R^2 / δ`.
- The theorem asks slightly more. The layer is at the face for a fraction `1/R` of the positions, so there the weights sum to about `R φ₀`, and
  `φ₀ ≤ δ / (amplify · B)`. A budget of `1` then needs `h` of at least about `amplify · B / (2 R δ)` somewhere near the box. That is `h_ord / B` of order **`R^3 / δ`**.
- This is enough if the layer orders only when a fixed fraction of the face has `h ≥ h_ord`. Then `φ = const / (R^3 h_ord)` on the face. If patches of every
  size can order, use `|j-z|^-3 / h_ord`, at the cost of a factor `log R`.
- If instead one rough cell could switch on the order of the whole face, one needs `R^3` times more, so `R^6 / δ`.

So the ordered layer is paid for, if `h_ord / B` exceeds `R^3 log R / δ` times the constant. The factor `R` above the least count is lost because the weights
spread in all four directions, not only along the face.

**What this asks of the tail of `h = X^p`.**

- Averaged over the positions, the `p`-th moment of the resampled action is at most `B + c₀ max X^p`, with the maximum taken nearby.
- So the chance of an action above `t` is at most `(B + c₀ max X^p) / t^p`. A polynomial tail of order `p` is enough. No exponential moment is needed.
- A seam that multiplies `X` by `A` for a fraction `c/R` of the positions needs `(c/R) A^p ≤ c₀`, up to the constant `B`. So `p ≤ log(c₀ R / c) / log A`.
- With this `p`, `h_ord / B` of order `R^n` means an action of about `A^n` times the typical one, for large `R`. This assumes that `B` is
  comparable with the `p`-th power of the typical action.

## 6. Kill tests

**U(1), weak coupling: fails, as it should.** [Lean] gives decay for every `h, k, φ`, against the massless photon. This uses the known massless phase and
`SmoothInBoxes`. Directly [paper, free field]: a constant field survives resampling, so for an `h` that grows with the field `Heals` needs `c₀ ≥ 1`.

**SU(2) in five dimensions:** as in `Excursion.md`.

**The referee's face pattern.**

- If `h` is large enough there that `∑_j φ h_j ≥ 1`, the criterion asks nothing. The pattern is then harmless.
- If `h` is of its typical size there, the pattern refutes the criterion, on the same basis as `FaceOrder` [paper, sketch]. The allowed error, averaged over the boxes, is
  only of order `φ₀ B`, at most `δ / amplify`. For the fraction `1/R` of boxes with the pattern at the face this is still tiny, and the ordered layer
  needs an error of order one.
- So the new form does **not** repair the choice of `h`. The referee's sparse pattern still defeats slab averages. His repair is still needed: a sup also over
  cubes of side `s ≥ r`, with threshold `b (s/r)³ + b' log(1/r)`.

**Constant abelian field on the face.** This is where the lower threshold helps. The referee finds that `4/g²` of the boundary layer can rise by about
`5.9 log A` with `n = 48`. That is proportional to `n`:

| `A` | 1.07 | 1.4 | 2 |
| --- | --- | --- | --- |
| Rise with `n = 48` | 0.4 | 2.0 | 4.1 |
| Rise with `n = 8` | 0.07 | 0.3 | 0.7 |
| Rise with `n = 3` (graded) | 0.02 | 0.1 | 0.3 |

- With his estimate of `2.3` to `2.7` for a typical layer, the strongest allowed layer is at about `2.4` to `3.4` for `n = 8`, instead of `3` to `7` [guess].
- This is the limit of large `R`. At `R = 20` the constants dominate. There `log(K/B) / log R` is about `22` for the whole box and `17` for the graded form. The old
  value is `65`.
- The graded form reaches `n = 3`, by the count of section 5 [guess: that the layer orders only if the whole patch is rough].

The window is wider. I still cannot show that it is not empty. The critical coupling of the layer is needed, from the referee's simulation A.

**Is the hypothesis cheap?** No [paper]. `Heals` bounds the mean of `h` by `B/(1-c₀)` (Lean, referee). So for typical pairs the allowed error is at most
`2 φ₀ B/(1-c₀) ≤ δ/192` on average, and the box must really contract.

## 7. In Lean

| Theorem | Content |
| --- | --- |
| `graded_step`, `graded_relaxes` | One sweep, and relaxation, for any finite system with a `Front` |
| `front` | The occupied windows on the torus are a `Front` |
| `graded_torus` | Relaxation on the torus, with `amplify` |
| `gapCondition_of_graded` | `GradedCondition` gives `GapCondition`, for any `Sectors` |
| `localDecay_of_graded`, `localDecay_of_graded_whole` | `LocalDecay`, given also the other open clauses |
| `su2_massGapStrong_of_graded` | SU(2), from the published theorem (not verified here) and two open clauses |
| `gradedContracts_of_budget` | Nothing is asked where the budget reaches `1` |
| `gradedContracts_of_near`, `gradedContracts_of_pair` | Levels are special cases |
| `level_le_healing`, `levelCondition_of_excursion`, `gradedCondition_of_level` | The new criteria are weaker than the old one |
| `gradedCondition_of_tiny` | The graded criterion holds at strong coupling |

## 8. Open

1. `GradedCondition` for SU(2) at weak coupling, with some `h`. A power of the referee's repaired action is the candidate.
2. `SmoothInBoxes`, as before.
3. The version for `LocalSectors`, as in `Excursion.md`.
4. A proof without the factor `R^4`, or an example that needs it.

## 9. To add elsewhere

- `MassGap.lean`: `import MassGap.Graded`
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.localDecay_of_graded`, `YangMills.LocalBox.localDecay_of_graded_whole`,
  `YangMills.LocalBox.su2_massGapStrong_of_graded`, `YangMills.LocalBox.gradedCondition_of_tiny`.
