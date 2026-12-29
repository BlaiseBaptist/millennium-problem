# Track SK: does a gapped theory satisfy the finite criterion?

**The mass gap is not proved.** `FiniteCriterion` and `OnePair` are open for SU(2) at weak coupling.
Labels: [Lean] checked, [paper] argued here, not formalized, [guess].

## 1. Verdict

1. **No, not by a general argument.** There is a lattice model with positive weight and range one in which regions at distance 3 are **exactly independent**, and the condition of `FiniteCriterion`
   fails for **every** `R` and every `δ`, on the same torus and with the same `badBlock` [Lean: `independent_not_blocksGood`].
2. **The sharp question: no.** Clustering in total variation does not bound the probability of patterns near a face. In the model a pattern of range `r` has probability about `1/r`, far more than `r⁻¹²`.
3. **This does not refute the criterion for SU(2).** The model is not a gauge theory. It shows that a proof for SU(2) needs a property of typical faces that the gap does not supply.
4. **A criterion that is equivalent exists:** one step between two typical slices, `OnePair` [Lean: `seedAlongCouplings_iff_onePair`]. It gives the SU(2) goal from the published theorem. It is the known
   form of the gap in other words. It is not easier to prove, but it is not stronger either.

## 2. What clustering gives, and where it stops [paper]

Assume: given the outside of a block of radius `R`, the law of the cells at depth `r` is within `C Rᵃ e^(-cr)` of its Gibbs law, on average over the outside.

- **Deep cells are fine.** By Markov's inequality, put into `G i` the event that the law at depth `≥ r₀` is within `ε` of Gibbs. With `r₀` of order `log(R / badBlock) / c`, any two boundaries in `G i` give
  laws within `2ε`. So `k i y z = 2ε` is enough for all boundary cells `y`, and the sum over the face is small.
- **The shell is not.** Cells at depth below `r₀` are a fraction of about `4 r₀ / R` of the block. The budget allows each a total influence of about `R / (4 r₀)`. The hypothesis says nothing about them.
- **Extra assumption that closes it: locality along the face.** Suppose a changed boundary cell `y` moves a shell cell `z` with probability at most `C |y - z|^(-α)` for typical boundaries. The sum over the
  3-dimensional face is of order `R^(3-α)`, up to a logarithm at `α = 3`. So `α > 2` is enough for large `R`. `α = 2` is the border.
- For the massive free field this holds with exponential decay (`FiniteReferee.md`, section 4).

## 3. The counterexample [Lean]

File `ConversePlanted.lean`. A cell carries spins `c` and signs `J` in `ℤ₂`, one of each for each of six faces and each scale `m`. A bond joins `x` and its neighbour along axis 0. It is broken if
`c(x) + c(x+e) + J ≠ 0`, with factor `2⁻ᵐ`. Its sign `J` sits across the face, in the cell next to `x`.

- **Exact independence** (`planted_indep`). In the variables "spins" and "broken or not", everything is independent. So any two sets of cells at distance at least 3 are independent, jointly. This is
  the strongest form of clustering: the bound in section 2 is 0 from depth 3 on.
- **Long memory along a face** (`steer`). The signs of the bonds along the faces of a block lie outside it. The ends of each line are held. Change one sign of a typical boundary: then one bond of the line must be
  broken, and its place is almost uniform. So a cell on the line moves with a probability that does not decay with the distance.
- **The count.** The influences add up to about `2 (2R+1)⁴` on six faces, up to an error of a few percent and the few excluded lines. The budget is `(1-δ)(2R+1)⁴`.
- **Typical boundaries cannot avoid it** (`card_fails`). For each `R` there is a scale with factor `ρ` between `1/(32(R+1))` and `1/(16(R+1))`. A second moment bound shows that an event `G i` with `P((G i)ᶜ) ≤ 10⁻⁴` spoils at most
  `1/(48 ρ)` of the bonds.
- **Interior cells do not help.** `U` and `V` agree in the whole block, so weights `k i y z` for interior `y` count nothing.

The model on a torus with `P` cells has the scales `m ≤ P`. Larger scales are the only thing that changes with the torus.

**Continuous version** [paper, not checked in detail]. A face is 3-dimensional. A planted XY model there has long-range order at low temperature (Garban and Spencer, arXiv 2109.01617: S¹, SU(n) and SO(n) spins on the
Nishimori line, `d ≥ 3`). One would expect influences like `|y - z|⁻²`, the border of section 2, from typical changes and not from rare ones.

## 4. What this says about SU(2)

- **Open.** I have neither a proof of locality along a typical face nor a counterexample.
- **Weak evidence for locality** (`docs/tracks/AF.md`, sections 4, 6 and 7; simulation). A constant abelian field on a face orders the layer behind it at `β = 3.02(3)` for `θ = π/2`, later for smoother fields. With
  thermal noise on the face the order is gone at `β = 3.4` and `4`. At `β = 6` it survives, but the noise holds the phase and one pin does not steer it at `L = 32`. So noise acts like a random field, and
  step 6 of the attack in `Sceptic.md` fails in those runs. One noise sample, short runs, no `L = 48`.
- **The difference to the model.** There the disorder is matched to the layer, so it does not pin it. For SU(2) the runs suggest that typical noise does pin it. This is the property to prove or refute.
- **The version up to gauge** (`FiniteGauge.md`) does not change this. In the model with the trivial symmetry group the same count applies [paper].

## 5. Why a local box cannot be both implied and sufficient [paper]

- Clustering inside a contractible box follows from a gap, but it does not give the seed. `ℤ₂` at large `β` has it, and its slices stay dependent through the holonomy (`not_slabIndep_Z2`).
- Conditions on every typical frozen surface are sufficient, but section 3 shows that they are not implied.
- So a criterion that is equivalent should keep the full periodic cross-section and freeze only slices. This is an argument about the two natural kinds of box, not a theorem on all criteria.

## 6. The equivalent criterion [Lean]

File `ConversePair.lean`. Torus of the box test at physical size `Q`: time length `2Q`, cross-section `(4Q)³`. `TypicalPair β m ε θ`: outside a set of slices of probability at most `θ`, any two values of the first
slice give laws of the opposite slice whose means of functions with `|f| ≤ 1` differ by at most `ε`.

| Name | Content |
|---|---|
| `slabIndep_of_typicalPair` | Then the slices are independent up to `ε + 4θ` |
| `typicalPair_of_slabIndep` | Independence up to `η` gives `TypicalPair` with `2t` and `η/t`, for every `t > 0` |
| `seedAlongCouplings_iff_onePair` | For fixed `ε, θ > 0` with `ε + 4θ ≤ 0.0142`: the seed holds exactly if `OnePair C Q ε θ` holds for some `Q` |
| `su2_massGapStrong_of_onePair` | The SU(2) goal from the published theorem and one pair with `ε = 0.01`, `θ = 0.001` |

- There is no sum over changed cells, no intermediate boundary and no small probability like `10⁻²²`. One boundary in a thousand may be exceptional.
- The price: the box is the whole torus, so nothing has been localized. The model of section 3 passes the analogous test with `ε = θ = 0`.

## 7. Advice

- Keep `FiniteCriterion` as a **sufficient** condition. Do not call it a consequence of the gap.
- State locality along a typical face as a separate open hypothesis if the finite route is continued.
- Use `OnePair` as the target when the question is whether a clause is too strong.

## 8. Checks

`LEAN_NUM_THREADS=2 lake env lean -j2` on each of the two files. Axioms `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Not run: `lake build`, `check.sh`. No source code was copied.
**For the integrator:** import `MassGap.ConversePair` and `MassGap.ConversePlanted`. Audit lines: `seedAlongCouplings_iff_onePair`, `su2_massGapStrong_of_onePair`, `planted_indep`, `independent_not_blocksGood`.
