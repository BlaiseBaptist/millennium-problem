# A box test for a subgroup of the fluxes

**Corrected after the second reading (`NeutralReferee.md`).** This test avoids confinement only for groups that are **not** simply connected. For SU(2), SU(3) and every other simply connected group it is the old box test
(`trivial_iff_boxTest` [Lean]), which asks for confinement if the group has a centre.

**The mass gap is not proved.** Labels: [Lean], [paper] (argued here, not formalized), [guess].

## 1. Verdict

- **Possible.** `NeutralSeed` asks for the box inequality for **some** subgroup `B` of the fluxes `A`: with `Z_B` the sum of `Z φ` over all `φ` with values in `B`,
  `3 log |A/B| + 2 log Z_B(2L; (4L)³) - log Z_B(4L; (4L)³) ≤ 0.05`.
- It follows from `Seed` (`B = 0`), and it implies the conclusion of `pairDecay_of_box`, with the same numbers `256`, `0.05` and the same rate [Lean].
- It holds if all electric sectors have the same energy (`B = A`), where `Seed` is false, and if all magnetic ones have (`B = 0`) [Lean].
- It fails if the states without flux are not close to one state on the box, for every `B` [Lean, for exact spectral forms].
- **How new is it?** For a fixed `B` it is close to `ClassSeed` for the cover of `g` by `H/B`, and `B = A` is close to the plain box test of `g`. `pairDecay_of_box_seed` already takes any finite cover.
  `B = A` is exactly the plain box test (`top_iff_boxTest` [Lean]). So the open content is `∃ κ, ClassSeed κ C` with any finite cover. Only `B` changing with the period is new (`neutral_choice`, `alternating_fixed` [Lean]).
  The proof treats all `B` at once and needs no intermediate cover.
- **It does not make the open step easy.** If SO(3) confines, as expected, only `B = 0` can pass on a large box. For groups that are not simply connected, a proof of a gap need not also prove confinement. For SU(2) that would need the sum over twisted tori and a new bridge [paper].
- Purity of the neutral sector **alone** is not settled (section 4).

## 2. Lean

| Name | File | Content |
|---|---|---|
| `coarse` | `NeutralCoarse.lean` | the sum of the classes that agree modulo `B`, a function of fluxes in `A/B` |
| `Twisted.coarse` | same | if `Z` is `Twisted`, so is `coarse B Z`, with fluxes in `A/B`. The error grows by at most `\|A\|⁶` |
| `Covariant`, `Covariant.symm` | same | permutations of the axes permute the classes up to signs. So every `Z_B` is symmetric |
| `union_trace_of_defect` | `NeutralGap.lean` | one torus: the blocks above one magnetic flux modulo `B` have one light state together |
| `NeutralSeed`, `neutralSeed_of_seed` | same | the clause (**open**), and that it follows from `Seed` |
| `pairDecay_of_neutral` | same | `PairDecay` from `NeutralSeed`, `Bridge` and `Covariant` |
| `famZ_covariant` | `NeutralCover.lean` | `Covariant` holds for the classes of every finite central cover |
| `pairDecay_of_classNeutral` | same | `PairDecay` from `ClassNeutralSeed` (**open**) alone |
| `yangMillsMassGapStrong_of_neutral` | same | the strong goal from `published` and `ClassNeutralSeed` for some finite cover of each group |
| `yangMillsMassGapStrong_of_box'` | same | the theorem with `ClassSeed` is a special case |
| `neutralSeed_free`, `neutralSeed_const` | `NeutralModel.lean` | equal electric, or equal magnetic, states pass |
| `neutral_le`, `no_box_of_neutral` | same | the defect for any `B` is at least `min(neutral defect, log 2)` |
| `copies_fail` | same | two or more equal copies of any `Z` fail for every `B` |

## 3. Why it works, and what changes in the bridge

- **The recursion** needs one function that is symmetric in the four sides and a trace in each direction. `Z_B` is both. Seen from any direction, `|A/B|³ Z_B` counts the states that are neutral for `B`, with all magnetic fluxes in `B`. The factor is the same in all directions, because the same `B` is taken in all six planes.
- **`Twisted` had to be extended.** It has symmetry only for the class zero. `Covariant` is the missing property. It is true for the real classes [Lean].
- **The block clause is used differently.** With `B ≠ 0` a single magnetic block need not have one light state. So all blocks above one flux modulo `B` are joined.
  The configurations that go from one part to another are rare by the clause on the masses. `Bridge` itself is not changed.
- **Exchange of electric and magnetic flux.** It exchanges `B = 0` and `B = A`. For `|A|` prime these are the only two, so the clause is symmetric under it [paper].
- **Mixed phases**, where a magnetic flux carries electric charge, need no test of their own. There some `Z φ` would be negative, and here all are nonnegative [paper].

**Kill tests**

| Must fail | Result |
|---|---|
| Two or more equal vacua without flux | fails: `copies_fail` [Lean]. If local observables tell the vacua apart, the neutral sector contains them all [paper] |
| First-order coexistence | fails while the weights of the phases on the box are comparable. If one phase dominates, it passes, as it should [paper] |
| U(1), free photon | photon states carry no flux. Their neutral defect stays near `1.94` on every box (`NeutralReferee.md`; the first modes alone give `1.04`), so no `B` passes: `no_box_of_neutral` [Lean], the photon number [paper] |
| SU(2) in five dimensions, weak coupling | the same: massless gluon states without flux [paper]. The Lean structure has four axes only |

**What it still asks beyond `PairDecay`:** each flux sector is either light or heavy on the box. If the string tension is much smaller than the square of the gap, `L` must be large. That a theory with a gap and one local vacuum passes for some `B` on large boxes is a [guess].

## 4. Purity of the neutral sector alone

The test: `2 log N(L; (2L)³) - log N(2L; (2L)³) ≤ δ`, where `N` is `neutral`, the sum of `Z` over the electric fluxes of one time direction, without magnetic flux. It is the weakest natural test: every `B` that passes makes it pass (`neutral_le`, `δ = 0.05`) [Lean, exact forms].

- **The present recursion does not work for it** [paper]. `N` is a trace in time with weight one. In a space direction only `|A|² N` is a trace, and it has `|A|²` light states both with and without confinement. The step that makes a side longer needs one light state in that direction.
- **What remains true:** the trace of each flux sector is at most `N` (`drop_all` [Lean]). So the defect in a space direction is at most `6 log |A|` plus the defect in time [paper]. The step from `s` to `s + 1` then loses up to about `8 log |A| / s`. The gain is only about `δ |log δ| / s`. This does not close for any `δ`.
- **With a second number it closes** [paper]. Ask also that the defect of `|A|² N` in a space direction is at most `2 log |A| + δ`. Then each of the `|A|⁴` sectors seen there is light or heavy, and exactly `|A|²` are light. This should give some `B`, so it is no weaker than `NeutralSeed`, and its constants depend on `|A|`.
- **A warning.** In the critical Ising chain, a gapless theory in two dimensions, the neutral defect on this box is `0.098`, against `0.785` for all states (from the known characters, computed numerically). So `δ = 0.05` would leave little room.
- **Not decided.** I found neither a proof for small `δ` nor a function with the structure that passes and does not decay. Sums of phases and gases of flux sheets did not give one.

## 5. Other candidates

- **The product `Z_0 · Z_A`**, symmetric under the exchange: in both phases one factor has `|A|³` equal states, so its defect is near `3 log |A|` and never small. The descent cannot start. The smaller of the two defects works: that is `NeutralSeed` for prime `|A|` [paper].
- **Grover, arXiv 2611.07400, sections IV and B.** For a symmetry `G` he fixes a charge in time and sums over the twists in space. That sum is again a trace of a Hermitian operator in the other direction. From purity at least `0.99` on one box he gets `|G|` low states and a gap above them.
  He assumes that the lowest untwisted energy is not above the twisted ones. Here this is not needed, since `Z φ ≥ 0`. The sum with `B = A` is the same idea for fluxes.

## 6. Checks

- All four files are imported by `MassGap.lean`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`, `check.sh` passes (without `--final`).
- Audit, namespace `YangMills.CoverSeed.Neutral`: `Twisted.coarse`, `Covariant.symm`, `neutralSeed_of_seed`, `pairDecay_of_neutral`, `famZ_covariant`, `pairDecay_of_classNeutral`, `yangMillsMassGapStrong_of_neutral`, `neutralSeed_free`, `neutral_le`, `no_box_of_neutral`, `copies_fail`.
