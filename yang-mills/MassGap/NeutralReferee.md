# Second reading of the box test without confinement

**No refutation: the clause is sound. But its title is too strong.** The mass gap is not proved. Labels: [Lean], [paper], [guess].

- For a **simply connected** group (SU(2), SU(3), ...) nothing changes. The clause is the old box test, and that still asks for confinement.
- For the **other** groups it is, up to one detail, `∃ κ, ClassSeed κ C` with any intermediate cover allowed. It is that clause in disguise.

## 1. Junk

- A junk pass on a realizing family is impossible unless it also proves `PairDecay`: `pairDecay_of_classNeutral` has no other open premise [Lean].
- Logarithms: for large `N` all `Z 0` are positive (`Twisted.pos`, from `classBridge`). The clause asks for infinitely many `N`, so finitely many junk values do not matter [Lean for the parts].
- `coarse` and the weight are right: `zeroClass_bot`, `zeroClass_top`, `wgt_quot` [Lean]. The same `B` in all six planes gives the factor `|A/B|³` in each direction.
- `B` may depend on `N` and `p`. The dependence on `N` gives nothing: `A` has finitely many subgroups, so one of them occurs infinitely often (`neutral_choice` [Lean]). Only the dependence on `p` is left.
- Trivial cover: the clause is `SeedAlongCouplings` (`trivial_iff_boxTest` [Lean]). A cover `g × A` gives the defect of the box test plus `3 log |A/B|`, so `B = A` is best and gives the same test [paper].
- I found no silly reason that makes it false for every family. It follows from the old box test for every `κ` (`classNeutral_of_boxTest` [Lean]).

## 2. Kill list

**General answer.** Suppose the exact structure and the symmetry hold. If the defect of the states without flux does not tend to 0 on large boxes, no box with `L ≥ 256` passes for any `B`: `no_box_of_persistent` [Lean]. So a theory with this structure and no gap in that sector cannot pass by luck on one box.

| Theory | Result |
|---|---|
| U(1), weak coupling | Fails. The photon carries no flux of a finite subgroup. Its defect on this box is about `1.94` at every size (free modes, computed) [paper] |
| SU(2) with adjoint Higgs, Coulomb phase | Fails if the photon is massless, for the same reason [paper]. That it is massless at finite hopping is a [guess] (`EN.md`). The matter does not see the centre, so the structure should hold [paper]. In the limit of `EN.md` it is U(1) |
| Its ℤ₂ phase (needs a second adjoint field) | Passes with `B = A` if the fluxes of SO(3) are summed. Fails with defect near `log 8` if only the periodic SU(2) torus is used [paper] |
| ℤ₂, `β ≥ 1` | Same two answers. With `B = A` it passes: `neutralSeed_free` [Lean, a model] |
| Several vacua that local fields tell apart | Fails: `copies_fail` [Lean], for equal copies |

**ℤ₂ at `β ≥ 1`: passing is right.** The theory has a gap and one local vacuum. The eight states of the torus differ only by loops around it, and no local field sees them. So `PairDecay` is true there.

**The kill list must be split.**

- *Must fail every test for a gap:* massless photon, several local vacua, coexistence of phases.
- *Must fail only a test for confinement:* ℤ₂ at `β ≥ 1` and other phases with a gap and no confinement. This remains a valid test for a proof of `ClassSeed` with the simply connected cover, or of the box test for SU(2). It is not an objection to `ClassNeutralSeed` with `B = A`.

## 3. Is it weaker?

| Compared with | Answer |
|---|---|
| `ClassSeed κ` for the same `κ` | Strictly weaker on models: `neutralSeed_free` against `not_seed_free` [Lean] |
| `ClassSeed` for the cover `H/B → g`, `B` fixed | The same up to a small error. `B = A` is exactly equivalent to the box test: `top_iff_boxTest` [Lean]. For other `B`: a good configuration in class `φ` of `H` is in class `φ mod B` of `H/B` [paper] |
| `∃ κ, ClassSeed κ C`, any `κ` | One difference: `B` may change with the period. A model that alternates passes, and no fixed `B` does: `alternating_neutral`, `alternating_fixed` [Lean]. The model has the properties at each period, but I do not expect a real family to alternate [guess] |
| The present main theorem | It asks for a **simply connected** `κ`. That premise is not used in its proof. Without it, the old clause already avoids confinement for groups that are not simply connected |

So the new proof is correct and handles all `B` at once, but the open content is not new. The shorter route is to drop `SimplyConnectedSpace` from `yangMillsMassGapStrong_of_box`.

## 4. Is `Neutral.md` accurate?

Mostly. To change:

1. **Title and "the gain is that a proof of a gap need not also prove confinement".** False for simply connected groups with a centre. The periodic torus of SU(2) contains all electric sectors of its centre, and no finite connected cover separates them. Say "for groups that are not simply connected".
   A test without confinement for SU(2) needs the sum over twisted tori (fluxes of SO(3) with the SU(2) action), and a new bridge for it [paper].
2. **"How new is it?"** Say plainly that only the dependence on the period is new against `∃ κ, ClassSeed κ C`. "`B` may change with the spacing" should go.
3. **The photon number.** `1.0` is a lower bound from the first modes (they give `1.04`). All modes give about `1.94`. The conclusion does not change.
4. **"It fails if the states without flux are not close to one state."** True on the same box. The stronger statement for all boxes is `no_box_of_persistent`.
5. The Ising number `0.098` agrees with my estimate from the lowest levels. The guess at the end of section 3 and "not decided" in section 4 are labelled fairly.

The docstring of `yangMillsMassGapStrong_of_neutral`, "without asking for confinement", needs the same correction as point 1.

## 5. Checks

`NeutralReferee.lean` alone with `lake env lean`, `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Later imported by `MassGap.lean` and checked with `check.sh` (without `--final`). The corrections of section 4 were made after this reading. I read the statements of the `Neutral*` files and the main proof, not every proof line.
