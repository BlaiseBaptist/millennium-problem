# The operator with shifts, and `ClassBridge`

**`ClassBridge κ C` is proved** for every finite central cover `κ` and every family with `WilsonRegularity` and even periods: `classBridge` [Lean]. **The mass gap is not proved.** `ClassBridge` is about structure and contains no gap. `OnePair` and `ClassSeed` are still **open**.

Labels: [Lean] checked, [paper] argued here only. Namespace `YangMills.BridgeOp`.

## 1. Results [Lean]

| Theorem | File | Content |
|---|---|---|
| `exists_twist_family` | `BridgeOperatorTrace.lean` | the trace formula with shifts, exact, for fluxes in any finite abelian group `B` |
| `hasSum_block_ring` | same | the trace of any power of `block`; the time side need not be the side of the slice |
| `exists_box_family` | `BridgeOperatorBox.lean` | the trace formula on a torus with four sides, for each of the four directions, with the weight `\|A\|³` |
| `isOpen_classSet` | `BridgeOperatorClass.lean` | every class set is open, hence Borel |
| `classZ_perm` | same | the class zero does not see the order of the axes |
| `classBridge_of_strips` | `BridgeOperator.lean` | `ClassBridge` from any strip rule with `Reads` and `Rare` |
| `classBridge` | `BridgeOperatorProof.lean` | `ClassBridge`, with the rule of `FluxBridgeSigned.lean` and the rarity of `FluxRareMoreCore.lean` |
| `yangMillsMassGapStrong_of_two_boxes` | same | the strong goal, without the hypothesis `bridge` |

## 2. The operator

- The step operator acts on `L²(slices × A³)` with the kernel `K(x, y; β - α)`. It commutes with the shifts, so it splits into one part for each character `χ` of `A³`.
- The part for `χ` acts on `L²(slices)`. Its kernel is the transfer kernel with the weight `χ(c)`, where `c` is the strip rule.
- Lean works with these parts only. The operator on the product space and its commutation with the shifts are not written in Lean [paper]. The trace formula does not need them.
- `c` is odd under reflection, so each part is Hermitian (`cOp_adjoint`). It is compact, and its square is positive. The eigenvalues of the squares are the numbers `μ`.
- Summing over the characters gives, with no error: `|A|³` times the weight of "the strips add up to `k`" is `∑ i, χᵢ(k) μᵢ ^ j` on a torus with `2 j` steps.

## 3. The assembly

- `StripRule`: a magnetic flux for each slice and an electric flux for each step, both Borel, the electric one odd. The rule may depend on the sides of the slice, not on the number of steps.
- `Reads`: outside a set `bad`, a configuration is in exactly one class, and the rule reads this class in all four directions.
- `Rare`: the weight of `bad` is below each power of the spacing, on all tori in range. This is the form of `good_rare`.
- The error of each comparison is the weight of `bad`, once. `twisted_of_abs_char` turns it into an error relative to the class zero.
- `PowerRare` follows from `Reads` and `Rare` on the cube (`StripData.power`). `powerRare_sameMag` is therefore not used.
- No clause of `Bridge` had to be changed.

## 4. The strong goal now

`yangMillsMassGapStrong_of_two_boxes` has these hypotheses:

- `published`: the published theorem with `PowerInsertions`;
- `covers : CoversAssumed`: classical, assumed;
- `pair`: `∃ Q, OnePair C Q 0.01 0.001` for simply connected groups, **open**;
- `seed`: `ClassSeed` for the other groups, **open**. It asks for confinement as well as a gap (`CoverSeedReferee.md`).

## 5. Checks

- Each file was compiled alone with `LEAN_NUM_THREADS=2` into a temporary folder. No `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- Not run: `lake build`, `check.sh`. Nobody else has read these files yet.

**For the integrator**

- Import `MassGap.BridgeOperatorProof`. It needs `FluxBridgeSigned`, `FluxRareMoreSigned`, `FluxRareMoreCore`, `FluxRareMoreDivide`, `AveragedCoreSetGap` and `CoverSeedAll`.
- Audit: `YangMills.BridgeOp.exists_twist_family`, `exists_box_family`, `hasSum_block_box`, `isOpen_classSet`, `classZ_perm`, `classBridge_of_strips`, `classBridge`, `yangMillsMassGapStrong_of_two_boxes`.
- The files use only `H`, `π`, `continuous`, `surj`, `Z`, `ι`, `ι_add` and the kernel separation of `FluxCover`, apart from what `BridgeSigned` uses.
- The comments in `CoverSeedGap.lean`, `CoverSeedAll.lean` and `CoverSeed.md` still call `ClassBridge` not proved.
