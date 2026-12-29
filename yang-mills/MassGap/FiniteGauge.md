# The finite criterion up to gauge

**The mass gap is not proved.** Track RF. `FiniteCriterionGauge` is open at weak coupling.
Labels: [Lean] checked, [paper] argued here, not formalized.

## 1. Verdict

1. **It works, with no loss.** `FiniteCriterion → FiniteCriterionGauge → SeedAlongCouplings →` SU(2) goal [Lean]. `cells`, `steps`, `badBlock` and the error 0.0142 are
   unchanged. The good sets and the cell size stay free. The last arrow uses the published existence theorem, as before.
2. **The crux is an equivalence.** Testing the two slices only with functions that are gauge invariant in each slice separately is the same as testing with all functions, with the
   same number [Lean].
3. **Boundary cells may be changed one at a time.** Fields on the way need not be typical, and a gauge transformation of the boundary is free [Lean]. What is still missing is the estimate of
   each step (section 5).
4. **The gain is in the proof, not in the strength.** Gauge transformations inside a block were free already in `FiniteCriterion` [Lean]. The infrared problem is untouched.
5. **The SO(3) trap is avoided.** For `ℤ₂` at large `β` the new criterion is false too, for every choice of good sets [Lean].

## 2. The crux

A gauge transformation of the torus can take any values on the two slices, since they lie at different times. It preserves the Wilson law. So `F` can be replaced by its average over the
gauge group. The average has the same mean in the joint law and in the product law, and it is invariant in each slice. No property of the transfer operator is used, and
`UltraSlab.lean` stays as it is.

`slabIndep_iff_inv`, `boxIndep_iff_inv`, `defectAt_le_of_boxIndepInv`.

## 3. The definition, and why it composes

`CoupledUpTo σ cell D U V γ`: `γ` is a law of pairs whose marginals agree with the two heat baths **on gauge invariant functions**. `ContractsUpTo` asks for such a `γ` for each two good boundaries, with

`∫ dis z dγ ≤ ∑ y, k i y z · dis y U V` for **every** cell `z` of the torus, and `∑ i, ∑ y, k i y z ≤ #blocks - δ · #{i | z ∈ block i}`.

- **This is the version with one gauge transformation for each step.** If `(q₁, q₂)` is an ordinary coupling and `g` depends on the pair, the law of `(q₁, g q₂)` qualifies (`CoupledUpTo.of_moved`).
  `g` need not be remembered: the heat bath maps invariant functions to invariant functions, so the next step cannot see it.
- **Cells outside the block count.** `g` can spoil the agreement there. If only cells in the block were counted, the steps would not compose, and a flux could be pushed out of sight.
- **Good sets need not be invariant.** The pair is first moved by one common random gauge transformation. This keeps `dis`, and the mean cost stays `2 P((G i)ᶜ)`. So `badBlock` is unchanged.

## 4. Conserved quantities

| Quantity | Finding |
|---|---|
| Holonomy around the torus | A gauge transformation of the torus is periodic, so the trace of the holonomy is invariant and is tested. For `ℤ₂`: `hol_gauge` [Lean] |
| Centre transformation (`-1` on a wall) | Not a gauge transformation of the torus: `flip_ne_gauge` for `ℤ₂` [Lean]. For SU(2) it changes the sign of the trace of the holonomy, so the same holds wherever that trace is not 0 [paper]. The wall can be moved, but its cells are counted wherever it is |
| `ℤ₂`, large `β` | `not_blocksGoodGauge_Z2` [Lean]. `β₀` depends on the torus |
| SU(2) | No flux class is kept by box updates, since SU(2) is simply connected. The centre symmetry then excludes the criterion only if the torus remembers the sign of the holonomy, that is, if it is deconfined. That is a true failure of the seed, not an artefact [paper] |
| SO(3) | The trap of `Averaged.md` section 11 remains: flux classes are conserved, so the criterion should fail [paper] |

The control follows from the theorem itself: the new criterion implies `BoxIndep` for **all** functions, so it cannot hold where any function of the two slices is conserved.

## 5. What this buys for a proof

**Now possible** [Lean].

- `CoupledUpTo.trans`, `chain`: couplings for `U → W` and `W → V` give one for `U → V`, and the disagreements add. Nothing is asked of `W`.
- `CoupledUpTo.refl_move`: the step `W → g · W` costs 0 in every cell.
- `contractsUpTo_of_paths`: so contraction follows from paths. Only the ends must be good, and the exceptional sets are paid for only at the ends.

**Are wild fields on the way avoided?** At the lattice scale, yes, for SU(2) [paper].

- Without a gauge transformation, `U` on some cells and `V` on others gives plaquettes of size 1 where they meet, although each field is smooth in its own gauge.
- Choose `g` with `g · V` close to `U` in one common smooth gauge, and `g = 1` on cells where `U = V`. Cells meet in 3-dimensional faces. The obstructions there lie in `π₀`, `π₁` and `π₂` of the group. They
  vanish for SU(2). For SO(3) `π₁ = ℤ₂` gives a flux obstruction, which is the trap again.
- `g = 1` where `U = V` is needed because the bound charges only cells with `U ≠ V`.

**Missing.**

1. **A sharp cut is still rough.** `U` and `g · V` differ by independent noise and by a smooth field of size `1/L` for a cell of side `L`. With `D` steps per cell the smooth jump alone costs about `β (1/D)²` for
   each of `D³` plaquettes, so `β D`. This diverges as the spacing goes to 0. The fields must be interpolated across a cell. One step then changes up to `3⁴` cells. The path theorem allows this.
2. **Each step needs an estimate for interpolated fields.** These are not typical, so no probability bound helps. One needs a deterministic class of fields that contains typical fields and is stable under
   interpolation, with contraction for the whole class.
3. **The common gauge is smooth only up to the correlation length.** Cells are larger than that, so `U` and `g · V` are not close at the cell scale. This is a problem of strong fields, not of gauge fixing.
4. **The infrared input**, unchanged: a changed cell must be forgotten within a few cells.

**How much weaker is the statement?** `coupling_of_moved` [Lean]: a gauge transformation that moves only links of the block can be removed, with exactly the same disagreement. The new coupling is `(h q₁, h g q₂)` with `h`
random. So the two criteria can differ only through gauge transformations that reach links at or outside the edge of the block. If `g = 1` except within `r` cells of the changed cells, only edge cells
near them are affected, and I expect the same criterion up to a cost of order `r³/R` [paper].

## 6. Names

| Result | Name | File |
|---|---|---|
| Symmetry, coupling and contraction up to it, weaker than `ContractsAt` | `Sym`, `CoupledUpTo`, `ContractsUpTo`, `contractsUpTo_of_contractsAt` | `FiniteGauge.lean` |
| Independence for invariant observables | `invariant_osc`, `joint_invariant`, `slabs_invariant` | `FiniteGauge.lean` |
| Invariant observables are enough | `slabIndep_iff_inv`, `boxIndep_iff_inv`, `defectAt_le_of_boxIndepInv` | `FiniteGaugeSlab.lean` |
| Criterion, seed, SU(2) goal | `BlocksGoodGauge`, `FiniteCriterionGauge`, `finiteCriterionGauge_of_finiteCriterion`, `seedAlongCouplings_of_finiteCriterionGauge`, `su2_massGapStrong_of_finiteCriterionGauge` | `FiniteGaugeCriterion.lean` |
| Steps along a path | `CoupledUpTo.trans`, `CoupledUpTo.chain`, `CoupledUpTo.refl_move`, `contractsUpTo_of_paths` | `FiniteGaugePath.lean` |
| Gauge freedom inside a block | `heat_move`, `coupling_of_moved` | `FiniteGaugeBulk.lean` |
| Controls | `hol_gauge`, `flip_ne_gauge`, `not_blocksGoodGauge_Z2` | `FiniteGaugeControl.lean` |

`seedAlongCouplings_of_boxIndep` is the numerical half of the old proof as a separate theorem.

**Checks.** Each file with `lake env lean` and `LEAN_NUM_THREADS=2`, in the order `FiniteGauge`, `FiniteGaugeSlab`, `FiniteGaugeCriterion`, `FiniteGaugePath`, `FiniteGaugeBulk`, `FiniteGaugeControl`. The files import each other, so
the compiled ones were kept in a temporary folder. No `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake build`, `check.sh`.
**For the integrator:** import the six files in `MassGap.lean`. Audit lines: `boxIndep_iff_inv`, `su2_massGapStrong_of_finiteCriterionGauge`, `contractsUpTo_of_paths`, `coupling_of_moved`, `not_blocksGoodGauge_Z2`.
