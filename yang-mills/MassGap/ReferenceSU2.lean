import MassGap.Reference

/-! # SU(2): the goal from one reference box

Not a proof of the mass gap: every theorem here has two open hypotheses, a comparison (`Carries`) and a
reference box, besides the published theorem, which we have not verified.

`su2Cube β n` is a number that does not depend on the family: it is written with the same `R5.FwG` as
the lattice target of the main project. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter MeasureTheory
open Sanity (SU2)

/-- `16 log Z(n⁴) - log Z((2n)⁴)` for SU(2) with the Wilson action at coupling `β = 4/g²`. -/
def su2Cube (β : ℝ) (n : ℕ) : ℝ :=
  16 * R5.FwG G5A.UGroup.su2 β n n n n -
    R5.FwG G5A.UGroup.su2 β (2 * n) (2 * n) (2 * n) (2 * n)

theorem cubeDefect_SU2 (haar : Measure SU2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (β : ℝ) (n : ℕ+) : cubeDefect SU2 haar β n = su2Cube β n := by
  unfold cubeDefect
  rw [cubeLogZ_eq, cubeLogZ_eq]
  exact congrArg (fun G : G5A.UGroup 2 => 16 * R5.FwG G β n n n n -
    R5.FwG G β (2 * n) (2 * n) (2 * n) (2 * n)) toUGroup_SU2

/-- **The SU(2) goal from one reference box.** Hypotheses:

* `published`: the family has the published properties. Published, not verified by us;
* `carries`: **open.** The value at spacing `M` controls finer spacings, up to `e`;
* `box`: **open.** The reference box passes with room `e`, at all large periods. -/
theorem su2_massGap_of_reference {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    {R : ℕ+} {M : ℕ} {e : ℝ} (carries : C.Carries R M e) (box : C.ReferenceBox R M e) :
    YangMillsMassGapFor SU2 :=
  su2_massGap_of_family published
    (WilsonFamily.seedAlong_of_reference published.construction.1 carries box)

/-- **One inequality.** At unit spacing the published coupling `r` is the same for every period. So the
reference condition is one inequality between two finite-dimensional integrals: no large `p`, no `N`.
`carries` and `box` are **open**. The published `r` is at least about `9 · 10⁵`, so `R` must be
astronomically large; see `Reference.md`. -/
theorem su2_massGap_of_oneBox {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    {R : ℕ+} {e r : ℝ} (carries : C.Carries R 0 e) (hr : ∀ p, C.beta 0 p = r)
    (box : su2Cube r R + e ≤ 0.058) : YangMillsMassGapFor SU2 := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨B, T, -⟩ := id published
  exact su2_massGap_of_reference published carries
    (WilsonFamily.referenceBox_zero T hr (by rwa [cubeDefect_SU2]))

/-- **Finitely many inequalities** at a finer spacing `M`, if the couplings of all large periods lie in a
window `[lo, hi]`. `carries`, `window` (for a useful width) and `grid` are **open**. -/
theorem su2_massGap_of_grid {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    {R : ℕ+} {M : ℕ} {e lo hi δ : ℝ} (carries : C.Carries R M e) (hlo : 0 ≤ lo) (hδ : 0 < δ)
    (window : ∀ᶠ p : ℕ in atTop, C.beta M p ∈ Set.Icc lo hi)
    (grid : ∀ i : ℕ, i ≤ ⌊(hi - lo) / δ⌋₊ →
      su2Cube (lo + i * δ) (R * C.denominator M : ℕ+) + e +
        192 * (((R * C.denominator M : ℕ+) : ℕ) : ℝ) ^ 4 * δ ≤ 0.058) :
    YangMillsMassGapFor SU2 := by
  haveI := C.probability
  haveI := C.invariantHaar
  exact su2_massGap_of_reference published carries
    (WilsonFamily.referenceBox_of_grid hlo hδ window fun i hi => by
      rw [cubeDefect_SU2]; exact grid i hi)

/-- **A reference box off the trajectory**, at any coupling `βr` and any side `n`, for example at the
couplings of simulations (`βr` near 2.4, `n` near 12). `carries` then also crosses from `βr` to weak
coupling. It is **open**, and no method is known: see `cubeDefect_zero` for why it can hide the whole
problem. -/
theorem su2_massGap_of_externalBox {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    {βr e : ℝ} {n : ℕ} {R : ℕ+} (carries : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      C.cubeValue R N p ≤ su2Cube βr n + e) (box : su2Cube βr n + e ≤ 0.058) :
    YangMillsMassGapFor SU2 :=
  su2_massGap_of_family published <| WilsonFamily.seedAlong_of_cubeValue
    published.construction.1 (carries.mono fun _ hp => hp.mono fun _ hN => hN.trans box)

/-- The form with the published existence theorem as the hypothesis. -/
theorem su2_massGap_of_references (published : UpstreamExistence)
    (reference : ∀ C : WilsonFamily SU2, Upstream.Realizes C →
      ∃ (R : ℕ+) (M : ℕ) (e : ℝ), C.Carries R M e ∧ C.ReferenceBox R M e) :
    YangMillsMassGapFor SU2 := by
  obtain ⟨C, hC⟩ := published SU2 Sanity.SU2_isSimple
  obtain ⟨R, M, e, h1, h2⟩ := reference C hC
  exact su2_massGap_of_reference hC h1 h2

/-! ## A warning about strong coupling -/

/-- At zero coupling every box passes, for every group. So a comparison that starts from a strongly
coupled reference box assumes everything, and it must fail for `ℤ₂` and U(1). A comparison is an
ultraviolet statement only if the reference coupling is already weak. -/
theorem cubeDefect_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (n : ℕ+) : cubeDefect g haar 0 n = 0 := by
  have h (L : Axis → ℕ+) : partitionFunction g haar 0 L = 1 := by simp [partitionFunction]
  simp [cubeDefect, cubeLogZ, h]

/-- The precise form of the warning: started from coupling zero, the comparison alone, without any
reference condition, gives the seed. -/
theorem seedAlong_of_carries_from_zero {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) {R n : ℕ+} {e : ℝ} (he : e ≤ 0.058)
    (carries : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      C.cubeValue R N p ≤ cubeDefect g C.haar 0 n + e) : C.SeedAlongCouplings := by
  haveI := C.probability
  rw [cubeDefect_zero, zero_add] at carries
  exact WilsonFamily.seedAlong_of_cubeValue reg
    (carries.mono fun _ hp => hp.mono fun _ hN => hN.trans he)

end YangMills

#print axioms YangMills.su2_massGap_of_reference
#print axioms YangMills.su2_massGap_of_oneBox
#print axioms YangMills.su2_massGap_of_grid
#print axioms YangMills.su2_massGap_of_externalBox
#print axioms YangMills.seedAlong_of_carries_from_zero
