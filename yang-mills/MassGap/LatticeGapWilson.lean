import MassGap.BoxSpectral
import MassGap.LatticeGap

/-! `BoxSpectral` proves the two facts about Wilson partition functions that `LatticeGap`
assumes. So a passing box gives a lattice gap in physical units, with no further input.
Whether boxes pass is the open problem; nothing here says so. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter

/-- Side symmetry and the transfer-matrix trace hold for Wilson partition functions. -/
theorem wilsonTransferFacts (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) :
    WilsonTransferFacts g haar β where
  symm σ L := partitionFunction_perm g haar β L σ
  trace L hL := by
    obtain ⟨ι, _, μ, _, h0, _, hs⟩ := partitionFunction_eigen_family g haar hβ L fun i _ => hL i
    exact ⟨ι, μ, fun i => (h0 i).le, fun t ht => hs t ht⟩

/-- **Box test ⇒ lattice gap in physical units.** If boxes of one physical size pass, then for
some `R`, all large periods and frequently in the spacing, the transfer matrix has a gap of at
least `1/(100 R)` per unit of physical length. -/
theorem WilsonFamily.physicalGap_of_passes {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (pass : C.BoxPasses) :
    ∃ R : ℕ+, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      C.PhysicalGap (1 / (100 * (R : ℝ))) N p := by
  haveI := C.probability
  haveI := C.invariantHaar
  exact physicalGap_of_boxPasses reg (fun _ hβ => wilsonTransferFacts g C.haar hβ) pass

end YangMills
