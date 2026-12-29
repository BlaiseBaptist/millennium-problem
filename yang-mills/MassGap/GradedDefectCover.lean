import MassGap.GradedDefectLimit
import MassGap.FluxCoverGraded

/-! # Any finite central cover: the strong goal from labelled sectors

**The mass gap is not proved.** `LabelledCore` is **open** here. It has two parts: the graded criterion in the flux sectors, and labels
with smooth configurations. For double covers by `SU(2)` the second part is proved (`labelledCore_of_rule`). For a general `FluxCover`
it is not proved. It speaks about configurations only. `CoreGrowth` does not occur. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Defect
open YangMills.LocalBox YangMills.Transfer
open YangMills.FluxReach (sparseBy fluxCoreBy isOpen_sparseBy)

variable {g : GaugeGroup}

/-- `massGapStrongFor_of_graded` without `CoreGrowth`. `δ` and `c` are those of `ruleReached`. -/
theorem massGapStrongFor_of_labelled (κ : YangMills.FluxCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ (M : Type) [Fintype M] (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C →
      LabelledCore C (FluxCover.sectors C κ δ c) (fluxCoreBy c C (FluxCover.coverAt κ δ)) M → YangMillsMassGapStrongFor g := by
  obtain ⟨δ, c, hδ, hc, hr⟩ := FluxCover.ruleReached κ
  refine ⟨δ, c, hδ, hc, fun M _ B C hC ins core => ⟨B, C, hC.withMassGap_of_pairDecay ?_⟩⟩
  have real := hC.upstream
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  exact pairDecay_of_labelled real (fun N p => haveI := borel_configuration (g := g) (Transfer.side C N p)
      (isOpen_sparseBy c (FluxCover.coverAt κ δ) _ _ _).measurableSet) (corePositive_rule _ _) core
    (coreCovered_of_reached (coreReached_of_rule (hr C))) (coreRare_of_power ins (FluxCover.powerRare κ hc real.construction.1 even hδ))

end YangMills.Defect

#print axioms YangMills.Defect.massGapStrongFor_of_labelled
