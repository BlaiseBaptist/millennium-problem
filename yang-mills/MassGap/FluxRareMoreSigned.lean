import MassGap.FluxRareMoreCore
import MassGap.FluxBridgeSigned

/-! # `PowerRare` for a finite central cover

**The mass gap is not proved.** `powerRare_sameMag` of `FluxRareMoreCore.lean` for fluxes in any finite abelian group: the configurations with one magnetic flux in all slices, along any axis. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxRare.Signed
open Filter
open YangMills.LocalBox (PowerRare)
open YangMills.Transfer (side)

variable {g : GaugeGroup}

/-- **`PowerRare` for the configurations with one magnetic flux in all slices**, for any finite central cover. The radii are those of the bound for the bad configurations on all tori. -/
theorem powerRare_sameMag (κ : YangMills.FiniteCover g) {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) :
    ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, (∀ p, Rare C (BridgeSigned.cut κ) ρ₁ ρ₂ ρ₃ ρ₅ p) ∧
      ∀ a : Axis, (∀ N p, MeasurableSet (BridgeSigned.SameMag κ (ρ₂ N) a fun _ => side C N p)) ∧
        PowerRare C fun N p => BridgeSigned.SameMag κ (ρ₂ N) a fun _ => side C N p := by
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h, all, -⟩ := good_rare_core reg even (BridgeSigned.cut_pos κ)
  refine ⟨ρ₁, ρ₂, ρ₃, ρ₅, h, fun a => ⟨fun N p => BridgeSigned.measurableSet_sameMag κ _ a _, all _ (fun N p => BridgeSigned.measurableSet_sameMag κ _ a _) ?_⟩⟩
  exact Eventually.of_forall fun p => Eventually.of_forall fun N f U hU =>
    BridgeSigned.good_subset_sameMag κ (fun _ => side C N p) _ _ _ _ _ f.1 f.2.1 f.2.2.1 f.2.2.2 a hU

end YangMills.FluxRare.Signed

#print axioms YangMills.FluxRare.Signed.powerRare_sameMag
