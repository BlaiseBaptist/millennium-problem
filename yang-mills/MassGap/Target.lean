import ChallengeSpec
import MassGap.Gap

/-! The statement to prove. It is `JointExistence` (the published existence theorem)
with one more conclusion, about the same Wightman theory: a mass gap. -/

noncomputable section
namespace YangMills
open Function

/-- Existence and mass gap, for every compact group with simple nonabelian Lie algebra. -/
def ExistenceAndMassGap : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.theory.HasMassGap

/-- The target contains the published existence theorem. -/
theorem ExistenceAndMassGap.jointExistence (h : ExistenceAndMassGap) : JointExistence := by
  intro g hg
  obtain ⟨C, reg, orders⟩ := h g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, _⟩ := orders p hp
  exact ⟨q, hq, T, props⟩

end YangMills
