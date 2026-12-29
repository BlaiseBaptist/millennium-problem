import MassGap.Target
import MassGap.BoxTest

/-! The target follows from three inputs. The inputs are `Prop`s, not axioms or
theorems: none is proved in this project. The implication is proved. -/

noncomputable section
namespace YangMills
open Function

/-- INPUT 1 (open problem). The published construction can be chosen so that some
box passes the test. -/
def ConstructionPassingBox : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ C.BoxPasses ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ,
    StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q)

/-- INPUT 2 (claimed by others under extra facts about the construction; it may need
more hypotheses than `Properties`). A passing box gives an energy gap in the limit. -/
def BoxTransfer : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g), g.IsSimple →
  WilsonRegularity C → C.BoxPasses → ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order →
    T.Properties order → ∃ Δ : ℝ, 0 < Δ ∧ T.theory.EnergyGap Δ

/-- INPUT 3 (expected to be provable from the trace test). The Hilbert space is larger
than the vacuum line. -/
def ExcitedState : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g), g.IsSimple →
  WilsonRegularity C → ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order →
    T.Properties order → ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ

theorem existenceAndMassGap_of_inputs (box : ConstructionPassingBox)
    (transfer : BoxTransfer) (excited : ExcitedState) : ExistenceAndMassGap := by
  intro g hg
  obtain ⟨C, reg, pass, orders⟩ := box g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props⟩ := orders p hp
  have ho : StrictMono (p ∘ q) := hp.comp hq
  obtain ⟨ψ, hψ⟩ := excited g C hg reg _ T ho props
  exact ⟨q, hq, T, props, transfer g C hg reg pass _ T ho props,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

end YangMills
