import MassGap.FluxSectorsClean
import MassGap.FluxBridgeTame

/-! # Configurations with rare large plaquettes

Definitions only. `Good` says that the large plaquettes form short chains on five scales. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxBridge
open MeasureTheory

variable {g : GaugeGroup} {L : Axis → ℕ+}

instance neZeroSide (i : Axis) : NeZero (L i).val := ⟨(L i).ne_zero⟩

/-- The sites of the plaquettes with action at least `t`. -/
def Big (t : ℝ) (U : BoxConfiguration g L) : Set (Cochain.Pt fun i => (L i).val) :=
  {x | ∃ p : Directions, t ≤ LocalBox.act (boxPlaquette U x p.val.1 p.val.2)}

/-- The large plaquettes form short chains, on five scales. -/
structure Good (t : ℝ) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (U : BoxConfiguration g L) : Prop where
  one : Tame 1 ρ₁ (Nb 1 (Big t U))
  two : Tame 2 ρ₂ (Nb (ρ₁ + 2) (Big t U))
  three : Tame 2 ρ₃ (Nb (ρ₂ + 2) (Big t U))
  four : Tame 1 r (Nb (ρ₂ + ρ₃ + 3) (Big t U))
  five : Tame 1 ρ₅ (Nb (r + ρ₂ + ρ₃ + 4) (Big t U))

/-- The weight of the other configurations. -/
def badW (haar : Measure g.image) (β t : ℝ) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, {U | ¬ Good t ρ₁ ρ₂ ρ₃ r ρ₅ U}.indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar)

end YangMills.FluxBridge
