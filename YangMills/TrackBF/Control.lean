import YangMills.TrackBF.Seed
import YangMills.TrackJ.Wilson

/-!
# Track BF.4: ℤ₂ lattice gauge theory as a control for T2

A genuine 4D Wilson theory which is `WilsonLike` (Track J) and has no seed at any scale for `β ≥ 1`.
-/

set_option autoImplicit false

open YangMillsMassGap.G5A
open YangMills.TrackE (z2)
open YangMills.TrackJ

namespace YangMills.TrackBF

/-- **The control**: the ℤ₂ Wilson theory is `WilsonLike`, contains the centre element `-1`, and has
no seed at any `L` for any `β ≥ 1`. -/
theorem z2_control : WilsonLike (wilsonZ z2) ∧
    (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ z2.carrier ∧
    (∀ β : ℝ, 1 ≤ β → ∀ L, ¬ SeedAtOf (wilsonZ z2) β L) ∧ ¬ AllCouplingsOf (wilsonZ z2) :=
  ⟨wilson_wilsonLike z2, neg_one_mem_z2, fun _ hβ L => z2_no_seed hβ L, z2_not_allCouplings⟩

/-- **No proof of T2 can be uniform in the gauge group.** -/
theorem not_forall_group_allCouplings :
    ¬ ∀ (d : ℕ) (G : UGroup d) (β : ℝ), 0 ≤ β → ∃ L, SeedAt G β L :=
  fun h => z2_not_allCouplings (h 1 z2)

/-- **The step-scaling input cannot be uniform in the gauge group** once `U > 3 log 2`. -/
theorem not_forall_group_stepDrop {U : ℝ} (hU : 3 * Real.log 2 < U) :
    ¬ ∀ (d : ℕ) (G : UGroup d), ∃ η L₀, 0 < η ∧ StepDrop G U η L₀ := fun h => by
  obtain ⟨η, L₀, hη, hs⟩ := h 1 z2
  exact z2_not_stepDrop hU hη L₀ hs

end YangMills.TrackBF

#print axioms YangMills.TrackBF.z2_control
#print axioms YangMills.TrackBF.not_forall_group_allCouplings
#print axioms YangMills.TrackBF.not_forall_group_stepDrop
