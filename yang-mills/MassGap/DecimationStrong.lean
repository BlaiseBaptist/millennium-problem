import MassGap.DecimationSU2
import MassGap.StrongAssembly

/-! # The strong SU(2) goal from one decimation step and a comparison of spacings

Not a proof of the mass gap. The hypotheses are those of `DecimationSU2.lean`, with the full published
existence theorem in place of `UpstreamExistence`. -/

set_option autoImplicit false
namespace YangMills
open TrackME WilsonFamily
open Sanity (SU2)

/-- **The strong SU(2) goal.** `published` is the full published existence theorem, not verified by us.
`oneStep` (infrared) and `compare` (ultraviolet) are **open**; see `su2_massGap_of_oneStep`. -/
theorem su2_massGapStrong_of_oneStep (published : UpstreamFullExistence) {δ A : ℝ} {L₀ : ℕ}
    (hL₀ : 2 ≤ L₀) (hA : 4 < A) (hδ : δ ≤ 0.058) (oneStep : OneStep δ L₀ A)
    (compare : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ σ : ℝ, A * Real.log 2 < (1 + σ) * scaleRate ∧ C.CarriesUpTo σ 0.05) : YangMillsMassGapStrongFor SU2 := by
  refine su2_massGapStrong published fun B C hBC => ?_
  obtain ⟨σ, h1, h4⟩ := compare B C hBC
  have hC := hBC.upstream
  have reg := hC.construction.1
  exact seedAlong_of_oneStepAlong hC (by omega) hA hδ (sigma_pos hA h1) h1
    (oneStepAlong_of_oneStep reg (by linarith) oneStep)
    (h4.transfers reg le_rfl)

end YangMills

#print axioms YangMills.su2_massGapStrong_of_oneStep
