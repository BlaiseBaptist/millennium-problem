import YangMills.TrackD.Lip
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Track CA: a chordal 1-Lipschitz function on SU(2) is a uniform limit of `C¹` 1-Lipschitz functions on ℍ
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff Convolution NNReal

noncomputable section

namespace YangMills.TrackCA

open TrackD

/-- Extension from `S³` to `ℍ` with the same Lipschitz constant. -/
theorem exists_ext {f : S2 → ℝ} (hf : Lip1 f) :
    ∃ g : ℍ[ℝ] → ℝ, LipschitzWith 1 g ∧ ∀ U, g (qt U) = f U := by
  have h : LipschitzOnWith 1 (fun x => f (Function.invFun qt x)) (Set.range qt) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [Function.leftInverse_invFun qt_injective s, Function.leftInverse_invFun qt_injective t,
      NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact hf s t
  obtain ⟨g, hg, he⟩ := h.extend_real
  refine ⟨g, hg, fun U => ?_⟩
  rw [← he ⟨U, rfl⟩]
  exact congrArg f (Function.leftInverse_invFun qt_injective U)

/-- Smoothing by convolution. -/
theorem exists_smooth {g : ℍ[ℝ] → ℝ} (hg : LipschitzWith 1 g) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℍ[ℝ] → ℝ, ContDiff ℝ 1 F ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ 1) ∧ ∀ x, |F x - g x| ≤ ε := by
  letI : MeasurableSpace ℍ[ℝ] := borel _
  haveI : BorelSpace ℍ[ℝ] := ⟨rfl⟩
  let μ : Measure ℍ[ℝ] := Measure.addHaar
  let φ : ContDiffBump (0 : ℍ[ℝ]) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have cg := hg.continuous
  let F : ℍ[ℝ] → ℝ := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hsmooth : ContDiff ℝ 1 F :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (cg.locallyIntegrable (μ := μ))
  have hex := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed (cg.locallyIntegrable (μ := μ))
  have hlip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have e : F x - F y = ∫ t, φ.normed μ t * (g (x - t) - g (y - t)) ∂μ := by
      have h1 := hex x
      have h2 := hex y
      simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1 h2
      simp only [F, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub h1 h2]
      congr 1; funext t; ring
    rw [e]
    refine abs_integral_le_integral_abs.trans ?_
    have hi : Integrable (φ.normed μ) μ := φ.integrable_normed
    calc _ ≤ ∫ t, φ.normed μ t * dist x y ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _)
            (hi.mul_const _)
          refine Filter.Eventually.of_forall fun t => ?_
          show |φ.normed μ t * (g (x - t) - g (y - t))| ≤ φ.normed μ t * dist x y
          rw [abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
          have := hg.dist_le_mul (x - t) (y - t)
          rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_sub_right] at this
      _ = dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  refine ⟨F, hsmooth, fun x => ?_, fun x => ?_⟩
  · simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  · have := φ.dist_normed_convolution_le (μ := μ) (g := g) (x₀ := x) (ε := ε)
      cg.aestronglyMeasurable (fun y hy => by
        have h := hg.dist_le_mul y x
        rw [NNReal.coe_one, one_mul] at h
        exact h.trans (Metric.mem_ball.1 hy).le)
    rwa [Real.dist_eq] at this

end YangMills.TrackCA
