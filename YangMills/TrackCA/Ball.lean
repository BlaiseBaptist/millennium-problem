import YangMills.TrackD.Moments

/-!
# Track CA: the divergence theorem in the ball, one radius at a time

For `H ∈ C¹(ℍ)` the flux of `H w` through the sphere of radius `r` has derivative
`r³ ∫ DH(ru)[w] dσ(u)`, and the flux of the radial field is differentiated directly. This replaces
the divergence theorem in the unit ball of `ℝ⁴`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackCA

open TrackD

/-- Derivative in the radius of a spherical average. -/
theorem hasDerivAt_sphere {H : ℍ[ℝ] → ℝ} (hH : ContDiff ℝ 1 H) {g : S2 → ℝ} (hg : Continuous g)
    (r : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ U, H (r • qt U) * g U ∂sig)
      (∫ U, fderiv ℝ H (r • qt U) (qt U) * g U ∂sig) r := by
  have cq := continuous_qt
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have cH := hH.continuous
  let F' : ℝ → S2 → ℝ := fun t U => fderiv ℝ H (t • qt U) (qt U) * g U
  have cF' : Continuous fun p : ℝ × S2 => F' p.1 p.2 :=
    ((hD.comp (by fun_prop : Continuous fun p : ℝ × S2 => p.1 • qt p.2)).clm_apply
      (cq.comp continuous_snd)).mul (hg.comp continuous_snd)
  obtain ⟨C, hC⟩ := (((isCompact_closedBall r 1).prod
    (isCompact_univ (X := S2))).image cF').isBounded.exists_norm_le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sig) (x₀ := r)
    (F := fun t U => H (t • qt U) * g U) (F' := F') (s := Metric.ball r 1)
    (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t => (by fun_prop : Continuous fun U : S2 =>
      H (t • qt U) * g U).aestronglyMeasurable)
    (intg (by fun_prop))
    (cF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U s hs =>
      hC _ ⟨(s, U), ⟨Metric.ball_subset_closedBall hs, trivial⟩, rfl⟩)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U s _ => by
      have h1 : HasDerivAt (fun t : ℝ => t • qt U) (qt U) s := by
        simpa using (hasDerivAt_id' s).smul_const (qt U)
      exact (((hH.differentiable one_ne_zero (s • qt U)).hasFDerivAt.comp_hasDerivAt s h1)).mul_const
        (g U))).2

/-- **Flux of a constant direction through the sphere of radius `r`.** -/
theorem hasDerivAt_flux {H : ℍ[ℝ] → ℝ} (hH : ContDiff ℝ 1 H) (w : ℍ[ℝ]) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ 3 * ∫ U, H (r • qt U) * ⟪w, qt U⟫_ℝ ∂sig)
      (r ^ 3 * ∫ U, fderiv ℝ H (r • qt U) w ∂sig) r := by
  have cq := continuous_qt
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have cD : Continuous fun U : S2 => fderiv ℝ H (r • qt U) := hD.comp (by fun_prop)
  have h := (hasDerivAt_pow 3 r).mul
    (hasDerivAt_sphere hH (g := fun U => ⟪w, qt U⟫_ℝ) (by fun_prop) r)
  refine h.congr_deriv ?_
  have hr : ContDiff ℝ 1 fun u : ℍ[ℝ] => H (r • u) := hH.comp (contDiff_id.const_smul r)
  have b := ibp hr w
  have e : ∀ U : S2, fderiv ℝ (fun u : ℍ[ℝ] => H (r • u)) (qt U) (w - ⟪w, qt U⟫_ℝ • qt U)
      = r * fderiv ℝ H (r • qt U) w - r * (fderiv ℝ H (r • qt U) (qt U) * ⟪w, qt U⟫_ℝ) := by
    intro U
    have h1 : HasFDerivAt (fun u : ℍ[ℝ] => r • u) (r • ContinuousLinearMap.id ℝ ℍ[ℝ]) (qt U) :=
      (hasFDerivAt_id (qt U)).const_smul r
    have h2 := (hH.differentiable one_ne_zero (r • qt U)).hasFDerivAt.comp (qt U) h1
    have h3 : fderiv ℝ (fun u : ℍ[ℝ] => H (r • u)) (qt U)
        = (fderiv ℝ H (r • qt U)).comp (r • ContinuousLinearMap.id ℝ ℍ[ℝ]) := h2.fderiv
    rw [h3]
    simp [map_sub, map_smul]
    ring
  simp only [e] at b
  have i1 : Integrable (fun U : S2 => fderiv ℝ H (r • qt U) w) sig :=
    intg (cD.clm_apply continuous_const)
  have i2 : Integrable (fun U : S2 => fderiv ℝ H (r • qt U) (qt U) * ⟪w, qt U⟫_ℝ) sig :=
    intg ((cD.clm_apply cq).mul (by fun_prop))
  rw [integral_sub (i1.const_mul r) (i2.const_mul r), integral_const_mul, integral_const_mul] at b
  norm_num
  linear_combination (-r ^ 2) * b

/-- **Flux of the radial field**, up to the factor `r`. -/
theorem hasDerivAt_mass {H : ℍ[ℝ] → ℝ} (hH : ContDiff ℝ 1 H) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ 3 * ∫ U, H (r • qt U) ∂sig)
      (3 * r ^ 2 * (∫ U, H (r • qt U) ∂sig) + r ^ 3 * ∫ U, fderiv ℝ H (r • qt U) (qt U) ∂sig) r := by
  have h := (hasDerivAt_pow 3 r).mul (hasDerivAt_sphere hH (g := fun _ => 1) continuous_const r)
  simp only [mul_one] at h
  refine h.congr_deriv ?_
  norm_num

end YangMills.TrackCA
