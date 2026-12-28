import YangMills.TrackD.IBP

/-!
# Track D (ii): Haar moments of two linear functions on S³, and the tilted identity

`mom e a i j = ∫ ⟨e,u⟩^i ⟨a,u⟩^j dσ`, computed by integration by parts, and the identity that
drives the sensitivity bound (`tilted_ibp`).
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackD

theorem hasFDerivAt_inner (a u : ℍ[ℝ]) :
    HasFDerivAt (fun u : ℍ[ℝ] => ⟪a, u⟫_ℝ) (innerSL ℝ a) u := (innerSL ℝ a).hasFDerivAt

theorem contDiff_inner_left (a : ℍ[ℝ]) : ContDiff ℝ 1 fun u : ℍ[ℝ] => ⟪a, u⟫_ℝ :=
  (innerSL ℝ a).contDiff

/-- Mixed moments of `⟨e,u⟩` and `⟨a,u⟩` under Haar measure. -/
def mom (e a : ℍ[ℝ]) (i j : ℕ) : ℝ := ∫ U, ⟪e, qt U⟫_ℝ ^ i * ⟪a, qt U⟫_ℝ ^ j ∂sig

theorem mom_rec (e a : ℍ[ℝ]) (i j : ℕ) :
    ((i : ℝ) + j + 3) * mom e a i (j + 1)
      = i * ⟪a, e⟫_ℝ * mom e a (i - 1) j + j * ⟪a, a⟫_ℝ * mom e a i (j - 1) := by
  have hH : ContDiff ℝ 1 fun u : ℍ[ℝ] => ⟪e, u⟫_ℝ ^ i * ⟪a, u⟫_ℝ ^ j :=
    ((contDiff_inner_left e).pow i).mul ((contDiff_inner_left a).pow j)
  have h := ibp hH a
  have cq := continuous_qt
  have e1 : ∀ U : S2, fderiv ℝ (fun u : ℍ[ℝ] => ⟪e, u⟫_ℝ ^ i * ⟪a, u⟫_ℝ ^ j) (qt U)
        (a - ⟪a, qt U⟫_ℝ • qt U)
      = i * ⟪a, e⟫_ℝ * (⟪e, qt U⟫_ℝ ^ (i - 1) * ⟪a, qt U⟫_ℝ ^ j)
        + j * ⟪a, a⟫_ℝ * (⟪e, qt U⟫_ℝ ^ i * ⟪a, qt U⟫_ℝ ^ (j - 1))
        - (i + j) * (⟪e, qt U⟫_ℝ ^ i * ⟪a, qt U⟫_ℝ ^ (j + 1)) := by
    intro U
    have d := ((hasFDerivAt_inner e (qt U)).pow i).fun_mul ((hasFDerivAt_inner a (qt U)).pow j)
    rw [d.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right, smul_eq_mul, nsmul_eq_mul]
    rw [real_inner_comm a e]
    rcases i with _ | i <;> rcases j with _ | j <;> simp <;> ring
  simp only [e1] at h
  have c1 : ∀ m n : ℕ, Integrable (fun U : S2 => ⟪e, qt U⟫_ℝ ^ m * ⟪a, qt U⟫_ℝ ^ n) sig :=
    fun m n => intg (by fun_prop)
  have i1 : Integrable (fun U : S2 => i * ⟪a, e⟫_ℝ * (⟪e, qt U⟫_ℝ ^ (i - 1) * ⟪a, qt U⟫_ℝ ^ j)
        + j * ⟪a, a⟫_ℝ * (⟪e, qt U⟫_ℝ ^ i * ⟪a, qt U⟫_ℝ ^ (j - 1))) sig :=
    ((c1 _ _).const_mul _).add ((c1 _ _).const_mul _)
  rw [integral_sub i1 ((c1 _ _).const_mul _),
    integral_add ((c1 _ _).const_mul _) ((c1 _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  have e2 : ∫ U, ⟪e, qt U⟫_ℝ ^ i * ⟪a, qt U⟫_ℝ ^ j * ⟪a, qt U⟫_ℝ ∂sig = mom e a i (j + 1) := by
    unfold mom; congr 1; funext U; ring
  rw [e2] at h
  unfold mom at *
  linarith

theorem mom_zero (e a : ℍ[ℝ]) : mom e a 0 0 = 1 := by simp [mom]

theorem mom_swap (e a : ℍ[ℝ]) (i j : ℕ) : mom e a i j = mom a e j i := by
  unfold mom; congr 1; funext U; ring

section Values

variable (e a : ℍ[ℝ])

theorem mom_02 : mom e a 0 2 = ‖a‖ ^ 2 / 4 := by
  have h := mom_rec e a 0 1; have h0 := mom_zero e a
  norm_num [h0] at h; linarith

theorem mom_04 : mom e a 0 4 = (‖a‖ ^ 2) ^ 2 / 8 := by
  have h := mom_rec e a 0 3; norm_num [mom_02] at h; linarith

theorem mom_11 : mom e a 1 1 = ⟪a, e⟫_ℝ / 4 := by
  have h := mom_rec e a 1 0; norm_num [mom_zero] at h; linarith

theorem mom_13 : mom e a 1 3 = ⟪a, e⟫_ℝ * ‖a‖ ^ 2 / 8 := by
  have h := mom_rec e a 1 2; norm_num [mom_02, mom_11] at h; linarith

theorem mom_15 : mom e a 1 5 = 5 * ⟪a, e⟫_ℝ * (‖a‖ ^ 2) ^ 2 / 64 := by
  have h := mom_rec e a 1 4; norm_num [mom_04, mom_13] at h; linarith

theorem mom_20 : mom e a 2 0 = ‖e‖ ^ 2 / 4 := by rw [mom_swap, mom_02]

theorem mom_22 : mom e a 2 2 = (2 * ⟪a, e⟫_ℝ ^ 2 + ‖a‖ ^ 2 * ‖e‖ ^ 2) / 24 := by
  have h := mom_rec e a 2 1; norm_num [mom_11, mom_20] at h; linarith

theorem mom_24 : mom e a 2 4
    = (4 * ⟪a, e⟫_ℝ ^ 2 * ‖a‖ ^ 2 + (‖a‖ ^ 2) ^ 2 * ‖e‖ ^ 2) / 64 := by
  have h := mom_rec e a 2 3; norm_num [mom_13, mom_22] at h; linarith

theorem mom_26 : mom e a 2 6
    = (6 * ⟪a, e⟫_ℝ ^ 2 * (‖a‖ ^ 2) ^ 2 + (‖a‖ ^ 2) ^ 3 * ‖e‖ ^ 2) / 128 := by
  have h := mom_rec e a 2 5; norm_num [mom_15, mom_24] at h; linarith

end Values

/-- **The tilted identity.** With `X = ⟨e,u⟩`, `Y = ⟨a,u⟩`, the vector field
`(1 − Y/4)(e − X u)` has weighted divergence `−(3X + (cY − XY²)/4 − 3c/4)`, `c = ⟨a,e⟩`:
the quadratic term `XY` cancels. -/
theorem tilted_ibp {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) (e a : ℍ[ℝ]) :
    ∫ U, (1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ
        * fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U) ∂sig
      = ∫ U, F (qt U) * (3 * ⟪e, qt U⟫_ℝ
          + (⟪a, e⟫_ℝ * ⟪a, qt U⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ ^ 2) / 4 - 3 * ⟪a, e⟫_ℝ / 4)
          * Real.exp ⟪a, qt U⟫_ℝ ∂sig := by
  have cq := continuous_qt
  have hw : ContDiff ℝ 1 fun u : ℍ[ℝ] => (1 - ⟪a, u⟫_ℝ / 4) * Real.exp ⟪a, u⟫_ℝ :=
    (contDiff_const.sub ((contDiff_inner_left a).div_const 4)).mul (contDiff_inner_left a).exp
  have h := ibp (hF.mul hw) e
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have cF := hF.continuous
  have e1 : ∀ U : S2, fderiv ℝ (fun u : ℍ[ℝ] => F u * ((1 - ⟪a, u⟫_ℝ / 4) * Real.exp ⟪a, u⟫_ℝ))
        (qt U) (e - ⟪e, qt U⟫_ℝ • qt U)
      = (1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ
          * fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U)
        + F (qt U) * ((3 / 4 - ⟪a, qt U⟫_ℝ / 4) * (⟪a, e⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ)
          * Real.exp ⟪a, qt U⟫_ℝ) := by
    intro U
    have d1 := (((hasFDerivAt_inner a (qt U)).mul_const (4⁻¹ : ℝ)).const_sub 1).fun_mul
      (hasFDerivAt_inner a (qt U)).exp
    have d := ((hF.differentiable one_ne_zero (qt U)).hasFDerivAt).fun_mul d1
    simp only [div_eq_mul_inv]
    rw [d.fderiv]
    simp only [add_apply, smul_apply,
      neg_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right, smul_eq_mul]
    ring
  simp only [e1] at h
  have i1 : Integrable (fun U : S2 => (1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ
          * fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U)) sig := by
    apply intg
    exact (by fun_prop : Continuous fun U : S2 => (1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ).mul
      ((hD.comp cq).clm_apply (by fun_prop))
  have i2 : Integrable (fun U : S2 => F (qt U) * ((3 / 4 - ⟪a, qt U⟫_ℝ / 4)
      * (⟪a, e⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ) * Real.exp ⟪a, qt U⟫_ℝ)) sig :=
    intg (by fun_prop)
  have i3 : Integrable (fun U : S2 => F (qt U) * ((1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ)
      * ⟪e, qt U⟫_ℝ) sig := intg (by fun_prop)
  rw [integral_add i1 i2] at h
  rw [eq_sub_of_add_eq h, ← integral_const_mul, ← integral_sub (i3.const_mul 3) i2]
  congr 1; funext U; ring

end YangMills.TrackD
