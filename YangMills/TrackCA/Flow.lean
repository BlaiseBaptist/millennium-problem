import YangMills.TrackCA.Moment
import YangMills.TrackCA.Ball

/-!
# Track CA: the ball flow for smooth functions

For `F ∈ C¹(ℍ)` with `‖DF‖ ≤ 1` and `|F - m₀| ≤ 2` on the unit ball, `|e| = 1`, `|a|² ≤ 4`,
`∫ (F - m₀)(⟨e,u⟩ + κ) e^{⟨a,u⟩} dσ ≤ Z(a)/4` with an explicit constant `κ`. The field is
`e^{⟨a,x⟩}(e + c α x + c γ a)`, `c = ⟨a,e⟩`; it crosses the interior of the ball, and this is what
improves `√3/6` to `1/4`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackCA

open TrackD

theorem norm_field_sq {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (p q : ℝ) (U : S2) :
    ‖e + p • qt U + q • a‖ ^ 2 = 1 + p ^ 2 + q ^ 2 * ‖a‖ ^ 2 + 2 * p * ⟪e, qt U⟫_ℝ
      + 2 * q * ⟪a, e⟫_ℝ + 2 * p * q * ⟪a, qt U⟫_ℝ := by
  rw [@norm_add_sq_real, @norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_right, norm_smul, norm_smul, he, norm_qt, real_inner_comm a e,
    real_inner_comm a (qt U), mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp
  ring

theorem flow_smooth {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) (hg : ∀ x, ‖fderiv ℝ F x‖ ≤ 1)
    {m0 : ℝ} (hb : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ U : S2, |F (r • qt U) - m0| ≤ 2)
    {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) :
    ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1)
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig ≤ 1 / 4 * vN a fun _ => 1 := by
  have cq := continuous_qt
  have cF := hF.continuous
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set A := ‖a‖ ^ 2 with hA
  set c := ⟪a, e⟫_ℝ with hc
  have hA0 : 0 ≤ A := sq_nonneg _
  have hcA : c ^ 2 ≤ A := by
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at this
  let G : ℍ[ℝ] → ℝ := fun x => (F x - m0) * Real.exp ⟪a, x⟫_ℝ
  have hG : ContDiff ℝ 1 G := (hF.sub contDiff_const).mul (contDiff_inner_left a).exp
  have cG := hG.continuous
  have dG : ∀ x v, fderiv ℝ G x v
      = Real.exp ⟪a, x⟫_ℝ * fderiv ℝ F x v + Real.exp ⟪a, x⟫_ℝ * (F x - m0) * ⟪a, v⟫_ℝ := by
    intro x v
    have h := (((hF.differentiable one_ne_zero x).hasFDerivAt).sub_const m0).fun_mul
      (hasFDerivAt_inner a x).exp
    have h' : fderiv ℝ G x = _ := h.fderiv
    rw [h']
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  let Φ : ℝ → ℝ := fun r => (r ^ 3 * ∫ U, G (r • qt U) * ⟪e, qt U⟫_ℝ ∂sig)
    + c * (al A r * r) * (r ^ 3 * ∫ U, G (r • qt U) ∂sig)
    + c * ga r * (r ^ 3 * ∫ U, G (r • qt U) * ⟪a, qt U⟫_ℝ ∂sig)
  let w : ℝ → S2 → ℍ[ℝ] := fun r U => e + (c * al A r * r) • qt U + (c * ga r) • a
  let I : ℝ → S2 → ℝ := fun r U => Real.exp ⟪a, r • qt U⟫_ℝ
    * (fderiv ℝ F (r • qt U) (w r U) + (F (r • qt U) - m0) * (c * bb A r * (r * ⟪a, qt U⟫_ℝ)))
  have dal : ∀ r, HasDerivAt (fun r => al A r * r) (al A r - A * r ^ 2 / 24) r := by
    intro r
    have h := (((((hasDerivAt_pow 2 r).const_mul 2).const_sub 3).const_mul A).div_const 96).const_add
      (-1 / 4 : ℝ)
    refine (h.mul (hasDerivAt_id' r)).congr_deriv ?_
    unfold al; norm_num; ring
  have dga : ∀ r, HasDerivAt ga (r / 4) r := by
    intro r
    refine (((hasDerivAt_pow 2 r).const_sub 1).neg.div_const 8).congr_deriv ?_
    norm_num; ring
  have dΦ : ∀ r, HasDerivAt Φ (r ^ 3 * ∫ U, I r U ∂sig) r := by
    intro r
    have h1 := hasDerivAt_flux hG e r
    have h2 := (((dal r).const_mul c)).mul (hasDerivAt_mass hG r)
    have h3 := ((dga r).const_mul c).mul (hasDerivAt_flux hG a r)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have cE : Continuous fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ := by fun_prop
    have cFr : Continuous fun U : S2 => F (r • qt U) - m0 := by fun_prop
    have cDr : Continuous fun U : S2 => fderiv ℝ F (r • qt U) := hD.comp (by fun_prop)
    have iP : ∀ v : S2 → ℍ[ℝ], Continuous v → Integrable (fun U : S2 =>
        Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (v U)) sig := fun v hv =>
      intg (cE.mul (cDr.clm_apply hv))
    have iQ : Integrable (fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)) sig :=
      intg (cE.mul cFr)
    have iR : Integrable (fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)
        * ⟪a, qt U⟫_ℝ) sig := intg ((cE.mul cFr).mul (by fun_prop))
    have e1 : ∫ U, fderiv ℝ G (r • qt U) e ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) e ∂sig)
          + (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig) * c := by
      simp only [dG]
      rw [integral_add (iP _ continuous_const) (iQ.mul_const _), integral_mul_const]
    have e2 : ∫ U, fderiv ℝ G (r • qt U) (qt U) ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (qt U) ∂sig)
          + ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) * ⟪a, qt U⟫_ℝ ∂sig := by
      simp only [dG]
      rw [integral_add (iP _ cq) iR]
    have e3 : ∫ U, fderiv ℝ G (r • qt U) a ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) a ∂sig)
          + (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig) * A := by
      simp only [dG]
      rw [integral_add (iP _ continuous_const) (iQ.mul_const _), integral_mul_const,
        real_inner_self_eq_norm_sq]
    have e4 : ∫ U, G (r • qt U) ∂sig
        = ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig := by
      congr 1; funext U; simp only [G]; ring
    have e5 : ∫ U, G (r • qt U) * ⟪a, qt U⟫_ℝ ∂sig
        = ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) * ⟪a, qt U⟫_ℝ ∂sig := by
      congr 1; funext U; simp only [G]; ring
    have e6 : ∫ U, I r U ∂sig
        = ((∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) e ∂sig)
          + (c * al A r * r) * ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (qt U) ∂sig)
          + (c * ga r) * (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) a ∂sig)
          + (c * bb A r * r) * ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)
              * ⟪a, qt U⟫_ℝ ∂sig := by
      have j1 := iP _ (continuous_const (y := e))
      have j2 := (iP _ cq).const_mul (c * al A r * r)
      have j3 := (iP _ (continuous_const (y := a))).const_mul (c * ga r)
      have j4 := iR.const_mul (c * bb A r * r)
      have j12 := j1.add j2
      simp only [Pi.add_def] at j12
      have j123 := j12.add j3
      simp only [Pi.add_def] at j123
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2, ← integral_add j12 j3, ← integral_add j123 j4]
      congr 1; funext U
      simp only [I, w, map_add, map_smul, smul_eq_mul]
      ring
    rw [e1, e2, e3, e4, e5, e6]
    unfold al ga bb
    ring
  have hI : ∀ r, 0 ≤ r → r ≤ 1 → ∫ U, I r U ∂sig ≤ rad A c r := by
    intro r hr0 hr1
    refine le_trans ?_ (dens_moment he ha hr0 hr1)
    have cw : Continuous (w r) := by fun_prop
    apply integral_mono
    · have cDr : Continuous fun U : S2 => fderiv ℝ F (r • qt U) := hD.comp (by fun_prop)
      exact intg ((by fun_prop : Continuous fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ).mul
        ((cDr.clm_apply cw).add (by fun_prop)))
    · exact intg (by unfold dens evn; fun_prop)
    intro U
    simp only [I]
    rw [inner_smul_right, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hbb : 0 ≤ bb A r := by
      unfold bb
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
      apply div_nonneg (mul_nonneg hA0 (by linarith)); norm_num
    have b1 : fderiv ℝ F (r • qt U) (w r U) ≤ (1 + ‖w r U‖ ^ 2) / 2 := by
      have h1 := (le_abs_self _).trans ((fderiv ℝ F (r • qt U)).le_opNorm (w r U))
      have h2 := mul_le_mul_of_nonneg_right (hg (r • qt U)) (norm_nonneg (w r U))
      nlinarith [sq_nonneg (‖w r U‖ - 1)]
    have b2 : (F (r • qt U) - m0) * (c * bb A r * (r * ⟪a, qt U⟫_ℝ))
        ≤ bb A r * (c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2) := by
      have h1 : (F (r • qt U) - m0) * (c * (r * ⟪a, qt U⟫_ℝ))
          ≤ c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2 := by
        have h2 := (le_abs_self _).trans (le_of_eq
          (abs_mul (F (r • qt U) - m0) (c * (r * ⟪a, qt U⟫_ℝ))))
        have h3 := mul_le_mul_of_nonneg_right (hb r hr0 hr1 U)
          (abs_nonneg (c * (r * ⟪a, qt U⟫_ℝ)))
        have h4 : 2 * |c * (r * ⟪a, qt U⟫_ℝ)| ≤ c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2 := by
          rw [abs_mul, ← sq_abs c, ← sq_abs (r * ⟪a, qt U⟫_ℝ)]
          nlinarith [sq_nonneg (|c| - 2 * |r * ⟪a, qt U⟫_ℝ|)]
        linarith
      calc _ = bb A r * ((F (r • qt U) - m0) * (c * (r * ⟪a, qt U⟫_ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hbb
    have hw := norm_field_sq (a := a) he (c * al A r * r) (c * ga r) U
    rw [← hA, ← hc] at hw
    change ‖w r U‖ ^ 2 = _ at hw
    rw [hw] at b1
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    unfold dens evn
    ring
  have hmono : MonotoneOn (fun r => radInt A (c ^ 2) r - Φ r) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun r _ => ((hasDerivAt_radInt A c r).sub (dΦ r)).continuousAt.continuousWithinAt
    · exact fun r _ =>
        ((hasDerivAt_radInt A c r).sub (dΦ r)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have h := ((hasDerivAt_radInt A c r).sub (dΦ r)).deriv
      change deriv (fun r => radInt A (c ^ 2) r - Φ r) r = _ at h
      rw [h, ← mul_sub]
      exact mul_nonneg (pow_nonneg hr.1.le 3) (sub_nonneg.2 (hI r hr.1.le hr.2.le))
  have h01 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : Φ 0 = 0 := by simp [Φ]
  simp only [radInt_zero, h0, sub_zero] at h01
  have h1 : Φ 1 = ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + c * al A 1)
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig := by
    have hga : ga 1 = 0 := by norm_num [ga]
    simp only [Φ, hga, one_smul, one_pow, one_mul, mul_one, mul_zero, zero_mul, add_zero]
    have i1 : Integrable (fun U : S2 => G (qt U) * ⟪e, qt U⟫_ℝ) sig := intg (by fun_prop)
    have i2 : Integrable (fun U : S2 => G (qt U)) sig := intg (by fun_prop)
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1; funext U; simp only [G]; ring
  rw [← h1]
  have h2 := radInt_one_le (sq_nonneg c) hcA ha
  have h3 := Z_ge' a
  rw [← hA] at h3
  linarith

end YangMills.TrackCA
