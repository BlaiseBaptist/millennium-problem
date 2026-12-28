import YangMills.TrackSC.Bessel

/-!
# Track SD (1): the covariance constant `1/4` for every field

Under the law `∝ e^{⟨a,u⟩} dσ(u)` on `S³`, a chordal 1-Lipschitz function and `⟨e,u⟩`, `|e| = 1`,
have covariance at most `1/4`, for every `a ∈ ℍ` (`cov_lip`). Tracks CA and SC have this for
`|a|² ≤ 4` and `|a|² ≤ 9/2` with a polynomial field through the ball and a numerical certificate.

Here the field is `e^{⟨a,x⟩} w` with `w = e + c λ x + c γ a`, `c = ⟨a,e⟩`, `Z(r) = ∫ e^{r⟨a,u⟩} dσ`,
`γ = (Z(r)/Z(1) - 1)/|a|²`, `r λ = -Z'(r)/(Z(1)|a|²)`. It is exactly divergence free, and the average of
`(|w|² - 1) e^{⟨a,x⟩}` over the sphere of radius `r` is
`(c²/|a|²) (Z (Z²/Z(1)² - 1) - Z'² Z/(Z(1)² |a|²)) ≤ 0`. So no certificate is needed.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackSD

open TrackD
open TrackCA (hasDerivAt_flux hasDerivAt_mass hasDerivAt_sphere exists_ext exists_smooth norm_field_sq)

variable (a : ℍ[ℝ])

/-- `Z(r) = ∫ e^{⟨a, r u⟩} dσ(u)`. -/
def zf (r : ℝ) : ℝ := ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ ∂sig

/-- `∫ e^{⟨a, r u⟩} ⟨w,u⟩ dσ(u)`. -/
def wf (w : ℍ[ℝ]) (r : ℝ) : ℝ := ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * ⟪w, qt U⟫_ℝ ∂sig

theorem contDiff_ex : ContDiff ℝ 1 fun x : ℍ[ℝ] => Real.exp ⟪a, x⟫_ℝ := (contDiff_inner_left a).exp

theorem fderiv_ex (x v : ℍ[ℝ]) :
    fderiv ℝ (fun x : ℍ[ℝ] => Real.exp ⟪a, x⟫_ℝ) x v = Real.exp ⟪a, x⟫_ℝ * ⟪a, v⟫_ℝ := by
  have h : fderiv ℝ (fun x : ℍ[ℝ] => Real.exp ⟪a, x⟫_ℝ) x = _ := (hasFDerivAt_inner a x).exp.fderiv
  rw [h]; simp

theorem hasDerivAt_zf (r : ℝ) : HasDerivAt (zf a) (wf a a r) r := by
  have h := hasDerivAt_sphere (contDiff_ex a) (g := fun _ => 1) continuous_const r
  simp only [mul_one, fderiv_ex] at h
  exact h

theorem hasDerivAt_wf (w : ℍ[ℝ]) (r : ℝ) :
    HasDerivAt (fun r => r ^ 3 * wf a w r) (r ^ 3 * (⟪a, w⟫_ℝ * zf a r)) r := by
  have h := hasDerivAt_flux (contDiff_ex a) w r
  simp only [fderiv_ex] at h
  refine h.congr_deriv ?_
  rw [integral_mul_const]; unfold zf; ring

/-- The first moment points along `a`. -/
theorem wf_dir (w : ℍ[ℝ]) {r : ℝ} (hr : r ≠ 0) :
    ‖a‖ ^ 2 * wf a w r = ⟪a, w⟫_ℝ * wf a a r := by
  have hd : ∀ r, HasDerivAt (fun r => ‖a‖ ^ 2 * (r ^ 3 * wf a w r) - ⟪a, w⟫_ℝ * (r ^ 3 * wf a a r)) 0 r := by
    intro r
    refine (((hasDerivAt_wf a w r).const_mul _).sub ((hasDerivAt_wf a a r).const_mul _)).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq]; ring
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, sub_self] at h
  have h3 : r ^ 3 ≠ 0 := pow_ne_zero _ hr
  apply mul_left_cancel₀ h3
  linarith

theorem wf_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ wf a a r := by
  have cq := continuous_qt
  have h0 : ∫ U, ⟪a, qt U⟫_ℝ ∂sig = 0 := by
    have := TrackSC.mom_odd a 0
    simpa [mom] using this
  rw [← h0]
  refine integral_mono (intg (by fun_prop)) (intg (by fun_prop)) fun U => ?_
  simp only [inner_smul_right]
  set y := ⟪a, qt U⟫_ℝ
  rcases le_total 0 y with h | h
  · have := Real.one_le_exp (mul_nonneg hr h); nlinarith
  · have := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hr h); nlinarith

theorem zf_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : zf a r ≤ zf a 1 := by
  have hm : MonotoneOn (zf a) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun r _ => (hasDerivAt_zf a r).continuousAt.continuousWithinAt
    · exact fun r _ => (hasDerivAt_zf a r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hasDerivAt_zf a r).deriv]; exact wf_nonneg a hr.1.le
  exact hm ⟨h0, h1⟩ (Set.right_mem_Icc.2 zero_le_one) h1

theorem zf_one : zf a 1 = vN a fun _ => 1 := by unfold zf vN; simp

theorem zf_pos (r : ℝ) : 0 < zf a r := by
  have h := Z_pos (r • a)
  unfold vN at h
  simpa only [one_mul, real_inner_smul_left, zf, inner_smul_right] using h

theorem flow_smooth {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) (hg : ∀ x, ‖fderiv ℝ F x‖ ≤ 1)
    {m0 : ℝ} {e : ℍ[ℝ]} (he : ‖e‖ = 1) :
    ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + ⟪a, e⟫_ℝ * (-(wf a a 1) / (zf a 1 * ‖a‖ ^ 2)))
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig ≤ 1 / 4 * vN a fun _ => 1 := by
  have cq := continuous_qt
  have cF := hF.continuous
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set A := ‖a‖ ^ 2 with hA
  set c := ⟪a, e⟫_ℝ with hc
  set ζ := zf a 1 with hζ
  have hζ0 : 0 < ζ := zf_pos a 1
  have hA0 : 0 ≤ A := sq_nonneg _
  have hcA : c ^ 2 ≤ A := by
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at this
  let c' := c / A
  have hc' : c' * A = c := by
    rcases hA0.eq_or_lt with h | h
    · have : c = 0 := by nlinarith [sq_nonneg c]
      simp [c', ← h, this]
    · exact div_mul_cancel₀ _ h.ne'
  -- `lam` is the coefficient of the unit vector `u`, `gam` the one of `a`
  let lam : ℝ → ℝ := fun r => -(wf a a r) / ζ
  let gam : ℝ → ℝ := fun r => zf a r / ζ - 1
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
    + c' * ((r ^ 3 * lam r) * ∫ U, G (r • qt U) ∂sig)
    + c' * (gam r * (r ^ 3 * ∫ U, G (r • qt U) * ⟪a, qt U⟫_ℝ ∂sig))
  let w : ℝ → S2 → ℍ[ℝ] := fun r U => e + (c' * lam r) • qt U + (c' * gam r) • a
  let I : ℝ → S2 → ℝ := fun r U => Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (w r U)
  have dlam : ∀ r, HasDerivAt (fun r => r ^ 3 * lam r) (-(r ^ 3 * (A * zf a r)) / ζ) r := by
    intro r
    have h := ((hasDerivAt_wf a a r).neg.div_const ζ)
    rw [real_inner_self_eq_norm_sq, ← hA] at h
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_))
    simp only [lam, Pi.neg_apply]; ring
  have dgam : ∀ r, HasDerivAt gam (wf a a r / ζ) r := fun r =>
    ((hasDerivAt_zf a r).div_const ζ).sub_const 1
  have dΦ : ∀ r, HasDerivAt Φ (r ^ 3 * ∫ U, I r U ∂sig) r := by
    intro r
    have h1 := hasDerivAt_flux hG e r
    have h2 := ((dlam r).mul (hasDerivAt_sphere hG (g := fun _ => 1) continuous_const r)).const_mul c'
    have h3 := ((dgam r).mul (hasDerivAt_flux hG a r)).const_mul c'
    simp only [mul_one] at h2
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
          + (c' * lam r) * ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (qt U) ∂sig)
          + (c' * gam r) * (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) a ∂sig) := by
      have j1 := iP _ (continuous_const (y := e))
      have j2 := (iP _ cq).const_mul (c' * lam r)
      have j3 := (iP _ (continuous_const (y := a))).const_mul (c' * gam r)
      have j12 := j1.add j2
      simp only [Pi.add_def] at j12
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2, ← integral_add j12 j3]
      congr 1; funext U
      simp only [I, w, map_add, map_smul, smul_eq_mul]
      ring
    rw [e1, e2, e3, e4, e5, e6, ← hc']
    simp only [lam, gam]
    field_simp
    ring
  have hI : ∀ r, 0 < r → r ≤ 1 → ∫ U, I r U ∂sig ≤ ζ := by
    intro r hr0 hr1
    have cw : Continuous (w r) := by fun_prop
    have cDr : Continuous fun U : S2 => fderiv ℝ F (r • qt U) := hD.comp (by fun_prop)
    have hzl := zf_le a hr0.le hr1
    have hz0 := zf_pos a r
    have b0 : ∫ U, I r U ∂sig ≤ ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * ((1 + ‖w r U‖ ^ 2) / 2) ∂sig := by
      apply integral_mono
      · exact intg ((by fun_prop : Continuous fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ).mul
          (cDr.clm_apply cw))
      · exact intg (by fun_prop)
      intro U
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h1 := (le_abs_self _).trans ((fderiv ℝ F (r • qt U)).le_opNorm (w r U))
      have h2 := mul_le_mul_of_nonneg_right (hg (r • qt U)) (norm_nonneg (w r U))
      nlinarith [sq_nonneg (‖w r U‖ - 1)]
    refine b0.trans (le_trans ?_ hzl)
    have hw : ∀ U, ‖w r U‖ ^ 2 = (1 + (c' * lam r) ^ 2 + (c' * gam r) ^ 2 * A + 2 * (c' * gam r) * c)
        + 2 * (c' * lam r) * ⟪e, qt U⟫_ℝ + 2 * (c' * lam r) * (c' * gam r) * ⟪a, qt U⟫_ℝ := by
      intro U
      simp only [w]
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_smul, norm_smul, mul_pow, mul_pow,
        norm_qt, he, ← hA]
      simp only [real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
      rw [real_inner_comm a e, ← hc, real_inner_comm a (qt U)]
      ring
    have e0 : ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * ((1 + ‖w r U‖ ^ 2) / 2) ∂sig
        = (1 + ((c' * lam r) ^ 2 + (c' * gam r) ^ 2 * A + 2 * (c' * gam r) * c) / 2) * zf a r
          + (c' * lam r) * wf a e r + (c' * lam r) * (c' * gam r) * wf a a r := by
      unfold zf wf
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (intg (by fun_prop)) (intg (by fun_prop)),
        ← integral_add (intg (by fun_prop)) (intg (by fun_prop))]
      congr 1; funext U
      rw [hw U]; ring
    rw [e0]
    have hdir := wf_dir a e hr0.ne'
    rw [← hA, ← hc] at hdir
    rcases hA0.eq_or_lt with h | h
    · have hc0 : c' = 0 := by simp [c', ← h]
      simp [hc0]
    · have h1 : wf a e r = c' * wf a a r := by
        simp only [c']; field_simp; linarith
      have hD2 : 0 ≤ wf a a r ^ 2 := sq_nonneg _
      rw [h1, ← hc']
      have key : (1 + ((c' * lam r) ^ 2 + (c' * gam r) ^ 2 * A + 2 * (c' * gam r) * (c' * A)) / 2)
            * zf a r + (c' * lam r) * (c' * wf a a r) + (c' * lam r) * (c' * gam r) * wf a a r
          = zf a r - c' ^ 2 / 2 * (zf a r / ζ ^ 2) * (wf a a r ^ 2 + A * (ζ ^ 2 - zf a r ^ 2)) := by
        simp only [lam, gam]; field_simp; ring
      rw [key]
      have : 0 ≤ ζ ^ 2 - zf a r ^ 2 := by nlinarith
      have := mul_nonneg hA0 this
      have : 0 ≤ c' ^ 2 / 2 * (zf a r / ζ ^ 2) * (wf a a r ^ 2 + A * (ζ ^ 2 - zf a r ^ 2)) := by
        positivity
      linarith
  have dB : ∀ r : ℝ, HasDerivAt (fun r => ζ * r ^ 4 / 4) (r ^ 3 * ζ) r := by
    intro r
    refine (((hasDerivAt_pow 4 r).const_mul ζ).div_const 4).congr_deriv ?_
    norm_num; ring
  have hmono : MonotoneOn (fun r => ζ * r ^ 4 / 4 - Φ r) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun r _ => ((dB r).sub (dΦ r)).continuousAt.continuousWithinAt
    · exact fun r _ => ((dB r).sub (dΦ r)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have h := ((dB r).sub (dΦ r)).deriv
      change deriv (fun r => ζ * r ^ 4 / 4 - Φ r) r = _ at h
      rw [h, ← mul_sub]
      exact mul_nonneg (pow_nonneg hr.1.le 3) (sub_nonneg.2 (hI r hr.1 hr.2.le))
  have h01 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : Φ 0 = 0 := by simp [Φ]
  simp only [h0] at h01
  have h1 : Φ 1 = ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + c * (-(wf a a 1) / (ζ * A)))
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig := by
    have hga : gam 1 = 0 := by simp only [gam]; rw [← hζ, div_self hζ0.ne', sub_self]
    have hla : c * (-(wf a a 1) / (ζ * A)) = c' * lam 1 := by simp only [c', lam]; field_simp
    simp only [Φ, hga, one_smul, one_pow, one_mul, mul_zero, zero_mul, add_zero, hla]
    have i1 : Integrable (fun U : S2 => G (qt U) * ⟪e, qt U⟫_ℝ) sig := intg (by fun_prop)
    have i2 : Integrable (fun U : S2 => G (qt U)) sig := intg (by fun_prop)
    rw [← mul_assoc, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1; funext U; simp only [G]; ring
  rw [← h1, ← zf_one, ← hζ]
  norm_num at h01
  linarith

variable {a}

/-- One-sided covariance bound. -/
theorem cov_le {f : S2 → ℝ} (hf : Lip1 f) {e : ℍ[ℝ]} (he : ‖e‖ = 1) :
    vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ) ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  have cq := continuous_qt
  have cf := hf.continuous
  set Z := vN a fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos a
  set m := vN a f / Z with hm
  set k := ⟪a, e⟫_ℝ * (-(wf a a 1) / (zf a 1 * ‖a‖ ^ 2)) with hk
  obtain ⟨g, hg, hgf⟩ := exists_ext hf
  have key : ∀ ε : ℝ, 0 < ε → vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      ≤ 1 / 4 * Z + ε * ((1 / 4 + (1 + |k|)) * Z) := by
    intro ε hε
    obtain ⟨F, hF, hF1, hFg⟩ := exists_smooth hg hε
    have cF := hF.continuous
    have h := flow_smooth a (F := F) hF hF1 (m0 := m) he
    rw [← hk, ← hZ] at h
    have e1 : ∫ U, (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) * Real.exp ⟪a, qt U⟫_ℝ ∂sig
        = vN a fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) := rfl
    rw [e1] at h
    have h2 := vN_mono (a := a) (f := fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      (g := fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) + ε * (1 + |k|)) (by fun_prop) (by fun_prop)
      (fun U => by
        have h3 := hFg (qt U)
        rw [hgf] at h3
        have h4 : |⟪e, qt U⟫_ℝ + k| ≤ 1 + |k| := by
          have := abs_inner_qt_le e U
          rw [he] at this
          exact (abs_add_le _ _).trans (by linarith)
        have h5 : (f U - F (qt U)) * (⟪e, qt U⟫_ℝ + k) ≤ ε * (1 + |k|) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul h3 h4 (abs_nonneg _) hε.le
        linarith)
    rw [vN_add (by fun_prop) continuous_const, vN_const, ← hZ] at h2
    nlinarith [mul_pos hε hZ0]
  have key0 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k)) ≤ 1 / 4 * Z := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hp : 0 < (1 / 4 + (1 + |k|)) * Z := by positivity
    have h := key (δ / ((1 / 4 + (1 + |k|)) * Z)) (by positivity)
    rwa [div_mul_cancel₀ _ hp.ne'] at h
  have e4 : vN a f = m * Z := by rw [hm]; field_simp
  have e2 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      = vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ) := by
    have e3 : (fun U : S2 => (f U - m) * (⟪e, qt U⟫_ℝ + k))
        = fun U => ((f U * ⟪e, qt U⟫_ℝ + (-m) * ⟪e, qt U⟫_ℝ) + k * f U) + -(m * k) := by
      funext U; ring
    rw [e3, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop),
      vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_const, ← hZ, e4]
    ring
  rw [e2] at key0
  have h := mul_le_mul_of_nonneg_right key0 hZ0.le
  rw [e4]
  calc _ = (vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ)) * Z := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **Covariance bound for chordal 1-Lipschitz functions, for every field `a`**. The constant is
attained at `a = 0` (`TrackCA.cov_sharp`). -/
theorem cov_lip {f : S2 → ℝ} (hf : Lip1 f) {e : ℍ[ℝ]} (he : ‖e‖ = 1) :
    |vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ)| ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  rw [abs_le]
  refine ⟨?_, cov_le hf he⟩
  have h := cov_le (a := a) hf (e := -e) (by rwa [norm_neg])
  have e1 : (fun U : S2 => f U * ⟪-e, qt U⟫_ℝ) = fun U => -1 * (f U * ⟪e, qt U⟫_ℝ) := by
    funext U; rw [inner_neg_left]; ring
  have e2 : (fun U : S2 => ⟪-e, qt U⟫_ℝ) = fun U => -1 * ⟪e, qt U⟫_ℝ := by
    funext U; rw [inner_neg_left]; ring
  rw [e1, e2, vN_smul, vN_smul] at h
  linarith

end YangMills.TrackSD
