import YangMills.TrackD.Core

/-!
# Track D (ii): `|Cov_a(F, ⟨e,·⟩)| ≤ √3/6` for smooth `F`
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackD

theorem vint {a : ℍ[ℝ]} {g : S2 → ℝ} (hg : Continuous g) :
    Integrable (fun U => g U * Real.exp ⟪a, qt U⟫_ℝ) sig := by
  have cq := continuous_qt
  exact intg (by fun_prop)

theorem vN_add {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    vN a (fun U => f U + g U) = vN a f + vN a g := by
  unfold vN; rw [← integral_add (vint hf) (vint hg)]; congr 1; funext U; ring

theorem vN_smul (a : ℍ[ℝ]) (r : ℝ) (f : S2 → ℝ) : vN a (fun U => r * f U) = r * vN a f := by
  unfold vN; rw [← integral_const_mul]; congr 1; funext U; ring

theorem vN_const (a : ℍ[ℝ]) (r : ℝ) : vN a (fun _ => r) = r * vN a fun _ => 1 := by
  rw [← vN_smul]; simp

theorem vN_mono {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, f U ≤ g U) : vN a f ≤ vN a g :=
  integral_mono (vint hf) (vint hg) fun U => mul_le_mul_of_nonneg_right (h U) (Real.exp_pos _).le

theorem vN_nonneg {a : ℍ[ℝ]} {f : S2 → ℝ} (h : ∀ U, 0 ≤ f U) : 0 ≤ vN a f :=
  integral_nonneg fun U => mul_nonneg (h U) (Real.exp_pos _).le

theorem vN_abs_le {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, |f U| ≤ g U) : |vN a f| ≤ vN a g := by
  rw [abs_le]
  constructor
  · have := vN_mono (a := a) (f := fun U => -1 * g U) (by fun_prop) hf fun U => by
      have := (abs_le.1 (h U)).1; linarith
    rw [vN_smul] at this; linarith
  · exact vN_mono hf hg fun U => (abs_le.1 (h U)).2

theorem Z_pos (a : ℍ[ℝ]) : 0 < vN a fun _ => 1 := by
  have := Z_ge a; have : 0 < zD (‖a‖ ^ 2) := by unfold zD; positivity
  linarith

/-- Cauchy–Schwarz for the tilted integral. -/
theorem vN_cs {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    vN a (fun U => f U * g U) ^ 2 ≤ vN a (fun U => f U ^ 2) * vN a (fun U => g U ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ vN a (fun U => f U ^ 2) * (t * t)
      + 2 * vN a (fun U => f U * g U) * t + vN a (fun U => g U ^ 2) := by
    intro t
    have h0 : 0 ≤ vN a (fun U => (t * f U + g U) ^ 2) := vN_nonneg fun U => sq_nonneg _
    have e : (fun U => (t * f U + g U) ^ 2)
        = fun U => ((t * t) * f U ^ 2 + (2 * t) * (f U * g U)) + g U ^ 2 := by funext U; ring
    rw [e, vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_smul,
      vN_smul] at h0
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem norm_proj_sq {e : ℍ[ℝ]} (he : ‖e‖ = 1) (U : S2) :
    ‖e - ⟪e, qt U⟫_ℝ • qt U‖ ^ 2 = 1 - ⟪e, qt U⟫_ℝ ^ 2 := by
  rw [@norm_sub_sq_real, he, inner_smul_right, norm_smul, norm_qt, Real.norm_eq_abs]
  rw [mul_one, sq_abs]; ring

theorem inner_proj (e : ℍ[ℝ]) (U : S2) : ⟪qt U, e - ⟪e, qt U⟫_ℝ • qt U⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_qt, real_inner_comm]
  ring

theorem alg_sq {r : ℝ} (h3 : r ^ 2 = 3) (x Z : ℝ) :
    Z * (1 / 3 * x ^ 2 * Z) = (r / 3 * x * Z) ^ 2 := by
  linear_combination (-(x ^ 2 * Z ^ 2 / 9)) * h3

theorem alg_sum {D p : ℝ} (r v q Z : ℝ) (hD : D ≠ 0) (hp : p ≠ 0) :
    r / (3 * p) * (v / D * Z) + r * p / 4 * Z
        + 1 / 4 * (r / 3 * (((6 + q / 2) * p * D - 4 * v - 3 * p ^ 2 * D) / (p * D)) * Z)
      = (3 + q / 4) * (r / 6 * Z) := by
  field_simp; ring

set_option maxHeartbeats 1000000 in
/-- **Covariance bound, smooth case.** -/
theorem cov_smooth {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) {e a : ℍ[ℝ]} (he : ‖e‖ = 1)
    (ha : ‖a‖ ^ 2 ≤ 3)
    (hT : ∀ (U : S2) (v : ℍ[ℝ]), ⟪qt U, v⟫_ℝ = 0 → |fderiv ℝ F (qt U) v| ≤ ‖v‖)
    {f0 : ℝ} (hO : ∀ U : S2, |F (qt U) - f0| ≤ 1) :
    |vN a (fun U => F (qt U) * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a (fun U => F (qt U)) * vN a (fun U => ⟪e, qt U⟫_ℝ)|
      ≤ Real.sqrt 3 / 6 * vN a (fun _ => 1) ^ 2 := by
  have cq := continuous_qt
  have cF := hF.continuous
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have cP : Continuous fun U : S2 => fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U) :=
    (hD.comp cq).clm_apply (by fun_prop)
  set Z := vN a fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos a
  set m := vN a (fun U => F (qt U)) / Z with hm
  set c := ⟪a, e⟫_ℝ with hc
  set k := ‖a‖ ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg _
  have hck : c ^ 2 ≤ k := by
    have := abs_real_inner_le_norm a e
    rw [he, mul_one] at this
    rw [hc, hk, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  set L := c ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have cR : Continuous (resid e a L) := by unfold resid; fun_prop
  -- the identity, for `F` and for `1`
  have I1 := tilted_ibp hF e a
  have I2 := tilted_ibp (F := fun _ => (1 : ℝ)) contDiff_const e a
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero,
    integral_zero, one_mul] at I2
  set D := ∫ U, (1 - ⟪a, qt U⟫_ℝ / 4) * Real.exp ⟪a, qt U⟫_ℝ
        * fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U) ∂sig with hDdef
  let G : S2 → ℝ := fun U => F (qt U) - m
  have cG : Continuous G := by fun_prop
  let W : S2 → ℝ := fun U => 3 * ⟪e, qt U⟫_ℝ
          + (c * ⟪a, qt U⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ ^ 2) / 4 - 3 * c / 4
  have cW : Continuous W := by fun_prop
  have hFint : vN a (fun U => F (qt U)) = m * Z := by rw [hm]; field_simp
  have hG0 : vN a G = 0 := by
    have : vN a (fun U => F (qt U)) = vN a (fun U => G U + m) := by congr 1; funext U; simp [G]
    rw [vN_add cG continuous_const, vN_const] at this
    linarith
  have hGX : vN a (fun U => G U * ⟪e, qt U⟫_ℝ)
      = vN a (fun U => F (qt U) * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ) := by
    have : vN a (fun U => F (qt U) * ⟪e, qt U⟫_ℝ)
        = vN a (fun U => G U * ⟪e, qt U⟫_ℝ + m * ⟪e, qt U⟫_ℝ) := by
      congr 1; funext U; simp only [G]; ring
    rw [vN_add (by fun_prop) (by fun_prop), vN_smul] at this
    linarith
  have hGW : vN a (fun U => G U * W U) = D := by
    have e1 : vN a (fun U => F (qt U) * W U) = D := I1.symm
    have e2 : vN a W = 0 := I2.symm
    have : vN a (fun U => F (qt U) * W U) = vN a (fun U => G U * W U + m * W U) := by
      congr 1; funext U; simp only [G]; ring
    rw [vN_add (by fun_prop) (by fun_prop), vN_smul, e2] at this
    linarith
  have main : (3 + L / 4) * vN a (fun U => G U * ⟪e, qt U⟫_ℝ)
      = D - 1 / 4 * vN a (fun U => G U * resid e a L U) := by
    have : vN a (fun U => G U * W U) = vN a (fun U => ((3 + L / 4) * (G U * ⟪e, qt U⟫_ℝ)
        + 1 / 4 * (G U * resid e a L U)) + (-(3 * c / 4)) * G U) := by
      congr 1; funext U; simp only [W, resid, ← hc]; ring
    rw [vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_smul,
      vN_smul, vN_smul, hG0, hGW] at this
    linarith
  -- the gradient term
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set r := Real.sqrt 3
  have hk3 : k ≤ 3 := ha
  have hp0 : 0 < rh k := by unfold rh; linarith
  have hD0 : 0 < zD k := by unfold zD; positivity
  set p0 := rh k
  have hDb : |D| ≤ r / (3 * p0) * v0 k L + r * p0 / 4 * Z := by
    have e1 : D = vN a (fun U => (1 - ⟪a, qt U⟫_ℝ / 4)
        * fderiv ℝ F (qt U) (e - ⟪e, qt U⟫_ℝ • qt U)) := by
      rw [hDdef]; unfold vN; congr 1; funext U; ring
    have h1 : |D| ≤ vN a (fun U => r / (3 * p0) * ((1 - ⟪a, qt U⟫_ℝ / 4) ^ 2 * (1 - ⟪e, qt U⟫_ℝ ^ 2))
        + r * p0 / 4) := by
      rw [e1]
      apply vN_abs_le (by fun_prop) (by fun_prop)
      intro U
      have t1 := hT U _ (inner_proj e U)
      have t2 := norm_proj_sq he U
      set p := ‖e - ⟪e, qt U⟫_ℝ • qt U‖
      have hs : 0 ≤ 1 - ⟪a, qt U⟫_ℝ / 4 := by
        have := Y_sq_le ha U
        nlinarith
      rw [abs_mul, abs_of_nonneg hs, ← t2]
      refine (mul_le_mul_of_nonneg_left t1 hs).trans ?_
      set x := (1 - ⟪a, qt U⟫_ℝ / 4) with hx
      have h8 : 0 ≤ r / (3 * p0) * (x * p - r * p0 / 2) ^ 2 := by positivity
      have h9 : r / (3 * p0) * (x * p - r * p0 / 2) ^ 2 = r / (3 * p0) * (x ^ 2 * p ^ 2)
          - r ^ 2 / 3 * (x * p) + r ^ 2 * r * p0 / 12 := by field_simp; ring
      rw [h9, h3] at h8
      linarith
    rw [vN_add (by fun_prop) continuous_const, vN_smul, vN_const] at h1
    have h2 := grad_moment (e := e) (a := a) he ha
    rw [← hk, ← hc, ← hL] at h2
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r / (3 * p0))
    linarith
  -- the residual term
  have hG2 : vN a (fun U => G U ^ 2) ≤ Z := by
    have h1 : vN a (fun U => (F (qt U) - f0) ^ 2) ≤ Z := by
      apply vN_mono (by fun_prop) continuous_const
      intro U
      have := hO U
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    have h2 : vN a (fun U => (F (qt U) - f0) ^ 2)
        = vN a (fun U => (G U ^ 2 + (2 * (m - f0)) * G U) + (m - f0) ^ 2) := by
      congr 1; funext U; simp only [G]; ring
    rw [vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_smul, hG0,
      vN_const] at h2
    nlinarith [mul_nonneg (sq_nonneg (m - f0)) hZ0.le]
  have hB0 : 0 ≤ bB k L := bB_nonneg hL0 hck ha
  have hZD : zD k ≤ Z := Z_ge a
  have hGR : |vN a (fun U => G U * resid e a L U)| ≤ r / 3 * (bB k L / (p0 * zD k)) * Z := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have h1 := vN_cs (a := a) cG cR
    have hR0 : 0 ≤ vN a (fun U => resid e a L U ^ 2) := vN_nonneg fun U => sq_nonneg _
    have h2 : vN a (fun U => resid e a L U ^ 2) ≤ 1 / 3 * (bB k L / (p0 * zD k)) ^ 2 * Z := by
      have h4 : tq k L L ≤ bB k L ^ 2 / (3 * zD k * p0 ^ 2) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact poly_cert hL0 hck ha
      have h5 : bB k L ^ 2 / (3 * zD k * p0 ^ 2)
          = 1 / 3 * (bB k L / (p0 * zD k)) ^ 2 * zD k := by field_simp
      rw [h5] at h4
      exact (resid_moment (e := e) (a := a) he ha L).trans
        (h4.trans (mul_le_mul_of_nonneg_left hZD (by positivity)))
    calc _ ≤ _ := h1
      _ ≤ Z * (1 / 3 * (bB k L / (p0 * zD k)) ^ 2 * Z) := mul_le_mul hG2 h2 hR0 hZ0.le
      _ = (r / 3 * (bB k L / (p0 * zD k)) * Z) ^ 2 := alg_sq h3 _ _
  have hv : v0 k L ≤ v0 k L / zD k * Z := by
    have hv00 : 0 ≤ v0 k L := by unfold v0; nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
    exact mul_le_mul_of_nonneg_left hZD hv00
  have key : (3 + L / 4) * |vN a (fun U => G U * ⟪e, qt U⟫_ℝ)| ≤ (3 + L / 4) * (r / 6 * Z) := by
    rw [← abs_of_pos (show 0 < 3 + L / 4 by positivity), ← abs_mul, main,
      abs_of_pos (show 0 < 3 + L / 4 by positivity)]
    have h1 : |D - 1 / 4 * vN a (fun U => G U * resid e a L U)|
        ≤ |D| + 1 / 4 * |vN a (fun U => G U * resid e a L U)| := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h2 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ r / (3 * p0))
    have h4 : r / (3 * p0) * (v0 k L / zD k * Z) + r * p0 / 4 * Z
        + 1 / 4 * (r / 3 * (bB k L / (p0 * zD k)) * Z) = (3 + L / 4) * (r / 6 * Z) :=
      alg_sum r (v0 k L) L Z hD0.ne' hp0.ne'
    linarith
  have key2 := le_of_mul_le_mul_left key (by positivity)
  have e3 : vN a (fun U => F (qt U) * ⟪e, qt U⟫_ℝ) * Z
        - vN a (fun U => F (qt U)) * vN a (fun U => ⟪e, qt U⟫_ℝ)
      = vN a (fun U => G U * ⟪e, qt U⟫_ℝ) * Z := by rw [hGX, hFint]; ring
  rw [e3, abs_mul, abs_of_pos hZ0]
  calc _ ≤ r / 6 * Z * Z := mul_le_mul_of_nonneg_right key2 hZ0.le
    _ = _ := by ring

end YangMills.TrackD
