import YangMills.TrackVW.Gauss

/-!
# Track VW, part 4: Haar measure in coordinates around a maximal torus

`lintegral_torus`: `u = ug (0, z) · T θ`, Haar measure is `cH dens(z) dθ dz`, exactly. `lintegral_weyl`: Weyl's formula for class
functions. `lintegral_mixed`: Weyl's formula in one of four variables and the torus chart in the other three.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackWC YangMills.TrackD YangMills.TrackVL
open scoped ENNReal

namespace YangMills.TrackVW

/-! ## One link -/

/-- The interval of the angles. -/
def Ia : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
theorem measurableSet_Ia : MeasurableSet Ia := measurableSet_Ioo
theorem cos_Ia {θ : ℝ} (h : θ ∈ Ia) : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo h

theorem qt_ug (q : V3) : qt (ug q) = ⟨(√(1 + nsq q))⁻¹, (√(1 + nsq q))⁻¹ * q 0, (√(1 + nsq q))⁻¹ * q 1, (√(1 + nsq q))⁻¹ * q 2⟩ := by
  rw [← toH_c4, c4_ug, toH_apply]; simp

/-- **The chart around the torus.** -/
theorem ug_torus {θ : ℝ} (h : θ ∈ Ia) (z : ℂ) :
    ug (mk3 0 z) * Tq θ = ug (mk3 (Real.tan θ) ((1 - Real.tan θ * Complex.I) * z)) := by
  have hc := cos_Ia h
  have hs := Real.sin_sq_add_cos_sq θ
  have ht : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have hn : 1 + nsq (mk3 (Real.tan θ) ((1 - Real.tan θ * Complex.I) * z)) = (1 + nsq (mk3 0 z)) * (Real.cos θ)⁻¹ ^ 2 := by
    rw [nsq_mk3, nsq_mk3, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 - _), Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
    rw [ht]
    field_simp
    linear_combination (1 + ‖z‖ ^ 2) * hs
  have hp : 0 < 1 + nsq (mk3 0 z) := by linarith [nsq_nonneg (mk3 0 z)]
  have hsq : 0 < √(1 + nsq (mk3 0 z)) := Real.sqrt_pos.2 hp
  have hr : (√(1 + nsq (mk3 (Real.tan θ) ((1 - Real.tan θ * Complex.I) * z))))⁻¹ = (√(1 + nsq (mk3 0 z)))⁻¹ * Real.cos θ := by
    rw [hn, Real.sqrt_mul hp.le, Real.sqrt_sq (inv_pos.2 hc).le, mul_inv, inv_inv]
  apply qt_injective
  rw [qt_mul, qt_ug, qt_ug, qt_Tq, hr]
  have hre : ((1 - (Real.tan θ : ℂ) * Complex.I) * z).re = z.re + Real.tan θ * z.im := by
    rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; simp
  have him : ((1 - (Real.tan θ : ℂ) * Complex.I) * z).im = z.im - Real.tan θ * z.re := by
    rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; simp; ring
  have m0 : ∀ a c, mk3 a c 0 = a := fun _ _ => rfl
  have m1 : ∀ a c, mk3 a c 1 = c.re := fun _ _ => rfl
  have m2 : ∀ a c, mk3 a c 2 = c.im := fun _ _ => rfl
  simp only [m0, m1, m2, hre, him]
  simp only [ht]
  generalize (√(1 + nsq (mk3 0 z)))⁻¹ = R
  ext <;> simp <;> field_simp <;> ring

theorem dens_torus (θ : ℝ) (z : ℂ) :
    TrackWC.dens (mk3 (Real.tan θ) ((1 - Real.tan θ * Complex.I) * z)) = ENNReal.ofReal (((1 + Real.tan θ ^ 2) ^ 2)⁻¹) * TrackWC.dens (mk3 0 z) := by
  unfold TrackWC.dens
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [nsq_mk3, nsq_mk3, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 - _), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
  rw [← mul_inv, ← mul_pow]; congr 2; ring

/-- Multiplication by a complex number. -/
theorem lintegral_cmul {w : ℂ} (hw : w ≠ 0) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ENNReal.ofReal (‖w‖ ^ 2) * ∫⁻ z, f (w * z) := by
  have h := lintegral_cdet (R := Unit) (Matrix.of fun _ _ => w) (by simpa using hw) (F := fun ζ => f (ζ ()))
    (hf.comp (measurable_pi_apply _))
  have e : ∀ g : ℂ → ℝ≥0∞, Measurable g → ∫⁻ ζ : Unit → ℂ, g (ζ ()) = ∫⁻ z, g z := fun g hg =>
    (volume_preserving_funUnique Unit ℂ).lintegral_comp hg
  have h2 : ∀ ζ : Unit → ℂ, (Matrix.of fun _ _ => w : Matrix Unit Unit ℂ).mulVec ζ () = w * ζ () := fun ζ => by
    simp [Matrix.mulVec, dotProduct]
  simp only [h2] at h
  rw [e (fun z => f (w * z)) (hf.comp (measurable_const_mul w)), e f hf] at h
  have hw2 : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw; positivity
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp [hw2.ne']

theorem lintegral_tan (g : ℝ → ℝ≥0∞) : ∫⁻ t, g t = ∫⁻ θ in Ia, ENNReal.ofReal (1 + Real.tan θ ^ 2) * g (Real.tan θ) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ia
    (fun x hx => (Real.hasDerivAt_tan_of_mem_Ioo hx).hasDerivWithinAt) Real.injOn_tan g
  rw [show Real.tan '' Ia = Set.univ from Real.image_tan_Ioo, setLIntegral_univ] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ia fun θ hθ => ?_
  have hc := cos_Ia hθ
  congr 2
  rw [abs_of_pos (by positivity), Real.tan_eq_sin_div_cos]
  field_simp
  linarith [Real.sin_sq_add_cos_sq θ]

theorem measurable_mk3 : Measurable fun p : ℝ × ℂ => mk3 p.1 p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact Complex.measurable_re.comp measurable_snd
  · exact Complex.measurable_im.comp measurable_snd

theorem lintegral_e3 {f : V3 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ q, f q = ∫⁻ t, ∫⁻ z, f (mk3 t z) := by
  have hm : Measurable fun p : ℝ × ℂ => f (mk3 p.1 p.2) := hf.comp measurable_mk3
  have h := e3_vol.lintegral_comp hm
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable] at h
  rw [← h]
  refine lintegral_congr fun q => ?_
  rw [e3_apply, mk3_ch]

/-- **Haar measure around the torus.** -/
theorem lintegral_torus {φ : S2 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u in Up, φ u ∂sig = cH * ∫⁻ θ in Ia, ∫⁻ z : ℂ, TrackWC.dens (mk3 0 z) * φ (ug (mk3 0 z) * Tq θ) := by
  have hm : Measurable fun q => φ (ug q) * TrackWC.dens q := (hφ.comp measurable_ug).mul measurable_dens
  rw [lintegral_upper hφ, lintegral_e3 hm, lintegral_tan]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ia fun θ hθ => ?_
  set w : ℂ := 1 - Real.tan θ * Complex.I with hw
  have hw2 : ‖w‖ ^ 2 = 1 + Real.tan θ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw]
    generalize Real.tan θ = T
    simp; ring
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hw2; simp at hw2; nlinarith [sq_nonneg (Real.tan θ)]
  rw [lintegral_cmul hw0 (f := fun z => φ (ug (mk3 (Real.tan θ) z)) * TrackWC.dens (mk3 (Real.tan θ) z))
    (hm.comp (measurable_mk3.comp measurable_prodMk_left)), hw2, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ug_torus hθ, dens_torus θ, mul_comm (φ _), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : (1 + Real.tan θ ^ 2) * (1 + Real.tan θ ^ 2) * ((1 + Real.tan θ ^ 2) ^ 2)⁻¹ = 1 := by
    have : (0 : ℝ) < 1 + Real.tan θ ^ 2 := by positivity
    field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

/-! ## Weyl's formula -/

theorem lint_sin : ∫⁻ α in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (Real.sin α) = ENNReal.ofReal 2 := by
  have hp := Real.pi_pos
  have hs : Set.Ioc 0 Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi ∪ {Real.pi} := fun x hx => by
    rcases hx.2.lt_or_eq with h | h
    · exact Or.inl ⟨by linarith [hx.1], h⟩
    · exact Or.inr h
  have e1 : ∫⁻ α in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (Real.sin α) =
      ∫⁻ α in Set.Ioc 0 Real.pi, ENNReal.ofReal (Real.sin α) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume)), ← Set.Ioc_union_Ioc_eq_Ioc (a := -Real.pi) (b := 0) (c := Real.pi) (by linarith) hp.le,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun x hx =>
      ENNReal.ofReal_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1.le)]
    simp
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hp.le, integral_sin]
  · norm_num
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).1 (Real.continuous_sin.intervalIntegrable _ _)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    exact Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2

theorem lint_even {g : ℝ → ℝ≥0∞} (he : ∀ x, g (-x) = g x) : ∫⁻ x, g x = 2 * ∫⁻ x in Set.Ioi 0, g x := by
  have h1 : ∫⁻ x in Set.Iio 0, g x = ∫⁻ x in Set.Ioi 0, g x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ioi 0)
    rw [← h]
    have : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext; simp
    rw [this]
    exact lintegral_congr fun x => (he x).symm
  rw [← lintegral_add_compl g (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm, h1, two_mul]

theorem lint_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : V3, f (nsq q) = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) * f (t ^ 2) := by
  have hp := Real.pi_pos
  have h2 : ∀ a : ℝ, ∫⁻ z : ℂ, f (nsq (mk3 a z)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r : ℝ, ENNReal.ofReal r * f (a ^ 2 + r ^ 2) := fun a => by
    rw [← Complex.lintegral_comp_polarCoord_symm, show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl]
    have e : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • f (nsq (mk3 a (Complex.polarCoord.symm p))) = ENNReal.ofReal p.1 * f (a ^ 2 + p.1 ^ 2) := fun p => by
      rw [nsq_mk3, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
    simp only [e]
    have hm : Measurable fun r : ℝ => ENNReal.ofReal r * f (a ^ 2 + r ^ 2) :=
      ENNReal.measurable_ofReal.mul (hf.comp (by fun_prop))
    rw [Measure.volume_eq_prod, setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (a ^ 2 + p.1 ^ 2)) (hm.comp measurable_fst).aemeasurable]
    simp only [setLIntegral_const, Real.volume_Ioo]
    rw [lintegral_mul_const _ hm, mul_comm, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    congr 1
    have h0 : ∫⁻ r in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal r * f (a ^ 2 + r ^ 2) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi.compl fun x hx => ?_]
      · simp
      · dsimp only
        rw [ENNReal.ofReal_of_nonpos (by simpa using hx), zero_mul]
    have h1 := lintegral_add_compl (μ := volume) (fun r : ℝ => ENNReal.ofReal r * f (a ^ 2 + r ^ 2)) (measurableSet_Ioi (a := (0 : ℝ)))
    rw [h0, add_zero] at h1
    exact h1
  rw [lintegral_e3 (f := fun q => f (nsq q)) (hf.comp continuous_nsq.measurable)]
  simp only [h2]
  have hm2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2 * f (p.1 ^ 2 + p.2 ^ 2) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul (hf.comp (by fun_prop))
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm2)]
  congr 1
  have h3 := lintegral_prod _ (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hm2.aemeasurable
  rw [← Measure.volume_eq_prod] at h3
  refine h3.symm.trans ?_
  rw [← lintegral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (ENNReal.ofReal (polarCoord.symm p).2 *
      f ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) = (ENNReal.ofReal (p.1 ^ 2) * f (p.1 ^ 2)) * ENNReal.ofReal (Real.sin p.2) := fun p hp => by
    have h0 : 0 < p.1 := hp.1
    rw [polarCoord_symm_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul h0.le]
    have a1 : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    dsimp only
    rw [a1, show p.1 * (p.1 * Real.sin p.2) = p.1 ^ 2 * Real.sin p.2 by ring, ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  rw [setLIntegral_congr_fun (polarCoord.open_target.measurableSet) e]
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) * f (r ^ 2) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have hs : Measurable fun α : ℝ => ENNReal.ofReal (Real.sin α) := by fun_prop
  show ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_mul hm.aemeasurable hs.aemeasurable, lint_sin, lint_even (fun x => by rw [neg_sq]), mul_comm]
  norm_num

theorem ug_mk3_zero {θ : ℝ} (h : θ ∈ Ia) : ug (mk3 (Real.tan θ) 0) = Tq θ := by
  have := ug_torus h 0
  rw [mul_zero, mk3_zero, ug_zero, one_mul] at this
  exact this.symm

/-- Every element is conjugate to an element of the torus. -/
theorem exists_conj (q : V3) : ∃ g : S2, g * ug q * g⁻¹ = ug (mk3 (√(nsq q)) 0) := by
  set r := √(nsq q) with hr
  have hr2 : r ^ 2 = nsq q := Real.sq_sqrt (nsq_nonneg q)
  have hn : nsq (mk3 r 0) = nsq q := by rw [nsq_mk3, hr2]; simp
  -- it suffices to intertwine
  suffices h : ∃ w : ℍ[ℝ], w ≠ 0 ∧ w * qt (ug q) = qt (ug (mk3 r 0)) * w by
    obtain ⟨w, hw, h⟩ := h
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    obtain ⟨g, hg⟩ := exists_qt (q := (‖w‖⁻¹ : ℝ) • w) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hw'.ne'])
    refine ⟨g, mul_inv_eq_iff_eq_mul.2 (qt_injective ?_)⟩
    rw [qt_mul, qt_mul, hg, smul_mul_assoc, h, mul_smul_comm]
  rw [nsq_eq] at hr2
  by_cases hc : q 0 + r = 0 ∧ q 1 = 0 ∧ q 2 = 0
  · refine ⟨⟨0, 0, 1, 0⟩, fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h), ?_⟩
    have h0 : q 0 = -r := by linarith [hc.1]
    rw [qt_ug, qt_ug, hn]
    ext <;> simp [mk3, hc.2.1, hc.2.2, h0]
  · refine ⟨⟨0, q 0 + r, q 1, q 2⟩, fun h => hc ⟨congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
      congrArg QuaternionAlgebra.imK h⟩, ?_⟩
    rw [qt_ug, qt_ug, hn]
    ext
    · simp [mk3]; linear_combination (√(1 + nsq q))⁻¹ * hr2
    · simp [mk3]; ring
    · simp [mk3]; ring
    · simp [mk3]; ring

/-- **Weyl's formula.** -/
theorem lintegral_weyl {φ : S2 → ℝ≥0∞} (hφ : Measurable φ) (hc : ∀ g u, φ (g * u * g⁻¹) = φ u) :
    ∫⁻ u in Up, φ u ∂sig =
      cH * (ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Ia, ENNReal.ofReal (Real.sin θ ^ 2) * φ (Tq θ)) := by
  rw [lintegral_upper hφ]
  congr 1
  have hf : Measurable fun s : ℝ => φ (ug (mk3 (√s) 0)) * ENNReal.ofReal (((1 + s) ^ 2)⁻¹) :=
    ((hφ.comp measurable_ug).comp (measurable_mk3.comp ((Real.continuous_sqrt.measurable).prodMk measurable_const))).mul
      (by fun_prop)
  have h := lint_radial hf
  have e : ∀ q : V3, φ (ug q) * TrackWC.dens q = φ (ug (mk3 (√(nsq q)) 0)) * ENNReal.ofReal (((1 + nsq q) ^ 2)⁻¹) := fun q => by
    obtain ⟨g, hg⟩ := exists_conj q
    rw [← hg, hc]; rfl
  simp only [e]
  rw [h, lintegral_tan]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ia fun θ hθ => ?_
  have hcos := cos_Ia hθ
  have e2 : φ (ug (mk3 (√(Real.tan θ ^ 2)) 0)) = φ (Tq θ) := by
    obtain ⟨g, hg⟩ := exists_conj (mk3 (Real.tan θ) 0)
    have hn : nsq (mk3 (Real.tan θ) 0) = Real.tan θ ^ 2 := by rw [nsq_mk3]; simp
    rw [hn] at hg
    rw [← hg, hc, ug_mk3_zero hθ]
  rw [e2, mul_comm (φ _), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.tan_eq_sin_div_cos]
  have := Real.sin_sq_add_cos_sq θ
  have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = (Real.cos θ ^ 2)⁻¹ := by field_simp; linarith
  rw [h1]
  field_simp

/-! ## Four links -/

theorem measurable_Tq : Measurable Tq := by
  rw [← c4_embedding.measurable_comp_iff]
  have : c4 ∘ Tq = fun θ => (Real.cos θ, ![Real.sin θ, 0, 0]) := by
    funext θ
    apply toH.injective
    rw [Function.comp, toH_c4, qt_Tq, toH_apply]
    rfl
  rw [this]
  refine Real.measurable_cos.prodMk (measurable_pi_lambda _ fun i => ?_)
  fin_cases i
  · exact Real.measurable_sin
  · exact measurable_const
  · exact measurable_const

theorem c4_conj_fst (g u : S2) : (c4 (g * u * g⁻¹)).1 = (c4 u).1 := by
  have h : ∀ v : S2, (c4 v).1 = (qt v).re := fun v => rfl
  have hc : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp only [Quaternion.re_mul]; ring
  rw [h, h, qt_mul, hc, ← qt_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem conj_Up (g : S2) : MeasurePreserving (fun u : S2 => g * u * g⁻¹) (sig.restrict Up) (sig.restrict Up) := by
  have h : MeasurePreserving (fun u : S2 => g * u * g⁻¹) sig sig :=
    ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable, haarSU2_map_mul_mul (G := UGroup.su2) _ _⟩
  have h2 := h.restrict_preimage measurableSet_Up
  have h3 : (fun u : S2 => g * u * g⁻¹) ⁻¹' Up = Up := by
    ext u; show 0 < (c4 (g * u * g⁻¹)).1 ↔ 0 < (c4 u).1; rw [c4_conj_fst]
  rwa [h3] at h2

/-- The density in the angle and the transversal variable. -/
def dT (p : ℝ × ℂ) : ℝ≥0∞ := cH * (Ia.indicator (fun _ => 1) p.1 * TrackWC.dens (mk3 0 p.2))

theorem measurable_dT : Measurable dT :=
  (((measurable_const.indicator measurableSet_Ia).comp measurable_fst).mul
    (measurable_dens.comp (measurable_mk3.comp (measurable_const.prodMk measurable_snd)))).const_mul _

/-- The chart. -/
def cT (p : ℝ × ℂ) : S2 := ug (mk3 0 p.2) * Tq p.1

theorem measurable_cT : Measurable cT :=
  (measurable_ug.comp (measurable_mk3.comp (measurable_const.prodMk measurable_snd))).mul (measurable_Tq.comp measurable_fst)

theorem restrict_Up : sig.restrict Up = ((volume : Measure (ℝ × ℂ)).withDensity dT).map cT := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable fun p : ℝ × ℂ => dT p * φ (cT p) := measurable_dT.mul (hφ.comp measurable_cT)
  rw [lintegral_map hφ measurable_cT, lintegral_wd _ measurable_dT (g := fun p => φ (cT p)) (hφ.comp measurable_cT),
    lintegral_torus hφ, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ia,
    ← lintegral_const_mul' _ _ cH_ne_top]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Ia
  · rw [Set.indicator_of_mem hθ, ← lintegral_const_mul' _ _ cH_ne_top]
    refine lintegral_congr fun z => ?_
    simp only [dT, cT, Set.indicator_of_mem hθ]; ring
  · rw [Set.indicator_of_notMem hθ]
    simp only [dT, Set.indicator_of_notMem hθ]; simp

/-- Three links in the torus chart. -/
theorem lintegral_torus3 {F : (Fin 3 → S2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂(Measure.pi fun _ => sig.restrict Up) = cH ^ 3 * ∫⁻ θ in Set.univ.pi fun _ : Fin 3 => Ia, ∫⁻ z : Fin 3 → ℂ,
      (∏ j, TrackWC.dens (mk3 0 (z j))) * F fun j => ug (mk3 0 (z j)) * Tq (θ j) := by
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × ℂ)).withDensity dT) := by
    refine isFiniteMeasure_withDensity ?_
    have h := congrArg (fun μ : Measure S2 => μ Set.univ) restrict_Up
    rw [Measure.map_apply measurable_cT MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    rw [← h]; exact measure_ne_top _ _
  have hT : Measurable fun p : Fin 3 → ℝ × ℂ => fun j => cT (p j) :=
    measurable_pi_lambda _ fun j => measurable_cT.comp (measurable_pi_apply j)
  have e1 : (Measure.pi fun _ : Fin 3 => sig.restrict Up) =
      (Measure.pi fun _ : Fin 3 => (volume : Measure (ℝ × ℂ)).withDensity dT).map fun p j => cT (p j) := by
    simp only [restrict_Up]
    exact (Measure.pi_map_pi (μ := fun _ : Fin 3 => (volume : Measure (ℝ × ℂ)).withDensity dT) (f := fun _ => cT)
      fun _ => measurable_cT.aemeasurable).symm
  have hF' : Measurable fun p : Fin 3 → ℝ × ℂ => F fun j => cT (p j) := hF.comp hT
  have hP : Measurable fun p : Fin 3 → ℝ × ℂ => ∏ j, dT (p j) :=
    Finset.measurable_fun_prod _ fun i _ => measurable_dT.comp (measurable_pi_apply i)
  rw [e1, lintegral_map hF hT, withDensity_pi volume measurable_dT]
  refine (lintegral_wd _ hP hF').trans ?_
  have hq := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℂ (Fin 3)
  have hm : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℂ) => (∏ j, dT (p.1 j, p.2 j)) * F fun j => cT (p.1 j, p.2 j) :=
    (hP.mul hF').comp (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ (Fin 3)).symm.measurable
  have h := hq.lintegral_comp hm
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  have hS : MeasurableSet (Set.univ.pi fun _ : Fin 3 => Ia) := MeasurableSet.univ_pi fun _ => measurableSet_Ia
  rw [← lintegral_indicator hS, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top)]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Set.univ.pi fun _ : Fin 3 => Ia
  · rw [Set.indicator_of_mem hθ, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top)]
    refine lintegral_congr fun z => ?_
    simp only [dT, cT, Set.indicator_of_mem (hθ _ trivial), one_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  · rw [Set.indicator_of_notMem hθ, mul_zero]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hθ
    obtain ⟨j, hj⟩ := hθ
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    simp [dT, Set.indicator_of_notMem hj]

theorem Hc_insert (i : Fin 4) (t : ℝ) (θ : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    (i.insertNth (Tq t) fun j => ug (mk3 0 (z j)) * Tq (θ j) : Fin 4 → S2) = Hc i (i.insertNth t θ) z := by
  funext μ
  rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
  · rw [Fin.insertNth_apply_same, Hc, Zc_same, ug_zero, one_mul, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, Hc, Zc_succ, Fin.insertNth_apply_succAbove]

theorem measurable_Hc (i : Fin 4) : Measurable fun p : (Fin 4 → ℝ) × (Fin 3 → ℂ) => Hc i p.1 p.2 := by
  refine measurable_pi_lambda _ fun μ => ?_
  refine Measurable.mul (measurable_ug.comp ?_) (measurable_Tq.comp ((measurable_pi_apply μ).comp measurable_fst))
  rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
  · simp only [Zc_same]; exact measurable_const
  · simp only [Zc_succ]
    exact measurable_mk3.comp (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- The weight of the transversal variables. -/
def dz (z : Fin 3 → ℂ) : ℝ≥0∞ := ∏ j, TrackWC.dens (mk3 0 (z j))

theorem measurable_dz : Measurable dz := Finset.measurable_fun_prod _ fun j _ =>
  measurable_dens.comp (measurable_mk3.comp (measurable_const.prodMk (measurable_pi_apply j)))

theorem vol_box (n : ℕ) : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Ia) =
    Measure.pi fun _ => volume.restrict Ia := by rw [volume_pi, Measure.restrict_pi_pi]

/-- **Weyl's formula in the direction `i`, the torus chart in the others.** -/
theorem lintegral_mixed {Φ : (Fin 4 → S2) → ℝ≥0∞} (hΦ : Measurable Φ) (hc : ∀ g h, Φ (fun μ => g * h μ * g⁻¹) = Φ h) (i : Fin 4) :
    ∫⁻ h in Set.univ.pi fun _ => Up, Φ h ∂(Measure.pi fun _ => sig) =
      cH ^ 4 * (ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Set.univ.pi fun _ : Fin 4 => Ia,
        ENNReal.ofReal (Real.sin (θ i) ^ 2) * ∫⁻ z, dz z * Φ (Hc i θ z)) := by
  rw [Measure.restrict_pi_pi, lintegral_insertNth _ i hΦ]
  have hΨ : Measurable fun u : S2 => ∫⁻ w, Φ (i.insertNth u w) ∂(Measure.pi fun _ : Fin 3 => sig.restrict Up) :=
    Measurable.lintegral_prod_right' (hΦ.comp (measurable_insertNth i))
  have hcl : ∀ g u : S2, ∫⁻ w, Φ (i.insertNth (g * u * g⁻¹) w) ∂(Measure.pi fun _ : Fin 3 => sig.restrict Up) =
      ∫⁻ w, Φ (i.insertNth u w) ∂(Measure.pi fun _ : Fin 3 => sig.restrict Up) := fun g u => by
    have hp : MeasurePreserving (fun (w : Fin 3 → S2) j => g * w j * g⁻¹) (Measure.pi fun _ => sig.restrict Up)
        (Measure.pi fun _ => sig.restrict Up) := measurePreserving_pi _ _ fun _ => conj_Up g
    have hm : Measurable fun w : Fin 3 → S2 => Φ (i.insertNth (g * u * g⁻¹) w) :=
      hΦ.comp ((measurable_insertNth i).comp measurable_prodMk_left)
    rw [← hp.lintegral_comp hm]
    refine lintegral_congr fun w => ?_
    rw [← hc g (i.insertNth u w)]
    congr 1
    funext μ
    rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]
    · simp only [Fin.insertNth_apply_succAbove]
  rw [lintegral_weyl hΨ hcl]
  have hin : ∀ t : ℝ, ∫⁻ w, Φ (i.insertNth (Tq t) w) ∂(Measure.pi fun _ : Fin 3 => sig.restrict Up) =
      cH ^ 3 * ∫⁻ θ in Set.univ.pi fun _ : Fin 3 => Ia, ∫⁻ z, dz z * Φ (Hc i (i.insertNth t θ) z) := fun t => by
    refine (lintegral_torus3 (F := fun w => Φ (i.insertNth (Tq t) w))
      (hΦ.comp ((measurable_insertNth i).comp measurable_prodMk_left))).trans ?_
    simp only [Hc_insert]; rfl
  simp only [hin]
  have hX : Measurable fun θ : Fin 4 → ℝ => ENNReal.ofReal (Real.sin (θ i) ^ 2) * ∫⁻ z, dz z * Φ (Hc i θ z) := by
    refine Measurable.mul (by fun_prop) (Measurable.lintegral_prod_right' (f := fun p : (Fin 4 → ℝ) × (Fin 3 → ℂ) =>
      dz p.2 * Φ (Hc i p.1 p.2)) ?_)
    exact (measurable_dz.comp measurable_snd).mul (hΦ.comp (measurable_Hc i))
  have hR : ∫⁻ θ in Set.univ.pi fun _ : Fin 4 => Ia, ENNReal.ofReal (Real.sin (θ i) ^ 2) * ∫⁻ z, dz z * Φ (Hc i θ z) =
      ∫⁻ t in Ia, ∫⁻ θ in Set.univ.pi fun _ : Fin 3 => Ia,
        ENNReal.ofReal (Real.sin t ^ 2) * ∫⁻ z, dz z * Φ (Hc i (i.insertNth t θ) z) := by
    rw [vol_box, vol_box, lintegral_insertNth _ i hX]
    simp only [Fin.insertNth_apply_same]
  rw [hR]
  rw [show cH ^ 4 = cH * cH ^ 3 by ring, mul_assoc]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top)]
  refine lintegral_congr fun t => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

end YangMills.TrackVW
