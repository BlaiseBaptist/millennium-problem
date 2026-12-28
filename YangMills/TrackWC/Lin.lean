import YangMills.TrackWC.Meas

/-!
# Track WC, part 17: Gaussian integrals and determinants

`vol_curry`: Lebesgue measure on `κ × τ → ℝ` is that on `κ → τ → ℝ`. `gauss_lin`: `∫ exp (-½ |B φ|²) = (2π)^(n/2) / |det B|`.
`gauss_form`: `∫ exp (-½ φ·A φ) = (2π)^(n/2) / √det A` for positive definite `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal MatrixOrder

namespace YangMills.TrackWC

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Currying along a bijection. -/
def curE (σ : ι ≃ κ × τ) : (ι → ℝ) ≃ₗ[ℝ] (κ → τ → ℝ) where
  toFun z k t := z (σ.symm (k, t))
  invFun w i := w (σ i).1 (σ i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by funext i; simp
  right_inv w := by funext k t; simp

theorem vol_curry (σ : ι ≃ κ × τ) : MeasurePreserving (curE σ) volume volume := by
  have hc : Continuous (curE σ) := (curE σ).toLinearMap.continuous_of_finiteDimensional
  refine ⟨hc.measurable, ?_⟩
  haveI : (Measure.map (curE σ) (volume : Measure (ι → ℝ))).IsAddHaarMeasure :=
    (curE σ).isAddHaarMeasure_map volume hc (curE σ).symm.toLinearMap.continuous_of_finiteDimensional
  haveI : (volume : Measure (κ → τ → ℝ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : κ => (volume : Measure (τ → ℝ)))
  have h := Measure.isAddLeftInvariant_eq_smul (Measure.map (curE σ) (volume : Measure (ι → ℝ))) volume
  set c := Measure.addHaarScalarFactor (Measure.map (curE σ) (volume : Measure (ι → ℝ))) volume
  let Q : Set (κ → τ → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h1 : volume Q = 1 := by
    simp only [Q]
    rw [volume_pi_pi]
    simp only [volume_pi_pi, Real.volume_Icc]; simp
  have h2 : Measure.map (curE σ) (volume : Measure (ι → ℝ)) Q = 1 := by
    rw [Measure.map_apply hc.measurable hQ]
    have e : (curE σ) ⁻¹' Q = Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1 := by
      ext z
      simp only [Q, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro hz i
        have := hz (σ i).1 (σ i).2
        simpa [curE] using this
      · intro hz k t; exact hz _
    rw [e, volume_pi_pi]
    simp [Real.volume_Icc]
  rw [h, Measure.smul_apply, h1, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_eq_one] at h2
  rw [h, h2, one_smul]

/-- Splitting a product integral. -/
theorem lintegral_curry (σ : ι ≃ κ × τ) {F : κ → (τ → ℝ) → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) :
    ∫⁻ z : ι → ℝ, ∏ k, F k (fun t => z (σ.symm (k, t))) = ∏ k, ∫⁻ y, F k y := by
  rw [← lintegral_pi_prod (volume : Measure (τ → ℝ)) hF]
  exact (vol_curry σ).lintegral_comp (f := fun w : κ → τ → ℝ => ∏ k, F k (w k))
    (Finset.measurable_fun_prod _ fun k _ => (hF k).comp (measurable_pi_apply k))

/-- The other splitting, for functions with values in `τ → ℝ`. -/
theorem lintegral_comps {F : τ → (κ → ℝ) → ℝ≥0∞} (hF : ∀ t, Measurable (F t)) :
    ∫⁻ z : κ → τ → ℝ, ∏ t, F t (fun k => z k t) = ∏ t, ∫⁻ y, F t y := by
  rw [← lintegral_curry (ι := κ × τ) (Equiv.prodComm κ τ) hF]
  refine ((vol_curry (Equiv.refl (κ × τ))).lintegral_comp (f := fun z : κ → τ → ℝ => ∏ t, F t (fun k => z k t))
    (Finset.measurable_fun_prod _ fun t _ => (hF t).comp
      (measurable_pi_lambda _ fun k => (measurable_pi_apply t).comp (measurable_pi_apply k)))).symm

variable [DecidableEq ι]

/-- `(2π)^(1/2)`. -/
def tp : ℝ := √(2 * Real.pi)

theorem tp_pos : 0 < tp := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)

theorem lintegral_det (B : Matrix ι ι ℝ) (hB : B.det ≠ 0) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F (B *ᵥ φ) = ENNReal.ofReal |B.det|⁻¹ * ∫⁻ φ, F φ := by
  have hd : LinearMap.det (Matrix.toLin' B) ≠ 0 := by rwa [LinearMap.det_toLin']
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → ℝ)) hd
  have hm : Measurable (Matrix.toLin' B) := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
  have h2 := lintegral_map (μ := volume) hF hm
  rw [h, lintegral_smul_measure, LinearMap.det_toLin', abs_inv, smul_eq_mul] at h2
  rw [h2]; rfl

theorem gauss_std : ∫⁻ φ : ι → ℝ, ex (-(1 / 2 * ∑ i, φ i ^ 2)) = ENNReal.ofReal (tp ^ Fintype.card ι) := by
  rw [gauss_pi (by norm_num), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), tp]
  congr 3; ring_nf

theorem gauss_lin (B : Matrix ι ι ℝ) (hB : B.det ≠ 0) :
    ∫⁻ φ : ι → ℝ, ex (-(1 / 2 * ∑ i, (B *ᵥ φ) i ^ 2)) = ENNReal.ofReal (|B.det|⁻¹ * tp ^ Fintype.card ι) := by
  have hm : Measurable fun φ : ι → ℝ => ex (-(1 / 2 * ∑ i, φ i ^ 2)) := measurable_ex.comp (by fun_prop)
  rw [lintegral_det B hB hm, gauss_std, ← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))]

theorem gauss_form (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∫⁻ φ : ι → ℝ, ex (-(1 / 2 * (φ ⬝ᵥ A *ᵥ φ))) = ENNReal.ofReal ((√A.det)⁻¹ * tp ^ Fintype.card ι) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  have hdet : A.det = B.det ^ 2 := by rw [hB, Matrix.det_mul, Matrix.det_transpose, sq]
  have hd : B.det ≠ 0 := fun h => by
    have := hA.det_pos
    rw [hdet, h] at this; simp at this
  have e : ∀ φ : ι → ℝ, φ ⬝ᵥ A *ᵥ φ = ∑ i, (B *ᵥ φ) i ^ 2 := fun φ => by
    rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [e]
  rw [gauss_lin B hd, hdet, Real.sqrt_sq_eq_abs]

end YangMills.TrackWC
