import Mathlib

/-!
# Track WC, part 3: integration lemmas

Products over finite index types, scaling, and Gaussian integrals, for `∫⁻`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YangMills.TrackWC

/-- `exp` as an extended nonnegative number. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem ex_le_one {x : ℝ} (h : x ≤ 0) : ex x ≤ 1 := by
  unfold ex; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 h)
theorem ex_ne_top (x : ℝ) : ex x ≠ ∞ := ENNReal.ofReal_ne_top
theorem ex_pos (x : ℝ) : 0 < ex x := ENNReal.ofReal_pos.2 (Real.exp_pos _)
theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  unfold ex; rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
theorem continuous_ex : Continuous ex := ENNReal.continuous_ofReal.comp Real.continuous_exp
theorem measurable_ex : Measurable ex := continuous_ex.measurable

theorem lintegral_fin_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hm : Measurable fun x : Fin (n + 1) → X => ∏ i, f i (x i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← h.lintegral_comp hm, Fin.prod_univ_succ, ← ih _ fun i => hf i.succ]
    refine Eq.trans ?_ (lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_fun_prod _
      fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable)
    refine lintegral_congr fun p => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- **Tonelli for products.** -/
theorem lintegral_pi_prod {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  let e := (Fintype.equivFin ι).symm
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hm : Measurable fun x : ι → X => ∏ i, f i (x i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← h.lintegral_comp hm, ← e.prod_comp, ← lintegral_fin_prod μ _ _ fun i => hf (e i)]
  refine lintegral_congr fun x => ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι => X) e x i

/-- Tonelli, one coordinate at a time. -/
theorem lintegral_insertNth {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {n : ℕ}
    (i : Fin (n + 1)) {F : (Fin (n + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂(Measure.pi fun _ => μ) =
      ∫⁻ a, ∫⁻ w, F (i.insertNth a w) ∂(Measure.pi fun _ => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm
  rw [← h.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp h.measurable).aemeasurable

theorem measurable_insertNth {X : Type*} [MeasurableSpace X] {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun p : X × (Fin n → X) => (i.insertNth p.1 p.2 : Fin (n + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i).symm.measurable

/-- Scaling. -/
theorem lintegral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞}
    (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f (r • x) ∂μ = ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * ∫⁻ x, f x ∂μ := by
  have h := Measure.map_addHaar_smul μ hr.ne'
  rw [← lintegral_map hf (measurable_const_smul r), h, lintegral_smul_measure,
    abs_of_nonneg (by positivity), smul_eq_mul]

/-- One-dimensional Gaussian, any centre. -/
theorem gauss1 {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫⁻ x : ℝ, ex (-(b * (x + c) ^ 2)) = ENNReal.ofReal √(Real.pi / b) := by
  rw [lintegral_add_right_eq_self (fun x : ℝ => ex (-(b * x ^ 2))) c, ← integral_gaussian,
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  refine lintegral_congr fun x => ?_
  unfold ex; ring_nf

/-- Gaussian on `ι → ℝ`. -/
theorem gauss_pi {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ι → ℝ, ex (-(b * ∑ i, x i ^ 2)) = ENNReal.ofReal √(Real.pi / b) ^ Fintype.card ι := by
  have h := lintegral_pi_prod (ι := ι) (volume : Measure ℝ) (f := fun _ x => ex (-(b * (x + 0) ^ 2)))
    fun _ => measurable_ex.comp (by fun_prop)
  simp only [gauss1 hb, Finset.prod_const, Finset.card_univ] at h
  rw [← h]
  refine lintegral_congr fun x => ?_
  rw [← ex_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; simp

end YangMills.TrackWC
