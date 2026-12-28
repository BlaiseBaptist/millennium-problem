import YangMills.TrackI.Strong

/-!
# Track I, item 4: second derivative of the defect and the specific heat

`actVar X β = ⟨A²⟩ − ⟨A⟩²` with `A = Σ_p (1 − Re tr U_p/d)`; `specHeat = actVar / #plaquettes`.

* `hasDerivWithinAt_plaqDiff`: `defect″ = 2 actVar(L×(2L)³) − actVar((2L)⁴)`
  `= 96 L⁴ (c_{L×(2L)³} − c_{(2L)⁴})`.
* `defect_eq_integral_specHeat` (`L ≥ 5`): `defect = ∫₀^β 96 L⁴ (β − t)(c_{L×(2L)³}(t) − c_{(2L)⁴}(t)) dt`.
* `seedAt_of_specHeat`: a one-sided bound `c_{L×(2L)³} − c_{(2L)⁴} ≤ v` on `[0, β]` with
  `48 L⁴ β² v ≤ 0.058` gives the seed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Seed Dob.Geom

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}

/-- Variance of the total plaquette action in the box `n × S`. -/
noncomputable def actVar (G : UGroup d) (n : ℕ) (S : Fin 3 → ℕ) [NeZero n] [∀ k, NeZero (S k)]
    (β : ℝ) : ℝ :=
  ∫ U, act U * act U ∂(ymMeasureG G (Site := RTorus n S) β)
    - (∫ U, act U ∂(ymMeasureG G (Site := RTorus n S) β))
      * ∫ U, act U ∂(ymMeasureG G (Site := RTorus n S) β)

/-- Specific heat per plaquette. -/
noncomputable def specHeat (G : UGroup d) (n : ℕ) (S : Fin 3 → ℕ) [NeZero n]
    [∀ k, NeZero (S k)] (β : ℝ) : ℝ :=
  actVar G n S β / Fintype.card (Plaquette (RTorus n S))

theorem continuousOn_actVar {n : ℕ} {S : Fin 3 → ℕ} [NeZero n] [∀ k, NeZero (S k)] :
    ContinuousOn (actVar G n S) (Ici 0) :=
  (continuousOn_expect (continuous_act.mul continuous_act)).sub
    ((continuousOn_expect continuous_act).mul (continuousOn_expect continuous_act))

section

variable {L : ℕ} [NeZero L]

/-- The first derivative of the defect as a difference of mean actions. -/
theorem plaqDiff_eq_act {β : ℝ} (hβ : 0 ≤ β) : 16 * (L : ℝ) ^ 4 * plaqDiff G L β
    = ∫ U, act U ∂(ymMeasureG G (Site := RTorus (2 * L) (Ssp L)) β)
      - 2 * ∫ U, act U ∂(ymMeasureG G (Site := RTorus L (Ssp L)) β) := by
  rw [← sum_plaq_diff hβ, integral_act hβ, integral_act hβ, Finset.sum_sub_distrib,
    sum_cov_plaq (fun q => ∫ U, plaqTerm U q ∂(ymMeasureG G (Site := RTorus L (Ssp L)) β)),
    nsmul_eq_mul]
  push_cast; ring

theorem card_plaq_small : (Fintype.card (Plaquette (RTorus L (Ssp L))) : ℝ) = 48 * (L : ℝ) ^ 4 := by
  rw [card_plaquette]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Fin.prod_univ_three, Ssp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast; ring

theorem actVar_sub (β : ℝ) : 2 * actVar G L (Ssp L) β - actVar G (2 * L) (Ssp L) β
    = 96 * (L : ℝ) ^ 4 * (specHeat G L (Ssp L) β - specHeat G (2 * L) (Ssp L) β) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold specHeat
  rw [card_plaq_small, card_plaq_seed]
  field_simp
  ring

/-- **Second derivative of the defect** (one-sided at `β = 0`). -/
theorem hasDerivWithinAt_plaqDiff {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivWithinAt (fun b => 16 * (L : ℝ) ^ 4 * plaqDiff G L b)
      (96 * (L : ℝ) ^ 4 * (specHeat G L (Ssp L) β - specHeat G (2 * L) (Ssp L) β)) (Ici 0) β := by
  have h1 := hasDerivWithinAt_expect (G := G) (X := RTorus (2 * L) (Ssp L)) hβ continuous_act
  have h2 := hasDerivWithinAt_expect (G := G) (X := RTorus L (Ssp L)) hβ continuous_act
  refine ((h1.sub (h2.const_mul 2)).congr (fun b hb => plaqDiff_eq_act hb)
    (plaqDiff_eq_act hβ)).congr_deriv ?_
  rw [← actVar_sub]
  unfold actVar
  ring

/-- At `β = 0` the mean plaquette does not see the box. -/
theorem plaqDiff_zero (hL : 5 ≤ L) : plaqDiff G L 0 = 0 := by
  refine Finset.sum_eq_zero fun o _ => ?_
  have h : ∀ s : ℝ, 1 ≤ s → |meanPlaq G L (Ssp L) 0 o.1.1 o.1.2
      - meanPlaq G (2 * L) (Ssp L) 0 o.1.1 o.1.2| ≤ 8 * s⁻¹ := by
    intro s hs
    have h1 := meanPlaq_compare (G := G) (L := L) (S := Ssp L) le_rfl
      (timeMixing_strong le_rfl hs (by norm_num)) (by omega) o
    refine h1.trans ?_
    have hs0 : 0 < s := by linarith
    have h2 : (s⁻¹) ^ ((L - 1) / 2) ≤ (s⁻¹) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs) (by omega)
    calc 8 * s * (s⁻¹) ^ ((L - 1) / 2) ≤ 8 * s * (s⁻¹) ^ 2 := by gcongr
      _ = 8 * s⁻¹ := by field_simp
  have h0 : |meanPlaq G L (Ssp L) 0 o.1.1 o.1.2
      - meanPlaq G (2 * L) (Ssp L) 0 o.1.1 o.1.2| ≤ 0 := by
    have ht : Filter.Tendsto (fun s : ℝ => 8 * s⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 8
    exact ge_of_tendsto ht (Filter.eventually_atTop.2 ⟨1, h⟩)
  have := abs_nonpos_iff.1 h0
  linarith

/-- **The defect as a specific-heat finite-size effect.** -/
theorem defect_eq_integral_specHeat (hL : 5 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    defect G β L = ∫ t in (0 : ℝ)..β, 96 * (L : ℝ) ^ 4 * (β - t)
      * (specHeat G L (Ssp L) t - specHeat G (2 * L) (Ssp L) t) := by
  have hF : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun t => (β - t) * (16 * (L : ℝ) ^ 4 * plaqDiff G L t) + defect G t L)
      (96 * (L : ℝ) ^ 4 * (β - t) * (specHeat G L (Ssp L) t - specHeat G (2 * L) (Ssp L) t))
      (Ici 0) t := fun t ht => by
    have h1 := ((hasDerivAt_id t).const_sub β).hasDerivWithinAt (s := Ici 0)
    refine ((h1.mul (hasDerivWithinAt_plaqDiff (G := G) (L := L) ht)).add
      (hasDerivAt_defect ht).hasDerivWithinAt).congr_deriv ?_
    simp only [id]; ring
  have hc : ContinuousOn (fun t => 96 * (L : ℝ) ^ 4 * (β - t)
      * (specHeat G L (Ssp L) t - specHeat G (2 * L) (Ssp L) t)) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_actVar.div_const _).sub (continuousOn_actVar.div_const _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβ
    (fun t ht => ((hF t ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hF t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
    (hc.mono (uIcc_subset_Ici hβ)).intervalIntegrable]
  simp only [plaqDiff_zero hL, defect_zero_beta]
  ring

/-- **How small the specific-heat finite-size effect must be**: order `L⁻⁴ β⁻²`, one-sided. -/
theorem seedAt_of_specHeat (hL : 256 ≤ L) {β v : ℝ} (hβ : 0 ≤ β)
    (h : ∀ t ∈ Icc 0 β, specHeat G L (Ssp L) t - specHeat G (2 * L) (Ssp L) t ≤ v)
    (hv : 48 * (L : ℝ) ^ 4 * β ^ 2 * v ≤ 0.058) : SeedAt G β L := by
  refine ⟨hL, ?_⟩
  rw [defect_eq_integral_specHeat (by omega) hβ]
  have hc : ContinuousOn (fun t => 96 * (L : ℝ) ^ 4 * (β - t)
      * (specHeat G L (Ssp L) t - specHeat G (2 * L) (Ssp L) t)) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_actVar.div_const _).sub (continuousOn_actVar.div_const _))
  refine (intervalIntegral.integral_mono_on hβ (g := fun t => 96 * (L : ℝ) ^ 4 * v * (β - t))
    (hc.mono (uIcc_subset_Ici hβ)).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_).trans ?_
  · have h1 : 0 ≤ 96 * (L : ℝ) ^ 4 * (β - t) := mul_nonneg (by positivity) (sub_nonneg.2 ht.2)
    calc _ ≤ 96 * (L : ℝ) ^ 4 * (β - t) * v := mul_le_mul_of_nonneg_left (h t ht) h1
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have : ∫ t in (0 : ℝ)..β, (β - t) = β ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => t) _ _), intervalIntegral.integral_const,
        integral_id]
      simp only [smul_eq_mul]; ring
    rw [this]
    linarith

end

end YangMills.TrackI

#print axioms YangMills.TrackI.hasDerivWithinAt_plaqDiff
#print axioms YangMills.TrackI.defect_eq_integral_specHeat
#print axioms YangMills.TrackI.seedAt_of_specHeat
