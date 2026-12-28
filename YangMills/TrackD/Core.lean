import YangMills.TrackD.Moments
import YangMills.TrackD.Scalar

/-!
# Track D (ii): the covariance bound for smooth functions

For `F ∈ C¹(ℍ)` with tangential gradient at most one on S³ and oscillation at most two, `|e| = 1`
and `|a|² ≤ 4/3`, under the von Mises–Fisher law `∝ e^{⟨a,u⟩} dσ` the covariance of `F` and
`⟨e,u⟩` is at most `√3/6 ≈ 0.289` (`Cov.lean`). This file has the moment bounds. At `a = 0` the
gradient condition alone gives `8/(9π) ≈ 0.283` as the best constant, and `F = ⟨e,·⟩` gives `1/4`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackD

/-- Unnormalized von Mises–Fisher integral. -/
def vN (a : ℍ[ℝ]) (g : S2 → ℝ) : ℝ := ∫ U, g U * Real.exp ⟪a, qt U⟫_ℝ ∂sig

/-- Symmetrization under `u ↦ −u`. -/
theorem integral_even {H : ℍ[ℝ] → ℝ} (hH : Continuous H) :
    ∫ U, H (qt U) ∂sig = ∫ U, (H (qt U) + H (-qt U)) / 2 ∂sig := by
  have cq := continuous_qt
  have h := integral_left H (q := -1) (by simp)
  simp only [neg_one_mul] at h
  have i1 : Integrable (fun U : S2 => H (qt U)) sig := intg (by fun_prop)
  have i2 : Integrable (fun U : S2 => H (-qt U)) sig := intg (by fun_prop)
  rw [integral_div, integral_add i1 i2, h]; ring

theorem Y_sq_le {a : ℍ[ℝ]} (ha : ‖a‖ ^ 2 ≤ 3) (U : S2) : ⟪a, qt U⟫_ℝ ^ 2 ≤ 3 := by
  have h := abs_inner_qt_le a U
  have : ⟪a, qt U⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

theorem Z_ge (a : ℍ[ℝ]) : zD (‖a‖ ^ 2) ≤ vN a fun _ => 1 := by
  have cq := continuous_qt
  have h := integral_even (H := fun u => 1 * Real.exp ⟪a, u⟫_ℝ) (by fun_prop)
  have e : ∫ U : S2, (1 + ⟪a, qt U⟫_ℝ ^ 2 / 2 + ⟪a, qt U⟫_ℝ ^ 4 / 24) ∂sig = zD (‖a‖ ^ 2) := by
    have h2 := mom_02 (0 : ℍ[ℝ]) a
    have h4 := mom_04 (0 : ℍ[ℝ]) a
    simp only [mom, pow_zero, one_mul] at h2 h4
    rw [integral_add (intg (by fun_prop)) (intg (by fun_prop)),
      integral_add (integrable_const _) (intg (by fun_prop)), integral_div, integral_div, h2, h4]
    unfold zD
    simp; ring
  unfold vN
  rw [h, ← e]
  apply integral_mono (intg (by fun_prop)) (intg (by fun_prop))
  intro U
  have := Real.cosh_eq ⟪a, qt U⟫_ℝ
  have h3 := le_cosh ⟪a, qt U⟫_ℝ
  simp only [inner_neg_right, one_mul]
  linarith

theorem grad_moment {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 3) :
    vN a (fun U => (1 - ⟪a, qt U⟫_ℝ / 4) ^ 2 * (1 - ⟪e, qt U⟫_ℝ ^ 2))
      ≤ v0 (‖a‖ ^ 2) (⟪a, e⟫_ℝ ^ 2) := by
  have cq := continuous_qt
  have h := integral_even (H := fun u => (1 - ⟪a, u⟫_ℝ / 4) ^ 2 * (1 - ⟪e, u⟫_ℝ ^ 2)
    * Real.exp ⟪a, u⟫_ℝ) (by fun_prop)
  unfold vN
  rw [h]
  have h2 := mom_02 e a
  have h3 := mom_20 e a
  have h4 := mom_22 e a
  have h5 := mom_04 e a
  have h6 := mom_24 e a
  simp only [mom, pow_zero, one_mul, mul_one] at h2 h3 h4 h5 h6
  have ev : ∫ U : S2, (((1 + (1 / 16) * ⟪a, qt U⟫_ℝ ^ 2)
      - (⟪e, qt U⟫_ℝ ^ 2 + (1 / 16) * (⟪e, qt U⟫_ℝ ^ 2 * ⟪a, qt U⟫_ℝ ^ 2)))
      - ((1 / 120) * ⟪a, qt U⟫_ℝ ^ 4
        - (1 / 120) * (⟪e, qt U⟫_ℝ ^ 2 * ⟪a, qt U⟫_ℝ ^ 4))) ∂sig
      = v0 (‖a‖ ^ 2) (⟪a, e⟫_ℝ ^ 2) := by
    rw [integral_sub (intg (by fun_prop)) (intg (by fun_prop)),
      integral_sub (intg (by fun_prop)) (intg (by fun_prop)),
      integral_sub (intg (by fun_prop)) (intg (by fun_prop)),
      integral_add (integrable_const _) (intg (by fun_prop)),
      integral_add (intg (by fun_prop)) (intg (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, h2, h3, h4, h5, h6, he]
    unfold v0
    simp; ring
  rw [← ev]
  apply integral_mono (intg (by fun_prop)) (intg (by fun_prop))
  intro U
  have hX : ⟪e, qt U⟫_ℝ ^ 2 ≤ 1 := by
    have := abs_inner_qt_le e U
    rw [he] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have hc := Real.cosh_eq ⟪a, qt U⟫_ℝ
  have hs := Real.sinh_eq ⟪a, qt U⟫_ℝ
  have hk := mul_le_mul_of_nonneg_left (even_part_le (Y_sq_le ha U)) (sub_nonneg.2 hX)
  rw [hc, hs] at hk
  simp only [inner_neg_right]
  nlinarith [hk]

/-- The residual `cY − XY² − ΛX`. -/
def resid (e a : ℍ[ℝ]) (L : ℝ) (U : S2) : ℝ :=
  ⟪a, e⟫_ℝ * ⟪a, qt U⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ ^ 2 - L * ⟪e, qt U⟫_ℝ

theorem resid_moment {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 3) (L : ℝ) :
    vN a (fun U => resid e a L U ^ 2)
      ≤ tq (‖a‖ ^ 2) (⟪a, e⟫_ℝ ^ 2) L := by
  have cq := continuous_qt
  have h := integral_even (H := fun u => (⟪a, e⟫_ℝ * ⟪a, u⟫_ℝ - ⟪e, u⟫_ℝ * ⟪a, u⟫_ℝ ^ 2
    - L * ⟪e, u⟫_ℝ) ^ 2 * Real.exp ⟪a, u⟫_ℝ) (by fun_prop)
  unfold vN resid
  rw [h]
  -- expand `Q² (1 + 13Y²/20)` in monomials
  let co : Fin 10 → ℝ := ![⟪a, e⟫_ℝ ^ 2, 1, L ^ 2, -2 * ⟪a, e⟫_ℝ - 13 / 10 * ⟪a, e⟫_ℝ * L,
    -2 * ⟪a, e⟫_ℝ * L, 2 * L + 13 / 20 * L ^ 2, 13 / 20 * ⟪a, e⟫_ℝ ^ 2, 13 / 20,
    -13 / 10 * ⟪a, e⟫_ℝ, 13 / 10 * L]
  let ex : Fin 10 → ℕ × ℕ := ![(0, 2), (2, 4), (2, 0), (1, 3), (1, 1), (2, 2), (0, 4), (2, 6),
    (1, 5), (2, 4)]
  have ev : ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig
      = ∑ i, co i * mom e a (ex i).1 (ex i).2 := by
    rw [integral_finsetSum _ fun i _ => intg (by fun_prop)]
    simp only [integral_const_mul, mom]
  calc _ ≤ ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig := by
        apply integral_mono (intg (by fun_prop)) (intg (by fun_prop))
        intro U
        have hc := Real.cosh_eq ⟪a, qt U⟫_ℝ
        have hk := mul_le_mul_of_nonneg_left (cosh_le (Y_sq_le ha U))
          (sq_nonneg (⟪a, e⟫_ℝ * ⟪a, qt U⟫_ℝ - ⟪e, qt U⟫_ℝ * ⟪a, qt U⟫_ℝ ^ 2 - L * ⟪e, qt U⟫_ℝ))
        rw [hc] at hk
        simp only [inner_neg_right, Fin.sum_univ_succ, Fin.sum_univ_zero, co, ex]
        simp
        nlinarith [hk]
    _ = _ := by
        rw [ev]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, co, ex]
        simp [mom_02, mom_24, mom_20, mom_13, mom_11, mom_22, mom_04, mom_26, mom_15, he]
        unfold tq
        ring

end YangMills.TrackD
