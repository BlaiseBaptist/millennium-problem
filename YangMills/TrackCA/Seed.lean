import YangMills.TrackC.StrongCoupling
import YangMills.TrackCA.Compare

/-!
# Track CA: `SeedUpTo su2 β₁` for every `β₁ < 1/3`

`seed0_bound_third` follows `YangMills.TrackD.seed0_bound_su2` (and through it Track C and
`Dob.Seed.seed0_bound`, vendor, MIT, José Cláudio da Silva Junior) with the sharp influence `β/4`.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackCA

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed YangMills.TrackC

variable {L : ℕ} [NeZero L]

theorem seed0_bound_third {β s : ℝ} (hβ : 0 ≤ β) (hβ2 : 9 * β ^ 2 ≤ 1) (hs : 1 ≤ s)
    (hθ : 12 * (1 / 4 * β) * s < 1) {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |E8.seed0 (FwG UGroup.su2 β) L| ≤ 6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β := by
  have hS : ∀ k, 2 * R + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) (Ssp L)) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG UGroup.su2 (Site := RTorus L (Ssp L)) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ) * (8 * (s⁻¹) ^ (R - 1)) := by
    intro b hb
    have hb0 := hb.1
    have hb1 := hb.2.le
    have hθb : 12 * (1 / 4 * b) * s < 1 := by
      refine lt_of_le_of_lt ?_ hθ
      gcongr
    have hb2 : 9 * b ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ =>
      plaq_compare_su2 hb0 hs hb2 hθb hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b hb => (hasDerivAt_Fseed (G := UGroup.su2) (L := L) (S := Ssp L) hb.1).hasDerivWithinAt)
    hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- **T1 for SU(2) up to `1/3`**, with no hypothesis. -/
theorem seedUpTo_su2_third : ∀ β₁ < (1 / 3 : ℝ), SeedUpTo UGroup.su2 β₁ := by
  intro β₁ h₁ β hβ hβ₁
  have h : 3 * β < 1 := by linarith
  obtain ⟨s, hs, hsβ⟩ : ∃ s : ℝ, 1 < s ∧ 12 * (1 / 4 * β) * s < 1 :=
    ⟨1 + (1 - 3 * β) / 2, by linarith, by nlinarith⟩
  exact seedAt_of_bound UGroup.su2 hβ (by linarith) hs fun m hm =>
    seed0_bound_third (L := 2 * m + 1) (R := m) hβ (by nlinarith) hs.le hsβ (by omega) (by omega)

/-- **Numerical form.** -/
theorem seedUpTo_su2_333 : SeedUpTo UGroup.su2 0.333 := seedUpTo_su2_third _ (by norm_num)

/-- The constant `1/4` in `cov_lip` cannot be lowered: `f = ⟨e,·⟩` attains it at `a = 0`. -/
theorem cov_sharp {e : Quaternion ℝ} (he : ‖e‖ = 1) :
    TrackD.Lip1 (fun U => inner ℝ e (TrackD.qt U)) ∧
      TrackD.vN 0 (fun U => inner ℝ e (TrackD.qt U) * inner ℝ e (TrackD.qt U))
          * TrackD.vN 0 (fun _ => 1)
        - TrackD.vN 0 (fun U => inner ℝ e (TrackD.qt U))
          * TrackD.vN 0 (fun U => inner ℝ e (TrackD.qt U))
        = 1 / 4 * TrackD.vN 0 (fun _ => 1) ^ 2 := by
  constructor
  · intro s t
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [he, one_mul]; rfl
  · have h2 := TrackD.mom_02 0 e
    have h1 := TrackD.mom_rec 0 e 0 0
    norm_num [TrackD.mom] at h1
    simp only [TrackD.mom, pow_zero, one_mul, he] at h2
    have e1 : TrackD.vN 0 (fun U => inner ℝ e (TrackD.qt U)) = 0 := by
      simpa [TrackD.vN] using h1
    have e2 : TrackD.vN 0 (fun U => inner ℝ e (TrackD.qt U) * inner ℝ e (TrackD.qt U))
        = 1 / 4 := by
      simp only [TrackD.vN, inner_zero_left, Real.exp_zero, mul_one, ← sq, h2]; norm_num
    have e3 : TrackD.vN 0 (fun _ => 1) = 1 := by simp [TrackD.vN]
    rw [e1, e2, e3]; norm_num

end YangMills.TrackCA

#print axioms YangMills.TrackCA.cov_sharp
#print axioms YangMills.TrackCA.cov_lip
#print axioms YangMills.TrackCA.sens
#print axioms YangMills.TrackCA.seedUpTo_su2_third
#print axioms YangMills.TrackCA.seedUpTo_su2_333
