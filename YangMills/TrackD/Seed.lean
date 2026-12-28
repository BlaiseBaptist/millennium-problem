import YangMills.TrackC.StrongCoupling
import YangMills.TrackD.Compare

/-!
# Track D (iv): `SeedUpTo su2 β₁` for every `β₁ < 1/(2√3) = 0.2886…`

`seed0_bound_su2` follows `YangMills.TrackC.seed0_bound_fix` and `Dob.Seed.seed0_bound`
(vendor, MIT, José Cláudio da Silva Junior) with the SU(2) comparison `plaq_compare_su2`.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackD

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed YangMills.TrackC

variable {L : ℕ} [NeZero L]

theorem seed0_bound_su2 {β s : ℝ} (hβ : 0 ≤ β) (hβ2 : 12 * β ^ 2 ≤ 1) (hs : 1 ≤ s)
    (hθ : 12 * (Real.sqrt 3 / 6 * β) * s < 1) {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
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
    have hθb : 12 * (Real.sqrt 3 / 6 * b) * s < 1 := by
      refine lt_of_le_of_lt ?_ hθ
      gcongr
    have hb2 : 12 * b ^ 2 ≤ 1 := by nlinarith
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

/-- **T1 for SU(2) up to `1/(2√3)`.** -/
theorem seedUpTo_su2 : ∀ β₁ < 1 / (2 * Real.sqrt 3), SeedUpTo UGroup.su2 β₁ := by
  intro β₁ h₁ β hβ hβ₁
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h : 2 * Real.sqrt 3 * β < 1 := by
    have := lt_of_le_of_lt hβ₁ h₁
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hβ2 : 12 * β ^ 2 ≤ 1 := by
    have : (2 * Real.sqrt 3 * β) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h.le
    nlinarith
  have hβ1 : β ≤ 1 := by nlinarith
  obtain ⟨s, hs, hsβ⟩ : ∃ s : ℝ, 1 < s ∧ 12 * (Real.sqrt 3 / 6 * β) * s < 1 := by
    have h0 : 0 ≤ 2 * Real.sqrt 3 * β := by positivity
    refine ⟨1 + (1 - 2 * Real.sqrt 3 * β) / 2, by linarith, ?_⟩
    rw [show 12 * (Real.sqrt 3 / 6 * β) = 2 * Real.sqrt 3 * β by ring]
    nlinarith
  exact seedAt_of_bound UGroup.su2 hβ hβ1 hs fun m hm =>
    seed0_bound_su2 (L := 2 * m + 1) (R := m) hβ hβ2 hs.le hsβ (by omega) (by omega)

/-- **Numerical form**: `β₁ = 0.2886` for SU(2). -/
theorem seedUpTo_su2_2886 : SeedUpTo UGroup.su2 0.2886 := by
  apply seedUpTo_su2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end YangMills.TrackD

#print axioms YangMills.TrackD.sens
#print axioms YangMills.TrackD.compare_metric
#print axioms YangMills.TrackD.seedUpTo_su2
#print axioms YangMills.TrackD.seedUpTo_su2_2886
