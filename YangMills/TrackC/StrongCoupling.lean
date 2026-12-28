import YangMills.TrackC.Growth
import YangMills.TrackC.Compare

/-!
# Track C, step 2: `SeedUpTo G β₁` whenever `12 tanh β₁ < 1`

Every gauge group. The threshold is `artanh (1/12) = 0.0835…`, against `1/18 = 0.0555…` for the
vendor's argument. `seed0_bound_fix` follows `Dob.Seed.Fseed_bound` and `Dob.Seed.seed0_bound`
(vendor, MIT, José Cláudio da Silva Junior) with the sharper plaquette comparison.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackC

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed

variable {d : ℕ} {G : UGroup d} {L : ℕ} [NeZero L]

theorem seed0_bound_fix {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 12 * Real.tanh β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |E8.seed0 (FwG G β) L| ≤ 6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β := by
  have hS : ∀ k, 2 * R + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) (Ssp L)) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L (Ssp L)) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ) * (8 * (s⁻¹) ^ (R - 1)) := by
    intro b hb
    have hθb : 12 * Real.tanh b * s < 1 := by
      have := mul_le_mul_of_nonneg_right (tanh_mono' hb.2.le) (show 0 ≤ s by linarith)
      linarith
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => plaq_compare_fix hb.1 hs hθb hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b hb => (hasDerivAt_Fseed (G := G) (L := L) (S := Ssp L) hb.1).hasDerivWithinAt)
    hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- **T1 up to `artanh (1/12)`**, for every gauge group. -/
theorem seedUpTo_of_twelve_tanh_lt_one {d : ℕ} (G : UGroup d) {β₁ : ℝ}
    (h₁ : 12 * Real.tanh β₁ < 1) : SeedUpTo G β₁ := by
  intro β hβ hβ₁
  have ht0 := tanh_nonneg' hβ
  have ht : 12 * Real.tanh β < 1 := by have := tanh_mono' hβ₁; linarith
  have hβ1 : β ≤ 1 := by
    by_contra hc
    push Not at hc
    have h2 := tanh_mono' hc.le
    have h3 := tanh_eq_ratio 2
    rw [div_self two_ne_zero] at h3
    have h4 := Real.add_one_le_exp (2 : ℝ)
    have h5 : (1 : ℝ) / 2 ≤ Real.tanh 1 := by
      rw [h3, div_le_div_iff₀ two_pos (by positivity)]; linarith
    linarith
  obtain ⟨s, hs, hsβ⟩ : ∃ s : ℝ, 1 < s ∧ 12 * Real.tanh β * s < 1 :=
    ⟨1 + (1 - 12 * Real.tanh β) / 2, by linarith, by nlinarith⟩
  exact seedAt_of_bound G hβ hβ1 hs fun m hm =>
    seed0_bound_fix (L := 2 * m + 1) (R := m) hβ hs.le hsβ (by omega) (by omega)

/-- The same threshold written with `artanh`. -/
theorem seedUpTo_of_lt_artanh {d : ℕ} (G : UGroup d) :
    ∀ β₁ < Real.artanh (1 / 12), SeedUpTo G β₁ := by
  intro β₁ h₁
  apply seedUpTo_of_twelve_tanh_lt_one
  have h := tanh_mono' h₁.le
  rw [Real.tanh_artanh (by constructor <;> norm_num)] at h
  have hne : Real.tanh β₁ ≠ 1 / 12 := by
    intro e
    rw [← e, Real.artanh_tanh] at h₁
    exact lt_irrefl _ h₁
  have := lt_of_le_of_ne h hne
  linarith

/-- **Numerical form**: `β₁ = 0.0835`, for every gauge group. -/
theorem seedUpTo_835 {d : ℕ} (G : UGroup d) : SeedUpTo G 0.0835 := by
  apply seedUpTo_of_twelve_tanh_lt_one
  have h := tanh_eq_ratio 0.167
  rw [show (0.167 : ℝ) / 2 = 0.0835 by norm_num] at h
  have hu : Real.exp 0.167 < 13 / 11 := by
    have := Real.exp_bound' (x := 0.167) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine this.trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp := Real.exp_pos 0.167
  rw [h, ← mul_div_assoc, div_lt_one (by linarith)]
  linarith

end YangMills.TrackC

#print axioms YangMills.TrackC.seedUpTo_of_twelve_tanh_lt_one
#print axioms YangMills.TrackC.seedUpTo_of_lt_artanh
#print axioms YangMills.TrackC.seedUpTo_835
