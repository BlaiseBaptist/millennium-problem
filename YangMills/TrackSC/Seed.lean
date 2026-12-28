import YangMills.TrackC.StrongCoupling
import YangMills.TrackSC.Compare
import YangMills.TrackBJ.Match

/-!
# Track SC (12): `SeedUpTo su2 (2/5)` and the uniform gap for `β ≤ 2/5`

`seed0_bound_two_fifths` follows `TrackCA.seed0_bound_third` (and through it Tracks D, C and
`Dob.Seed.seed0_bound`, vendor, MIT, José Cláudio da Silva Junior) with the new comparison.

This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackSC

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed YangMills.TrackC

theorem seed0_bound_two_fifths {L : ℕ} [NeZero L] {β s : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5)
    (hs : 1 ≤ s) (hθ : 0.9983 * s ^ 2 < 1) {R : ℕ} (hR : 3 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |E8.seed0 (FwG UGroup.su2 β) L| ≤ 6 * (2 * L : ℝ) ^ 4 * (288 * (s⁻¹) ^ (R - 3)) * β := by
  have hS : ∀ k, 2 * R + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) (Ssp L)) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG UGroup.su2 (Site := RTorus L (Ssp L)) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ) * (288 * (s⁻¹) ^ (R - 3)) := by
    intro b hb
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ =>
      plaq_compare_two_fifths hb.1 (hb.2.le.trans hβ1) hs hθ hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b hb => (hasDerivAt_Fseed (G := UGroup.su2) (L := L) (S := Ssp L) hb.1).hasDerivWithinAt)
    hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- Decay beats volume. -/
theorem exists_scale' {s : ℝ} (hs : 1 < s) :
    ∃ m : ℕ, 128 ≤ m ∧
      6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (288 * (s⁻¹) ^ (m - 3)) ≤ 0.058 := by
  have h0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have h1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (abs_lt.mpr ⟨by linarith, h1⟩)
  set A : ℝ := 6 * 288 * 1296 * s ^ 3 with hA
  have hAp : 0 < A := by positivity
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 0.058 / A by positivity))
  obtain ⟨m, hm, hm1⟩ := (hev.and (Filter.eventually_ge_atTop 128)).exists
  refine ⟨m, hm1, ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hp : (s⁻¹) ^ (m - 3) = s ^ 3 * (s⁻¹) ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    field_simp
  have hL : (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 ≤ (6 * (m : ℝ)) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast; linarith
  rw [lt_div_iff₀ hAp] at hm
  calc 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (288 * (s⁻¹) ^ (m - 3))
      ≤ 6 * (6 * (m : ℝ)) ^ 4 * (288 * (s⁻¹) ^ (m - 3)) := by gcongr
    _ = (m : ℝ) ^ 4 * (s⁻¹) ^ m * A := by rw [hp, hA]; ring
    _ ≤ 0.058 := hm.le

/-- **The seed for SU(2) at every coupling `0 ≤ β ≤ 2/5`**, with no hypothesis. -/
theorem seedUpTo_su2_two_fifths : SeedUpTo UGroup.su2 (2 / 5) := by
  intro β hβ hβ1
  have hs : (1 : ℝ) < 1.0008 := by norm_num
  obtain ⟨m, hm, hb⟩ := exists_scale' hs
  refine ⟨2 * m + 1, by omega, (le_abs_self _).trans
    ((seed0_bound_two_fifths (L := 2 * m + 1) (R := m) hβ hβ1 hs.le (by norm_num) (by omega)
      (by omega)).trans ?_)⟩
  have h0 : 0 ≤ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (288 * ((1.0008 : ℝ)⁻¹) ^ (m - 3)) := by
    positivity
  nlinarith

/-- **SU(2) lattice gauge theory in four dimensions has a mass gap at strong coupling, uniformly in
the spatial volume, for `0 ≤ β ≤ 2/5`.** For the Wilson action `β Σ_p (1 - ½ Re tr U_p)` there is
one `m > 0`, depending on `β` only, such that on every periodic slice `(ℤ/n)³` the transfer operator
has a strictly positive vacuum and every state orthogonal to it decays by at least `exp(-m)` per
unit of lattice time relative to the vacuum.

This is at fixed lattice spacing and strong coupling. It says nothing about `β > 2/5`, about the
infinite-volume state, or about the continuum limit `β → ∞`. No value of `m` is given. -/
theorem su2_uniform_gap_two_fifths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 5) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  obtain ⟨L, hL⟩ := seedUpTo_su2_two_fifths β hβ h
  obtain ⟨m, hm, H⟩ := TrackA.uniform_gap_of_seed hβ hL
  exact ⟨m, hm, fun n _ => TrackBJ.transferGap_of_hasGap hβ (H n)⟩

end YangMills.TrackSC

#print axioms YangMills.TrackSC.seedUpTo_su2_two_fifths
#print axioms YangMills.TrackSC.su2_uniform_gap_two_fifths
