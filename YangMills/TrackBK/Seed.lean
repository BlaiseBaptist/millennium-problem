import YangMills.TrackC.StrongCoupling
import YangMills.TrackBK.Torus
import YangMills.TrackBJ.Match

/-!
# Track BK (12): `SeedUpTo su2 (11/20)` and the uniform gap for `β ≤ 11/20`

`seed0_bound` follows `TrackSD.seed0_bound` (and through it Tracks SC, CA, D, C and
`Dob.Seed.seed0_bound`, vendor, MIT, José Cláudio da Silva Junior) with the new comparison.

This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackBK

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed YangMills.TrackC

theorem seed0_bound {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 11 / 20)
    {R : ℕ} (hR : 4 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |E8.seed0 (FwG UGroup.su2 β) L|
      ≤ 6 * (2 * L : ℝ) ^ 4 * (KK0 * (1.01 : ℝ)⁻¹ ^ (R - 4)) * β := by
  have hS : ∀ k, 2 * R + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) (Ssp L)) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG UGroup.su2 (Site := RTorus L (Ssp L)) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ)
          * (KK0 * (1.01 : ℝ)⁻¹ ^ (R - 4)) := by
    intro b hb
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ =>
      plaq_compare hb.1 (hb.2.le.trans hβ1) hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b hb => (hasDerivAt_Fseed (G := UGroup.su2) (L := L) (S := Ssp L) hb.1).hasDerivWithinAt)
    hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- Decay beats volume. -/
theorem exists_scale {s K : ℝ} (hs : 1 < s) (hK : 0 < K) :
    ∃ m : ℕ, 128 ≤ m ∧ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (K * (s⁻¹) ^ (m - 4)) ≤ 0.04 := by
  have h0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have h1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (abs_lt.mpr ⟨by linarith, h1⟩)
  set A : ℝ := 6 * K * 1296 * s ^ 4 with hA
  have hAp : 0 < A := by positivity
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 0.04 / A by positivity))
  obtain ⟨m, hm, hm1⟩ := (hev.and (Filter.eventually_ge_atTop 128)).exists
  refine ⟨m, hm1, ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hp : (s⁻¹) ^ (m - 4) = s ^ 4 * (s⁻¹) ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    field_simp
  have hL : (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 ≤ (6 * (m : ℝ)) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast; linarith
  rw [lt_div_iff₀ hAp] at hm
  calc 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (K * (s⁻¹) ^ (m - 4))
      ≤ 6 * (6 * (m : ℝ)) ^ 4 * (K * (s⁻¹) ^ (m - 4)) := by gcongr
    _ = (m : ℝ) ^ 4 * (s⁻¹) ^ m * A := by rw [hp, hA]; ring
    _ ≤ 0.04 := hm.le

/-- **The seed for SU(2) at every coupling `0 ≤ β ≤ 11/20`**, with no hypothesis. -/
theorem seedUpTo_su2_eleven_twentieths : SeedUpTo UGroup.su2 (11 / 20) := by
  intro β hβ hβ1
  obtain ⟨m, hm, hb⟩ := exists_scale (s := 1.01) (by norm_num) KK0_pos
  refine ⟨2 * m + 1, by omega, (le_abs_self _).trans
    ((seed0_bound (L := 2 * m + 1) (R := m) hβ hβ1 (by omega) (by omega)).trans ?_)⟩
  have h0 : 0 ≤ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (KK0 * ((1.01 : ℝ)⁻¹) ^ (m - 4)) := by
    have := KK0_pos; positivity
  nlinarith

/-- **SU(2) lattice gauge theory in four dimensions has a mass gap at strong coupling, uniformly in
the spatial volume, for `0 ≤ β ≤ 11/20`.** For the Wilson action `β Σ_p (1 - ½ Re tr U_p)` there is
one `m > 0`, depending on `β` only, such that on every periodic slice `(ℤ/n)³` the transfer operator
has a strictly positive vacuum and every state orthogonal to it decays by at least `exp(-m)` per
unit of lattice time relative to the vacuum.

This is at fixed lattice spacing and strong coupling. It says nothing about `β > 11/20`, about the
infinite-volume state, or about the continuum limit `β → ∞`. No value of `m` is given. -/
theorem su2_uniform_gap_eleven_twentieths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 11 / 20) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  obtain ⟨L, hL⟩ := seedUpTo_su2_eleven_twentieths β hβ h
  obtain ⟨m, hm, H⟩ := TrackA.uniform_gap_of_seed hβ hL
  exact ⟨m, hm, fun n _ => TrackBJ.transferGap_of_hasGap hβ (H n)⟩

end YangMills.TrackBK

#print axioms YangMills.TrackBK.seedUpTo_su2_eleven_twentieths
#print axioms YangMills.TrackBK.su2_uniform_gap_eleven_twentieths
