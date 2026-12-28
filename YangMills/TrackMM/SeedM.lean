import YangMills.TrackBK.Seed
import YangMills.TrackMM.TorusM

/-!
# Track MM (13): `SeedUpTo su2 (16/25)` and the uniform gap for `β ≤ 16/25`

`seed0_bound` follows `TrackBK.seed0_bound` (and through it Tracks SC, CA, D, C and
`Dob.Seed.seed0_bound`, vendor, MIT, José Cláudio da Silva Junior) with the new comparison.

This is strong coupling at fixed lattice spacing. It says nothing about the continuum limit.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackMM

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed YangMills.TrackC

theorem seed0_bound {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 16 / 25)
    {R : ℕ} (hR : 4 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |E8.seed0 (FwG UGroup.su2 β) L|
      ≤ 6 * (2 * L : ℝ) ^ 4 * (KK0 * (2001 / 2000 : ℝ)⁻¹ ^ (R - 4)) * β := by
  have hS : ∀ k, 2 * R + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) (Ssp L)) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG UGroup.su2 (Site := RTorus L (Ssp L)) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ)
          * (KK0 * (2001 / 2000 : ℝ)⁻¹ ^ (R - 4)) := by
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

/-- **The seed for SU(2) at every coupling `0 ≤ β ≤ 16/25`**, with no hypothesis. -/
theorem seedUpTo_su2_sixteen_twentyfifths : SeedUpTo UGroup.su2 (16 / 25) := by
  intro β hβ hβ1
  obtain ⟨m, hm, hb⟩ := TrackBK.exists_scale (s := 2001 / 2000) (by norm_num) KK0_pos
  refine ⟨2 * m + 1, by omega, (le_abs_self _).trans
    ((seed0_bound (L := 2 * m + 1) (R := m) hβ hβ1 (by omega) (by omega)).trans ?_)⟩
  have h0 : 0 ≤ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (KK0 * ((2001 / 2000 : ℝ)⁻¹) ^ (m - 4)) := by
    have := KK0_pos; positivity
  nlinarith

/-- **SU(2) lattice gauge theory in four dimensions has a mass gap at strong coupling, uniformly in
the spatial volume, for `0 ≤ β ≤ 16/25`.** For the Wilson action `β Σ_p (1 - ½ Re tr U_p)` there is
one `m > 0`, depending on `β` only, such that on every periodic slice `(ℤ/n)³` the transfer operator
has a strictly positive vacuum and every state orthogonal to it decays by at least `exp(-m)` per
unit of lattice time relative to the vacuum.

This is at fixed lattice spacing and strong coupling. It says nothing about `β > 16/25`, about the
infinite-volume state, or about the continuum limit `β → ∞`. No value of `m` is given. -/
theorem su2_uniform_gap_sixteen_twentyfifths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 16 / 25) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  obtain ⟨L, hL⟩ := seedUpTo_su2_sixteen_twentyfifths β hβ h
  obtain ⟨m, hm, H⟩ := TrackA.uniform_gap_of_seed hβ hL
  exact ⟨m, hm, fun n _ => TrackBJ.transferGap_of_hasGap hβ (H n)⟩

end YangMills.TrackMM

#print axioms YangMills.TrackMM.seedUpTo_su2_sixteen_twentyfifths
#print axioms YangMills.TrackMM.su2_uniform_gap_sixteen_twentyfifths
