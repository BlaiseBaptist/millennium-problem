import YangMills.Target
import SylInd

/-!
# Track CV, part 4: axis symmetry and transfer spectra do not remove the ultraviolet hypothesis

`Syl.SymSpec` (axis symmetry, a positive trace in every direction) is all that the purity theorem
uses. `Zmax a b c d = 2^a + 2^b + 2^c + 2^d` satisfies it. On **every** slice its top eigenvalue is
2, simple, and all others are 1: one gap `log 2` for all slices. Yet its defect is at least
`2 L log 2`, so it has no seed. The missing input is `SubUV`: here the defect grows linearly.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackCV

/-- The family, at one coupling. -/
def Zmax (a b c d : ℕ) : ℝ := 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d

/-- One eigenvalue 2 and `2^b + 2^c + 2^d` eigenvalues 1. -/
theorem zmax_spectrum (b c d : ℕ) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, i ≠ j0 → μ i = 1) ∧ μ j0 = 2 ∧
      ∀ t, HasSum (fun i => μ i ^ t) (Zmax t b c d) := by
  refine ⟨Option (Fin (2 ^ b + 2 ^ c + 2 ^ d)), fun o => o.elim 2 fun _ => 1, none,
    fun i => by cases i <;> simp, fun i hi => by cases i <;> simp_all, rfl, fun t => ?_⟩
  have e : Zmax t b c d = ∑ o : Option (Fin (2 ^ b + 2 ^ c + 2 ^ d)),
      (o.elim (2 : ℝ) fun _ => 1) ^ t := by
    rw [Fintype.sum_option]
    simp [Zmax, add_assoc]
  rw [e]
  exact hasSum_fintype _

theorem zmax_symSpec : Syl.SymSpec Zmax where
  s01 a b c d := by unfold Zmax; ring
  s12 a b c d := by unfold Zmax; ring
  s23 a b c d := by unfold Zmax; ring
  spec b c d _ _ _ := by
    obtain ⟨ι, μ, j0, h0, h1, h2, hs⟩ := zmax_spectrum b c d
    refine ⟨ι, μ, j0, h0, fun i => ?_, by rw [h2]; norm_num, fun t _ => hs t⟩
    by_cases hi : i = j0
    · rw [hi]
    · rw [h1 i hi, h2]; norm_num

/-- The defect grows linearly. -/
theorem zmax_defect (L : ℕ) :
    2 * L * Real.log 2 ≤ Syl.A4 Zmax L (2 * L) (2 * L) (2 * L) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have a : Real.log 2 + 2 * L * Real.log 2 ≤ Real.log (Zmax L (2 * L) (2 * L) (2 * L)) := by
    have e : Real.log 2 + 2 * L * Real.log 2 = Real.log (2 * 2 ^ (2 * L)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    unfold Zmax
    have : (0 : ℝ) < 2 ^ L := by positivity
    have : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    linarith
  have b : Real.log (Zmax (2 * L) (2 * L) (2 * L) (2 * L)) =
      2 * Real.log 2 + 2 * L * Real.log 2 := by
    have e : Zmax (2 * L) (2 * L) (2 * L) (2 * L) = 2 ^ 2 * 2 ^ (2 * L) := by unfold Zmax; ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  unfold Syl.A4 Syl.Af
  linarith

/-- **A gap uniform over all slices does not give the seed from `SymSpec` alone.** -/
theorem symSpec_gap_not_imp_seed :
    ∃ Z : ℕ → ℕ → ℕ → ℕ → ℝ, Syl.SymSpec Z ∧
      (∀ b c d : ℕ, ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ 0 < μ j0 ∧
        (∀ i, i ≠ j0 → μ i ≤ Real.exp (-Real.log 2) * μ j0) ∧
        ∀ t, HasSum (fun i => μ i ^ t) (Z t b c d)) ∧
      ∀ L : ℕ, 256 ≤ L → 0.058 < Syl.A4 Z L (2 * L) (2 * L) (2 * L) := by
  refine ⟨Zmax, zmax_symSpec, fun b c d => ?_, fun L hL => ?_⟩
  · obtain ⟨ι, μ, j0, h0, h1, h2, hs⟩ := zmax_spectrum b c d
    refine ⟨ι, μ, j0, h0, by rw [h2]; norm_num, fun i hi => ?_, hs⟩
    rw [h1 i hi, h2, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · refine lt_of_lt_of_le ?_ (zmax_defect L)
    have h : (256 : ℝ) ≤ L := by exact_mod_cast hL
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    nlinarith

end YangMills.TrackCV

#print axioms YangMills.TrackCV.symSpec_gap_not_imp_seed
