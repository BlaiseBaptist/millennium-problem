import YangMills.Target

/-!
# Track C, step 1: `SeedUpTo G β₁` for every `β₁ < 1/18`

`exists_scale`: for `s > 1` the factor `s^{-(R-1)}`, `R = m`, `L = 2m+1`, beats `6 (2L)^4 · 8`.
Uses `Dob.Seed.seed0_bound` (vendor, MIT, José Cláudio da Silva Junior).
-/

set_option autoImplicit false

namespace YangMills.TrackC

open YangMillsMassGap YangMillsMassGap.G5A

/-- The exponential beats the volume: some `m ≥ 128` works with `L = 2m+1`, `R = m`. -/
theorem exists_scale {s : ℝ} (hs : 1 < s) :
    ∃ m : ℕ, 128 ≤ m ∧
      6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (8 * (s⁻¹) ^ (m - 1)) ≤ 0.058 := by
  have h0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have h1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (abs_lt.mpr ⟨by linarith, h1⟩)
  set C : ℝ := 48 * 1296 * s with hC
  have hCp : 0 < C := by positivity
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 0.058 / C by positivity))
  obtain ⟨m, hm, hm1⟩ := (hev.and (Filter.eventually_ge_atTop 128)).exists
  refine ⟨m, hm1, ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hp : (s⁻¹) ^ (m - 1) = s * (s⁻¹) ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  have hL : (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 ≤ (6 * (m : ℝ)) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast; linarith
  rw [lt_div_iff₀ hCp] at hm
  calc 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (8 * (s⁻¹) ^ (m - 1))
      ≤ 6 * (6 * (m : ℝ)) ^ 4 * (8 * (s⁻¹) ^ (m - 1)) := by gcongr
    _ = (m : ℝ) ^ 4 * (s⁻¹) ^ m * C := by rw [hp, hC]; ring
    _ ≤ 0.058 := hm.le

/-- Any bound of the vendor's shape with rate `s > 1` gives the seed. -/
theorem seedAt_of_bound {d : ℕ} (G : UGroup d) {β s : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 1 < s)
    (h : ∀ m : ℕ, 128 ≤ m →
      |defect G β (2 * m + 1)| ≤ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (8 * (s⁻¹) ^ (m - 1)) * β) :
    ∃ L, SeedAt G β L := by
  obtain ⟨m, hm, hb⟩ := exists_scale hs
  refine ⟨2 * m + 1, by omega, (le_abs_self _).trans ((h m hm).trans ?_)⟩
  have h0 : 0 ≤ 6 * (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ 4 * (8 * (s⁻¹) ^ (m - 1)) := by
    have : 0 < s⁻¹ := inv_pos.mpr (by linarith)
    positivity
  nlinarith

/-- **Step 1.** The seed at every coupling in `[0, β₁]`, for every `β₁ < 1/18` and every group. -/
theorem seedUpTo_of_lt_one_div_eighteen {d : ℕ} (G : UGroup d) :
    ∀ β₁ < (1 / 18 : ℝ), SeedUpTo G β₁ := by
  intro β₁ h₁ β hβ hβ₁
  have h18 : 18 * β < 1 := by linarith
  obtain ⟨s, hs, hsβ⟩ : ∃ s : ℝ, 1 < s ∧ 18 * β * s < 1 := by
    refine ⟨1 + (1 - 18 * β) / 2, by linarith, ?_⟩
    nlinarith
  exact seedAt_of_bound G hβ (by linarith) hs fun m hm =>
    Dob.Seed.seed0_bound (L := 2 * m + 1) (R := m) hβ hs.le hsβ (by omega) (by omega)

end YangMills.TrackC

#print axioms YangMills.TrackC.seedUpTo_of_lt_one_div_eighteen
