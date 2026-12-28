import YangMills.TrackB.Coupling
import YangMills.TrackB.Upgrade

/-!
# Track B, part 3: the seeded couplings are open, and T1 self-extends

`seededSet G` is the set of couplings with a strict seed. It is relatively open in `[0, ∞)` and
contains `[0, 1/18)`, for every gauge group.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set Filter Topology

namespace YangMills.TrackB

variable {d : ℕ} (G : G5A.UGroup d)

/-- The seeded couplings (strict form). -/
def seededSet : Set ℝ := {β | 0 ≤ β ∧ ∃ L, 256 ≤ L ∧ defect G β L < 0.058}

/-- The non-strict form is the same set. -/
theorem mem_seededSet_iff {β : ℝ} : β ∈ seededSet G ↔ 0 ≤ β ∧ ∃ L, SeedAt G β L :=
  and_congr_right fun h => (exists_seedAt_iff_lt G h).symm

/-- An open subset of `ℝ` whose trace on `[0, ∞)` is `seededSet G`. -/
def seededOpen : Set ℝ := {β | ∃ L, 256 ≤ L ∧ defect G β L < 0.058}

theorem isOpen_seededOpen : IsOpen (seededOpen G) := by
  have : seededOpen G = ⋃ L : ℕ, ⋃ _ : 256 ≤ L, {β | defect G β L < 0.058} := by
    ext β; simp [seededOpen]
  rw [this]
  exact isOpen_iUnion fun L => isOpen_iUnion fun _ =>
    isOpen_lt (continuous_defect G L) continuous_const

theorem seededSet_eq : seededSet G = Ici 0 ∩ seededOpen G := rfl

/-- **Openness**: the seeded couplings are relatively open in `[0, ∞)`. -/
theorem isOpen_seededSet_rel : IsOpen ((↑) ⁻¹' seededSet G : Set (Ici (0 : ℝ))) := by
  have : ((↑) ⁻¹' seededSet G : Set (Ici (0 : ℝ))) = (↑) ⁻¹' seededOpen G := by
    ext x; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [this]
  exact (isOpen_seededOpen G).preimage continuous_subtype_val

theorem Icc_subset_seededSet : Icc 0 (1 / 100) ⊆ seededSet G := fun _ hβ =>
  ⟨hβ.1, 512, by norm_num,
    ((le_abs_self _).trans (Dob.Seed.seed0_strong hβ.1 hβ.2)).trans_lt (by norm_num)⟩

/-- **Self-extension**: whenever T1 holds up to `β₁ ≥ 0`, it holds strictly beyond `β₁`. -/
theorem SeedUpTo.extend {β₁ : ℝ} (h0 : 0 ≤ β₁) (h : SeedUpTo G β₁) :
    ∃ ε > 0, SeedUpTo G (β₁ + ε) := by
  have hm : β₁ ∈ seededOpen G := ((mem_seededSet_iff G).2 ⟨h0, h β₁ h0 le_rfl⟩).2
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_seededOpen G) β₁ hm
  refine ⟨r / 2, by positivity, fun β hβ hβ1 => ?_⟩
  rcases le_total β β₁ with hle | hle
  · exact h β hβ hle
  · refine ((mem_seededSet_iff G).1 ⟨hβ, hb ?_⟩).2
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- Explicit self-extension: one seed at `(β, L)` covers `[β, β + 10⁻¹⁵ L⁻⁴]`. -/
theorem seedAt_extend {β β' : ℝ} (hβ : 0 ≤ β) (hle : β ≤ β') {L : ℕ} (h : SeedAt G β L)
    (hd : 10 ^ 15 * (β' - β) * (L : ℝ) ^ 4 ≤ 1) : SeedAt G β' (400 * L) := by
  refine ⟨by have := h.1; omega, ?_⟩
  have h1 := (abs_le.1 (abs_defect_sub_le G (400 * L) hle)).2
  have h2 := defect_upgrade G hβ h
  push_cast at h1
  nlinarith

/-- `T1` below `1/18` for every gauge group: `Dob.Seed.seed0_bound` with `L → ∞`. -/
theorem Ico_subset_seededSet : Ico 0 (1 / 18) ⊆ seededSet G := by
  rintro β ⟨h0, h1⟩
  -- a rate `s > 1` with `18 β s < 1`
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, 1 < s ∧ 18 * β * s < 1 := by
    refine ⟨2 / (1 + 18 * β), ?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
  have hs0 : 0 < s := by linarith
  -- the bound at `L = 2R + 1` tends to `0`
  have hlim : Tendsto (fun R : ℕ => (6 * 2 ^ 4 * 3 ^ 4 * 8 * s * β) * ((R : ℝ) ^ 4 * s⁻¹ ^ R))
      atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := s⁻¹)
      (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hs1)).const_mul
        (6 * 2 ^ 4 * 3 ^ 4 * 8 * s * β)
    simpa using this
  obtain ⟨R, hR, hR2⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.058))).and
    (eventually_ge_atTop 128)).exists
  refine ⟨h0, 2 * R + 1, by omega, lt_of_le_of_lt ?_ hR⟩
  have hb := Dob.Seed.seed0_bound (G := G) (L := 2 * R + 1) (R := R) h0 hs1.le hs (by omega) le_rfl
  refine ((le_abs_self _).trans hb).trans ?_
  have e : s⁻¹ ^ (R - 1) = s * s⁻¹ ^ R := by
    obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hL : (2 * ((2 * R + 1 : ℕ) : ℝ)) ^ 4 ≤ 2 ^ 4 * 3 ^ 4 * (R : ℝ) ^ 4 := by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    calc (2 * ((2 * R + 1 : ℕ) : ℝ)) ^ 4 ≤ (2 * (3 * (R : ℝ))) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          push_cast; linarith
      _ = _ := by ring
  rw [e]
  have hp : 0 ≤ 6 * (8 * (s * s⁻¹ ^ R)) * β := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hL hp]

/-- **T1 strictly beyond `1/100`**, explicitly: every `β₁ < 1/18`, every gauge group. -/
theorem seedUpTo_of_lt {β₁ : ℝ} (h : β₁ < 1 / 18) : SeedUpTo G β₁ := fun _ h0 h1 =>
  ((mem_seededSet_iff G).1 (Ico_subset_seededSet G ⟨h0, h1.trans_lt h⟩)).2

/-- The explicit value `ε = 1/25`: `1/100 + 1/25 = 1/20`. -/
theorem seedUpTo_explicit : SeedUpTo G (1 / 100 + 1 / 25) := seedUpTo_of_lt G (by norm_num)

end YangMills.TrackB
