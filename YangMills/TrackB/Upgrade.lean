import YangMills.Target
import SylInd

/-!
# Track B, part 2: the seed improves itself at larger scales

`symSpec` is adapted from `bridge/Purity/SylWilson.lean` of JoseClaudioSJr/yang-mills-mass-gap-lean
(MIT licence); the abstract purity theorem `Syl.purity_abstract` is vendored from the same place.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap

namespace YangMills.TrackB

variable {d : ℕ} (G : G5A.UGroup d)

/-- The Wilson partition function as a function of four sides. -/
def Zw (β : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => R5.ZqG G β ![a, b, c, d]

theorem Zw_perm (β : ℝ) (N N' : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (h : N' = N ∘ π) :
    R5.ZqG G β N' = R5.ZqG G β N := by
  rw [h, R5.Zq_perm]

theorem symSpec {β : ℝ} (hβ : 0 ≤ β) : Syl.SymSpec (Zw G β) where
  s01 a b c d := (Zw_perm G β _ _ (Equiv.swap 0 1) (by funext μ; fin_cases μ <;> rfl)).symm
  s12 a b c d := (Zw_perm G β _ _ (Equiv.swap 1 2) (by funext μ; fin_cases μ <;> rfl)).symm
  s23 a b c d := (Zw_perm G β _ _ (Equiv.swap 2 3) (by funext μ; fin_cases μ <;> rfl)).symm
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ := R5.eigen_family (G := G) hβ hb hc hd
    exact ⟨ι, μ, j0, h0, hmax, hpos, key⟩

theorem defect_eq (β : ℝ) (L : ℕ) :
    defect G β L = Syl.A4 (Zw G β) L (2 * L) (2 * L) (2 * L) := rfl

/-- One seed gives exponential decay of the defect at all larger scales. -/
theorem defect_decay {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {S : ℕ} (hS : L ≤ S) :
    defect G β S ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) :=
  Syl.purity_abstract (symSpec G hβ) h.1 h.2 S hS

theorem two_exp_neg_four : 2 * Real.exp (-4) < 0.037 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp (-4) * Real.exp 1 ^ 4 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h4 : (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hp := Real.exp_pos (-4)
  nlinarith

/-- A (non-strict) seed at `L` gives a strict one, with room, at `400 L`. -/
theorem defect_upgrade {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) :
    defect G β (400 * L) < 0.037 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by have := h.1; omega : 0 < L)
  refine (defect_decay G hβ h (by omega : L ≤ 400 * L)).trans_lt ?_
  have e : -(((400 * L : ℕ) : ℝ) / (100 * L)) = -4 := by
    push_cast; field_simp; norm_num
  rw [e]
  exact two_exp_neg_four

/-- **Strict and non-strict seeds define the same couplings.** -/
theorem exists_seedAt_iff_lt {β : ℝ} (hβ : 0 ≤ β) :
    (∃ L, SeedAt G β L) ↔ ∃ L, 256 ≤ L ∧ defect G β L < 0.058 := by
  constructor
  · rintro ⟨L, h⟩
    exact ⟨400 * L, by have := h.1; omega, (defect_upgrade G hβ h).trans (by norm_num)⟩
  · rintro ⟨L, hL, h⟩
    exact ⟨L, hL, h.le⟩

end YangMills.TrackB
