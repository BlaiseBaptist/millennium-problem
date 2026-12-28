import YangMills.TrackBI.LargeField
import YangMills.TrackBI.Tree

/-!
# Track BI, part 9: the large-field estimate without a power of `β` per plaquette

Half of the action is kept as a weight, and the partition functions at `β/2` and `β` are compared with
matching powers of `β` (part 7). For a torus with even sides,
`P_β (∀ p ∈ S, plaqTerm U p ≥ t) ≤ (C β^{24/(N₀N₁)} e^{-β t/2}) ^ |S|`   (`large_field_sharp`).
If `N₀ N₁ ≥ log β` the power of `β` is bounded (`large_field_sharp_large`), so a plaquette with
`plaqTerm ≥ t` costs `e^{-βt/2}` up to a constant, as in the Gaussian theory.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE

noncomputable section

namespace YangMills.TrackBI

/-- The free energies at `β/2` and `β` differ by `O(V)`, up to a boundary term. -/
theorem su2_half_coupling : ∃ c : ℝ, 0 ≤ c ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)], (∀ μ, 2 ≤ N μ) →
    Real.log (partitionG UGroup.su2 (Site := QTorus N) ((1 - 1 / 2) * β)) -
      Real.log (partitionG UGroup.su2 (Site := QTorus N) β) ≤
        c * Fintype.card (QTorus N) + 6 * (N 2 * N 3 : ℕ) * Real.log β := by
  obtain ⟨C₁, hC₁, hJ⟩ := singleLink_le (G := UGroup.su2)
  obtain ⟨K, hK1, hK⟩ := m_doubling (G := UGroup.su2)
  obtain ⟨c₀, hc⟩ := su2_log_m_lower
  refine ⟨3 * |Real.log (C₁ * K)| + 24 + 4 * |c₀|, by positivity, fun β hβ N _ hN => ?_⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hh : (0 : ℝ) < (1 - 1 / 2) * β := by linarith
  obtain ⟨hm, hl⟩ := hc β hβ
  set r := 1 / √β with hr
  have hr0 : 0 < r := by positivity
  set ℓ := Real.log (m UGroup.su2 r) with hℓ
  -- the ball for β/2 is inside the doubled ball for β
  have hball : 1 / √((1 - 1 / 2) * β) ≤ 2 * r := by
    rw [hr, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hβ0), one_mul]
    rw [show (2 : ℝ) * √((1 - 1 / 2) * β) = √(4 * ((1 - 1 / 2) * β)) by
      rw [Real.sqrt_mul (x := 4) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hJ2 : singleLink UGroup.su2 ((1 - 1 / 2) * β) ≤ C₁ * K * m UGroup.su2 r := by
    refine (hJ _ hh).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((m_mono hball).trans (hK r hr0)) hC₁.le
  have hJl := Real.log_le_log singleLink_pos hJ2
  rw [Real.log_mul (by positivity) hm.ne'] at hJl
  set V : ℝ := ((Fintype.card (QTorus N) : ℕ) : ℝ) with hV
  set W : ℝ := ((N 2 * N 3 : ℕ) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hWV : W ≤ V := by
    rw [hW, hV, card_site]
    have h1 : 1 ≤ N 0 * N 1 := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
    exact_mod_cast Nat.le_mul_of_pos_left (N 2 * N 3) h1
  have hu := partition_upper (G := UGroup.su2) hN hh.le
  rw [← hV, ← hW] at hu
  have hlo := partition_lower_tree (G := UGroup.su2) (N := N) (r := r) (β := β) hr0.le hβ0.le
  have hlo2 := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, ← hℓ,
    ← hV] at hlo2
  have hpow : ((3 * Fintype.card (QTorus N) + N 2 * N 3 : ℕ) : ℝ) = 3 * V + W := by
    rw [hV, hW]; push_cast; ring
  rw [hpow] at hlo2
  have hrβ : β * r ^ 2 = 1 := by rw [hr, div_pow, one_pow, Real.sq_sqrt hβ0.le]; field_simp
  have e : β * (6 * V * ((4 * r) ^ 2 / (2 * (2 : ℕ)))) = 24 * V := by
    push_cast
    linear_combination (24 * V) * hrβ
  rw [e] at hlo2
  have h1 : (3 * V - 3 * W) * Real.log (singleLink UGroup.su2 ((1 - 1 / 2) * β)) ≤
      (3 * V - 3 * W) * (Real.log (C₁ * K) + ℓ) := mul_le_mul_of_nonneg_left hJl (by linarith)
  have h2 : (3 * V - 3 * W) * Real.log (C₁ * K) ≤ 3 * V * |Real.log (C₁ * K)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h3 : -(4 * W * ℓ) ≤ 6 * W * Real.log β + 4 * V * |c₀| := by
    have a1 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 4 * W)
    have a2 : W * c₀ ≤ V * |c₀| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hW0).trans
        (mul_le_mul_of_nonneg_right hWV (abs_nonneg _))
    linarith
  linarith

/-- **Large-field estimate without a power of `β` per plaquette.** -/
theorem large_field_sharp : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
    (∀ μ, Even (N μ)) → ∀ (S : Finset (Plaquette (QTorus N))) (t : ℝ),
      (ymMeasureG UGroup.su2 (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
        (C * β ^ (24 / (N 0 * N 1 : ℝ)) * Real.exp (-(β * t / 2))) ^ S.card := by
  obtain ⟨c, hc0, hc⟩ := su2_half_coupling
  refine ⟨Real.exp (4 * c), Real.exp_pos _, fun β hβ N _ he S t => ?_⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hN : ∀ μ, 2 ≤ N μ := fun μ => by
    obtain ⟨k, hk⟩ := he μ
    have := NeZero.ne (N μ)
    omega
  refine (large_field_general UGroup.su2 he hβ0.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    S t).trans ?_
  have hX : (0 : ℝ) < Fintype.card (QTorus N) := Nat.cast_pos.2 Fintype.card_pos
  have h01 : (0 : ℝ) < N 0 * N 1 := by
    have := hN 0; have := hN 1
    exact mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  have hW : ((N 2 * N 3 : ℕ) : ℝ) = Fintype.card (QTorus N) / (N 0 * N 1) := by
    rw [card_site, eq_div_iff h01.ne']; push_cast; ring
  have e : (Real.exp (4 * c) * β ^ (24 / (N 0 * N 1 : ℝ)) * Real.exp (-(β * t / 2))) ^ S.card =
      Real.exp (-(1 / 2 * β * t * S.card) + 4 * S.card / Fintype.card (QTorus N) *
        (c * Fintype.card (QTorus N) + 6 * (N 2 * N 3 : ℕ) * Real.log β)) := by
    rw [Real.rpow_def_of_pos hβ0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, hW]
    congr 1
    field_simp
    ring
  rw [e]
  exact Real.exp_le_exp.2 (add_le_add_right
    (mul_le_mul_of_nonneg_left (hc β hβ N hN) (by positivity)) _)

/-- **On a torus with `N₀ N₁ ≥ log β` no power of `β` is left.** -/
theorem large_field_sharp_large : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)], (∀ μ, Even (N μ)) → Real.log β ≤ N 0 * N 1 →
      ∀ (S : Finset (Plaquette (QTorus N))) (t : ℝ),
        (ymMeasureG UGroup.su2 (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
          (C * Real.exp (-(β * t / 2))) ^ S.card := by
  obtain ⟨C, hC, h⟩ := large_field_sharp
  refine ⟨C * Real.exp 24, by positivity, fun β hβ N _ he hlog S t => ?_⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  refine (h β hβ N he S t).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (Real.exp_pos _).le
  have h01 : (0 : ℝ) < N 0 * N 1 := by
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne (N 0)) (NeZero.ne (N 1)))
  rw [Real.rpow_def_of_pos hβ0]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_div_assoc, div_le_iff₀ h01]
  linarith

end YangMills.TrackBI

#print axioms YangMills.TrackBI.large_field_sharp
#print axioms YangMills.TrackBI.large_field_sharp_large
