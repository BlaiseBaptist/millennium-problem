import YangMills.TrackE.LowerZ
import YangMills.TrackE.SU2Geometry

/-!
# Track E: the SU(2) defect at fixed `L` grows at least like `(1/2) log β`

* `su2_defect_log_lower`: for `L ≥ 2` there are `C`, `β₀` with
  `(1/2) log β - C ≤ defect su2 β L` for all `β ≥ β₀`.
* `su2_no_bounded_seed`: for every `M`, at all large `β` no `L ≤ M` is a seed for SU(2).

This does **not** refute `SU2AllCouplings`: it says that a seed scale must tend to infinity
with `β`, with no rate.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5

/-- `c β^{-3/2} ≤ m (1/√β)` for SU(2), in logarithmic form. -/
theorem su2_log_m_lower : ∃ c : ℝ, ∀ β : ℝ, 1 ≤ β →
    0 < m UGroup.su2 (1 / √β) ∧ -(3 / 2) * Real.log β - c ≤ Real.log (m UGroup.su2 (1 / √β)) := by
  have hπ := Real.pi_gt_three
  refine ⟨3 * Real.log (32 * Real.pi), fun β hβ => ?_⟩
  have hs1 : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  set y := 16 * Real.pi * √β with hy
  have hy1 : 1 ≤ y := by nlinarith
  set n := ⌈y⌉₊ with hn
  have hn0 : 0 < n := Nat.ceil_pos.2 (by linarith)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hn1 : y ≤ n := Nat.le_ceil y
  have hn2 : (n : ℝ) ≤ 2 * y := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ y); linarith
  have h1 : 16 * Real.pi / n ≤ 1 / √β := by
    rw [div_le_div_iff₀ hn' (by linarith)]; linarith
  have h2 : 1 / (2 * y) ^ 3 ≤ m UGroup.su2 (1 / √β) :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn'.le hn2 3)).trans
      ((su2_m_lower hn0).trans (m_mono h1))
  have h3 : 0 < 1 / (2 * y) ^ 3 := by positivity
  refine ⟨h3.trans_le h2, le_trans (le_of_eq ?_) (Real.log_le_log h3 h2)⟩
  rw [one_div, Real.log_inv, Real.log_pow, hy,
    show 2 * (16 * Real.pi * √β) = 32 * Real.pi * √β by ring,
    Real.log_mul (x := 32 * Real.pi) (by positivity) (by positivity), Real.log_sqrt (by linarith)]
  push_cast; ring

/-- **Logarithmic growth of the SU(2) defect at fixed `L`.** -/
theorem su2_defect_log_lower {L : ℕ} (hL : 2 ≤ L) :
    ∃ C β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β, β₀ ≤ β → 1 / 2 * Real.log β - C ≤ defect UGroup.su2 β L := by
  haveI : NeZero L := ⟨by omega⟩
  let N : Fin 4 → ℕ := ![L, 2 * L, 2 * L, 2 * L]
  haveI : ∀ μ, NeZero (N μ) := fun μ => by fin_cases μ <;> exact ⟨by simp [N]; omega⟩
  have hNle : ∀ μ, (N μ : ℝ) ≤ 2 * L := fun μ => by
    have : N μ ≤ 2 * L := by fin_cases μ <;> simp [N]; omega
    exact_mod_cast this
  set X := Fintype.card (QTorus N) with hX
  have hX1 : 1 ≤ X := Fintype.card_pos
  have hXL : X = L * (2 * L) ^ 3 := by
    rw [hX]; simp only [Fintype.card_pi, ZMod.card, Fin.prod_univ_four, N]; simp; ring
  obtain ⟨c, hc⟩ := su2_log_m_lower
  obtain ⟨C₁, hC₁, hJ⟩ := singleLink_le (G := UGroup.su2)
  obtain ⟨K, hK1, hK⟩ := m_doubling (G := UGroup.su2)
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ((∑ μ, N μ : ℕ) : ℝ) (by norm_num : (1 : ℝ) < 2)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  refine ⟨4 * Real.log (4 * L) + 24 * X + (X - 1) * Real.log (K ^ a) + 3 * X * Real.log C₁ + c,
    max 1 ((2 * L) ^ 2), le_max_left _ _, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hsL : 2 * L ≤ √β := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hβ)
  have hs0 : 0 < √β := by linarith
  set r := 1 / √β with hr
  have hr0 : 0 < r := by positivity
  have hrβ : β * r ^ 2 = 1 := by rw [hr, div_pow, one_pow, Real.sq_sqrt hβ0.le]; field_simp
  obtain ⟨hm0, hmlog⟩ := hc β hβ1
  -- number of division points
  set w := √β / (2 * L) with hw
  have hw1 : 1 ≤ w := (one_le_div (by positivity)).2 hsL
  set M := ⌊w⌋₊ with hM
  have hMle : (M : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hw1)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMge : √β / (4 * L) ≤ M := by
    have h1 := Nat.lt_floor_add_one w
    have h2 : √β / (4 * L) = w / 2 := by rw [hw]; field_simp; norm_num
    rw [h2]; linarith
  have hMr : M * (2 * L * r) ≤ 1 := by
    calc M * (2 * L * r) ≤ w * (2 * L * r) := mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = 1 := by rw [hw, hr]; field_simp
  have hsep : ∀ (μ : Fin 4) (i j : Fin M), i ≠ j →
      2 * (N μ * r) < dG (diagT ((i : ℕ) / M)) (diagT ((j : ℕ) / M)) := fun μ i j hij => by
    refine lt_of_lt_of_le ?_ (diagT_sep i j hij)
    rw [lt_div_iff₀ (by linarith)]
    have h1 : (N μ : ℝ) * r ≤ 2 * L * r := mul_le_mul_of_nonneg_right (hNle μ) hr0.le
    nlinarith
  have hlow := partition_lower (N := N) diagT_add hr0.le hβ0.le hsep
  rw [← hX] at hlow
  -- the large ball
  have hbig : m UGroup.su2 ((∑ μ, N μ : ℕ) * r) ≤ K ^ a * m UGroup.su2 r :=
    (m_mono (mul_le_mul_of_nonneg_right ha.le hr0.le)).trans
      (m_pow_doubling hK (by linarith) a hr0)
  have hKa : 0 < K ^ a := by positivity
  have hZ : 0 < partitionG UGroup.su2 (Site := QTorus N) β := partition_pos hβ0.le
  have hexp : β * (6 * X * ((4 * r) ^ 2 / (2 * (2 : ℕ)))) = 24 * X := by
    push_cast
    linear_combination (24 * (X : ℝ)) * hrβ
  rw [hexp] at hlow
  have hlow2 := hlow.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (m_nonneg _) hbig (X - 1)) hZ.le)
  have hM0 : (0 : ℝ) < M := by linarith
  have hl := Real.log_le_log (by positivity) hlow2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hl
  have hMl := Real.log_le_log (by positivity) hMge
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hβ0.le] at hMl
  have hJl := Real.log_le_log singleLink_pos (hJ β hβ0)
  rw [Real.log_mul hC₁.ne' hm0.ne'] at hJl
  have hJX := mul_le_mul_of_nonneg_left hJl (by positivity : (0 : ℝ) ≤ 3 * X)
  have hd := defect_ge (G := UGroup.su2) hβ0.le hL
  rw [← hXL, show (![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) = N from rfl, Zq_eq] at hd
  have hXc : ((X - 1 : ℕ) : ℝ) = X - 1 := by rw [Nat.cast_sub hX1]; simp
  rw [hXc] at hl
  push_cast at hl
  nlinarith [hl, hMl, hJX, hd, hmlog]

/-- The SU(2) defect at fixed `L ≥ 2` tends to infinity as `β → ∞`. -/
theorem tendsto_defect_su2 {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun β => defect UGroup.su2 β L) atTop atTop := by
  obtain ⟨C, β₀, -, h⟩ := su2_defect_log_lower hL
  refine tendsto_atTop_mono' _ (eventually_atTop.2 ⟨β₀, h⟩) ?_
  exact tendsto_atTop_add_const_right _ (-C)
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- **No bounded set of scales gives the SU(2) seed at all couplings.**
(This does not refute `SU2AllCouplings`.) -/
theorem su2_no_bounded_seed (M : ℕ) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ∀ L ≤ M, ¬ SeedAt UGroup.su2 β L := by
  have h : ∀ᶠ β in atTop, ∀ L ∈ Finset.range (M + 1), ¬ SeedAt UGroup.su2 β L := by
    refine (Finset.eventually_all _).2 fun L _ => ?_
    rcases Nat.lt_or_ge L 256 with h | h
    · exact Eventually.of_forall fun β hs => by have := hs.1; omega
    · filter_upwards [(tendsto_defect_su2 (by omega : 2 ≤ L)).eventually_gt_atTop 0.058]
        with β hβ hs
      exact absurd hs.2 (not_le.2 hβ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  exact ⟨max b 0, le_max_right _ _, fun β hβ L hL =>
    hb β ((le_max_left _ _).trans hβ) L (Finset.mem_range.2 (by omega))⟩

#print axioms su2_defect_log_lower
#print axioms tendsto_defect_su2
#print axioms su2_no_bounded_seed

end YangMills.TrackE
