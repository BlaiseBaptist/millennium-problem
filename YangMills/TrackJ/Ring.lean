import YangMills.TrackJ.TwoLevel

/-!
# Track J: a `WilsonLike` family seeded at every `β` but far too late (violates T3)

`Z = ((1+q)/2)^V + ((1-q)/2)^V`, `q = exp (-12 β)`: the one-dimensional Ising model on a closed
ring of `V = abcd` spins, with energy `12` per broken bond. The level ratio is `tanh (6β) < 1`, so
the seed holds at every `β` once `8 L⁴ ≫ e^{12β}`, and not before. That forces `L ≳ e^{3β}`, while
`twoLoopLength β ≤ e^{(3π²/11) β}` with `3π²/11 ≈ 2.69 < 3`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace YangMills.TrackJ.Ring

/-- `f^V + g^V` as a polynomial in `q`. -/
def ZP (V : ℕ) : ℝ[X] := C ((1 / 2) ^ V) * ((1 + X) ^ V + (1 - X) ^ V)

theorem abs_coeff_le (V : ℕ) :
    ∀ n, |((1 - X : ℝ[X]) ^ V).coeff n| ≤ ((1 + X : ℝ[X]) ^ V).coeff n := by
  induction V with
  | zero => intro n; simp only [pow_zero, coeff_one]; split_ifs <;> simp
  | succ V ih =>
    intro n
    rw [pow_succ', pow_succ', sub_mul, add_mul, one_mul, one_mul, coeff_sub, coeff_add]
    cases n with
    | zero => simpa using ih 0
    | succ n =>
      rw [coeff_X_mul, coeff_X_mul]
      exact (abs_sub _ _).trans (add_le_add (ih _) (ih _))

theorem ZP_coeff_nonneg (V n : ℕ) : 0 ≤ (ZP V).coeff n := by
  unfold ZP
  rw [coeff_C_mul, coeff_add]
  have := (abs_le.1 (abs_coeff_le V n)).1
  exact mul_nonneg (by positivity) (by linarith)

theorem ZP_eval (V : ℕ) (q : ℝ) : (ZP V).eval q = ((1 + q) / 2) ^ V + ((1 - q) / 2) ^ V := by
  unfold ZP
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  rw [mul_add, ← mul_pow, ← mul_pow]
  congr 2 <;> ring

theorem ZP_natDegree (V : ℕ) : (ZP V).natDegree ≤ V := by
  have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  unfold ZP
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · exact (natDegree_pow_le_of_le V h1).trans (by omega)
  · exact (natDegree_pow_le_of_le V h2).trans (by omega)

/-- `q = exp (-12 β)`. -/
def q (β : ℝ) : ℝ := Real.exp (-(12 * β))

theorem q_pos (β : ℝ) : 0 < q β := Real.exp_pos _
theorem q_le_one {β : ℝ} (hβ : 0 ≤ β) : q β ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- The Ising ring. -/
def fam : Family := twoLevel (fun β => (1 + q β) / 2) (fun β => (1 - q β) / 2)

theorem f_pos (β : ℝ) : 0 < (1 + q β) / 2 := by have := q_pos β; linarith
theorem g_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ (1 - q β) / 2 := by have := q_le_one hβ; linarith

theorem ratio_eq (β : ℝ) : (1 - q β) / 2 / ((1 + q β) / 2) = (1 - q β) / (1 + q β) := by
  have := q_pos β
  field_simp

theorem fam_wilsonLike : WilsonLike fam where
  symSpec β hβ := twoLevel_symSpec (f_pos β) (g_nonneg hβ)
  laplace a b c d := by
    by_cases hV : a * b * c * d = 0
    · refine isLaplace_of_poly (σ := 12) 1 0 (by norm_num) ?_ (by simp) (by simp) (by simp [hV])
        fun β => ?_
      · intro n; rw [coeff_one]; split_ifs <;> norm_num
      · simp [fam, twoLevel, hV]
    · refine isLaplace_of_poly (σ := 12) (ZP (a * b * c * d)) (a * b * c * d) (by norm_num)
        (ZP_coeff_nonneg _) ?_ (ZP_natDegree _) le_rfl fun β => ?_
      · rw [ZP_eval]; norm_num [hV]
      · rw [ZP_eval, fam, twoLevel, if_neg hV, q]
  strong := twoLevel_strong (fun β _ => f_pos β) (fun β hβ => g_nonneg hβ) fun β hβ => by
    have h1 := Real.add_one_le_exp (-(12 * β))
    have h0 := q_pos β
    rw [ratio_eq, div_le_iff₀ (by linarith)]
    have : 1 - q β ≤ 12 * β := by unfold q; linarith
    nlinarith

/-- The ring is seeded at every coupling. -/
theorem fam_allCouplings : AllCouplingsOf fam := by
  intro β hβ
  have h0 := q_pos β
  have hf := f_pos β
  have hg := g_nonneg hβ
  have hr0 := div_nonneg hg hf.le
  have hr1 : (1 - q β) / 2 / ((1 + q β) / 2) < 1 := by
    rw [ratio_eq, div_lt_one (by linarith)]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 0.029 by norm_num) hr1
  refine ⟨max 256 n, le_max_left _ _, ?_⟩
  have hpos : 0 < max 256 n := by omega
  refine (defectOf_twoLevel_le (f := fun β => (1 + q β) / 2) (g := fun β => (1 - q β) / 2)
    hf hg hpos).trans ?_
  have hle : n ≤ 8 * max 256 n ^ 4 := by
    have : max 256 n ≤ max 256 n ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have := (pow_le_pow_of_le_one hr0 hr1.le hle).trans hn.le
  norm_num at this ⊢; linarith

/-- A seed at `L` forces `e^{12β} ≤ 32 L⁴`. -/
theorem seed_length {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (h : SeedAtOf fam β L) :
    Real.exp (12 * β) ≤ 32 * (L : ℝ) ^ 4 := by
  obtain ⟨hL, hD⟩ := h
  have hβ0 : 0 ≤ β := by linarith
  have hq0 := q_pos β
  have hq : q β ≤ 1 / 4 := by
    have h1 : q β ≤ Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_neg_one_lt_d9
    have h3 := Real.exp_pos (-1 : ℝ)
    nlinarith
  set V := 8 * L ^ 4 with hV
  set y := (1 - q β) / (1 + q β) with hy
  have hy0 : 0 < y := div_pos (by linarith) (by linarith)
  have key := defectOf_twoLevel (f := fun β => (1 + q β) / 2) (g := fun β => (1 - q β) / 2)
    (β := β) (f_pos β) (g_nonneg hβ0) (by omega : 0 < L)
  simp only [ratio_eq] at key
  rw [fam, key, ← hV, ← hy] at hD
  set x := y ^ V
  have hx0 : 0 < x := pow_pos hy0 V
  -- the defect bound makes `x` small
  have hx : x < 1 / 2 := by
    by_contra hc
    have hc := not_lt.1 hc
    have hx1 : x ≤ 1 := pow_le_one₀ hy0.le (by rw [hy, div_le_one (by linarith)]; linarith)
    have e : 2 * Real.log (1 + x) - Real.log (1 + x ^ 2) =
        -Real.log ((1 + x ^ 2) / (1 + x) ^ 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + x ^ 2) / (1 + x) ^ 2 by positivity)
    have h2 : (1 + x ^ 2) / (1 + x) ^ 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [e] at hD
    norm_num at hD; linarith
  -- but `x ≥ 1 - V (1 - y) ≥ 1 - 2 q V` (Bernoulli)
  have hb : 1 - V * (2 * q β) ≤ x := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ y - 1 by linarith) V
    have h2 : 1 - y ≤ 2 * q β := by
      rw [hy, one_sub_div (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    have h3 : (V : ℝ) * (1 - y) ≤ V * (2 * q β) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    rw [add_sub_cancel] at h1
    linarith
  have h4 : 1 ≤ 32 * (L : ℝ) ^ 4 * q β := by
    have : (V : ℝ) = 8 * (L : ℝ) ^ 4 := by rw [hV]; push_cast; ring
    rw [this] at hb; linarith
  calc Real.exp (12 * β) = 1 * Real.exp (12 * β) := (one_mul _).symm
    _ ≤ 32 * (L : ℝ) ^ 4 * q β * Real.exp (12 * β) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 32 * (L : ℝ) ^ 4 := by
        rw [mul_assoc, q, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem twoLoopLength_le {β : ℝ} (hβ : 1 ≤ β) : twoLoopLength β ≤ Real.exp (2.75 * β) := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  unfold twoLoopLength
  have h1 : (6 * Real.pi ^ 2 * β / 11) ^ (-(51 / 121 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
      (by norm_num)
  have h2 : Real.exp (3 * Real.pi ^ 2 * β / 11) ≤ Real.exp (2.75 * β) := by
    refine Real.exp_le_exp.2 ?_
    have : 3 * Real.pi ^ 2 / 11 ≤ 2.75 := by norm_num at hpi' ⊢; nlinarith
    calc 3 * Real.pi ^ 2 * β / 11 = 3 * Real.pi ^ 2 / 11 * β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  calc _ ≤ 1 * Real.exp (3 * Real.pi ^ 2 * β / 11) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact h2

/-- For every `K`, beyond some `β₁` every seeded scale exceeds `K · twoLoopLength β`. -/
theorem fam_late (K : ℝ) : ∃ β₁ : ℝ, ∀ β, β₁ ≤ β → ∀ L : ℕ, SeedAtOf fam β L →
    K * twoLoopLength β < L := by
  refine ⟨max 1 (32 * (|K| + 1) ^ 4), fun β hβ L hL => ?_⟩
  have h1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have h2 : 32 * (|K| + 1) ^ 4 ≤ β := (le_max_right _ _).trans hβ
  have hs := seed_length h1 hL
  have hT0 : 0 ≤ twoLoopLength β := by
    unfold twoLoopLength
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  by_contra hc
  have hc := not_lt.1 hc
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h3 : (L : ℝ) ≤ (|K| + 1) * Real.exp (2.75 * β) :=
    hc.trans (mul_le_mul (by linarith [le_abs_self K]) (twoLoopLength_le h1) hT0 hK.le)
  have h4 : (L : ℝ) ^ 4 ≤ (|K| + 1) ^ 4 * Real.exp (11 * β) := by
    calc (L : ℝ) ^ 4 ≤ ((|K| + 1) * Real.exp (2.75 * β)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h3 4
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h5 : Real.exp (12 * β) = Real.exp β * Real.exp (11 * β) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 := Real.add_one_le_exp β
  have h7 := Real.exp_pos (11 * β)
  have h8 : Real.exp β * Real.exp (11 * β) ≤ β * Real.exp (11 * β) := by
    calc _ ≤ 32 * ((|K| + 1) ^ 4 * Real.exp (11 * β)) := by rw [← h5]; linarith
      _ = 32 * (|K| + 1) ^ 4 * Real.exp (11 * β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h7.le
  have := le_of_mul_le_mul_right h8 h7
  linarith

/-- The ring violates the abstract form of T3. -/
theorem fam_not_scaling : ¬ ScalingSeedOf fam := by
  rintro ⟨K, β₀, -, -, h⟩
  obtain ⟨β₁, h₁⟩ := fam_late K
  obtain ⟨L, hL, hle⟩ := h (max β₀ β₁) (le_max_left _ _)
  exact absurd hle (not_le.2 (h₁ _ (le_max_right _ _) L hL))

end YangMills.TrackJ.Ring
