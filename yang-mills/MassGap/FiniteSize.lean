import MassGap.FiniteLocal

/-! # The numbers of the finite criterion

`R` is the radius of the blocks in cells and `δ` the margin of the contraction. Everything else is explicit.

* `cells R δ`: half the number of cells in each direction. It is of order `(2 R + 1) / δ`, up to a logarithm;
* `badBlock R δ`: the permitted probability that a block is exceptional; `badCell R δ`: the same for one cell;
* `localError_cells`: with these numbers `localError` is at most `0.0142`;
* `badBlock_ge`: `badBlock` is at least `4 · 10⁻¹⁵ (δ / boxTime) ^ 5`. The radius enters only through the logarithm `boxTime`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalBox

/-- The length scale. -/
def boxSize (R : ℕ) (δ : ℝ) : ℝ := (2 * R + 1) * (spreadRate R / (2 * R + 1) ^ 4 / δ + 1)

/-- The number of relaxation times. It grows like a logarithm. -/
def boxTime (R : ℕ) (δ : ℝ) : ℝ := 5 * Real.log (boxSize R δ) + 28

/-- Half the number of cells in each direction. -/
def cells (R : ℕ) (δ : ℝ) : ℕ := ⌈boxSize R δ * boxTime R δ⌉₊

/-- The number of steps. -/
def steps (R : ℕ) (δ : ℝ) : ℕ := ⌈(2 * (cells R δ : ℝ)) ^ 4 * boxTime R δ / (δ * (2 * R + 1) ^ 4)⌉₊

/-- The permitted probability that a block has an exceptional boundary. -/
def badBlock (R : ℕ) (δ : ℝ) : ℝ := 0.003 / steps R δ

/-- The permitted probability that a cell is exceptional. -/
def badCell (R : ℕ) (δ : ℝ) : ℝ := badBlock R δ / (2 * R + 3) ^ 4

section
variable (R : ℕ) {δ : ℝ}

theorem boxSize_ge (h0 : 0 < δ) : 2 * (R : ℝ) + 1 ≤ boxSize R δ := by
  unfold boxSize
  refine le_mul_of_one_le_right (by positivity) ?_
  have : 0 ≤ spreadRate R / (2 * (R : ℝ) + 1) ^ 4 / δ := by unfold spreadRate; positivity
  linarith

theorem boxSize_one (h0 : 0 < δ) : 1 ≤ boxSize R δ := by
  have := boxSize_ge R h0; have : (0 : ℝ) ≤ R := Nat.cast_nonneg _; linarith

theorem boxTime_ge (h0 : 0 < δ) : 28 ≤ boxTime R δ := by
  have := Real.log_nonneg (boxSize_one R h0); unfold boxTime; linarith

theorem cells_bounds (h0 : 0 < δ) : boxSize R δ * boxTime R δ ≤ cells R δ ∧ (cells R δ : ℝ) ≤ 2 * (boxSize R δ * boxTime R δ) := by
  have A := boxSize_one R h0
  have x := boxTime_ge R h0
  have : 1 ≤ boxSize R δ * boxTime R δ := by nlinarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (show 0 ≤ boxSize R δ * boxTime R δ by linarith)
  unfold cells; linarith

theorem cells_large (h0 : 0 < δ) : 2 * R + 1 ≤ cells R δ := by
  have h := (cells_bounds R h0).1
  have A := boxSize_ge R h0
  have A1 := boxSize_one R h0
  have x := boxTime_ge R h0
  have : ((2 * R + 1 : ℕ) : ℝ) ≤ cells R δ := by push_cast; nlinarith
  exact_mod_cast this

theorem steps_bounds (h0 : 0 < δ) : (2 * (cells R δ : ℝ)) ^ 4 * boxTime R δ / (δ * (2 * R + 1) ^ 4) ≤ steps R δ ∧
    (steps R δ : ℝ) ≤ (2 * (cells R δ : ℝ)) ^ 4 * boxTime R δ / (δ * (2 * R + 1) ^ 4) + 1 := by
  have x := boxTime_ge R h0
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

theorem steps_pos (h0 : 0 < δ) : (0 : ℝ) < steps R δ := by
  have x := boxTime_ge R h0
  have s : (0 : ℝ) < cells R δ := by exact_mod_cast (Nat.succ_pos _).trans_le (cells_large R h0)
  exact lt_of_lt_of_le (by positivity) (steps_bounds R h0).1

theorem exp_small : Real.exp (-28) ≤ 1 / 1400000000000 := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h : (2.718 : ℝ) ^ 28 ≤ Real.exp 1 ^ 28 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

/-- **With these numbers the error is small enough for the box test.** -/
theorem localError_cells (h0 : 0 < δ) (h1 : δ ≤ 1) {q : ℝ} (hq : q ≤ badBlock R δ) : localError (cells R δ) R δ q (steps R δ) ≤ 0.0142 := by
  set A := boxSize R δ with hA
  set x := boxTime R δ with hx
  set s : ℝ := (cells R δ : ℝ) with hs
  set k : ℝ := (steps R δ : ℝ) with hk
  set b : ℝ := (2 * (R : ℝ) + 1) ^ 4 with hb
  have A1 : 1 ≤ A := boxSize_one R h0
  have x1 : 28 ≤ x := boxTime_ge R h0
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have b1 : 1 ≤ b := one_le_pow₀ (by linarith)
  obtain ⟨s1, s2⟩ := cells_bounds R h0
  obtain ⟨k1, k2⟩ := steps_bounds R h0
  rw [← hA, ← hx, ← hs] at s1 s2
  rw [← hs, ← hx, ← hk, ← hb] at k1 k2
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) s1
  have k0 : 0 < k := steps_pos R h0
  set n : ℝ := (2 * s) ^ 4 with hn
  have n0 : 0 < n := by positivity
  set ℓ : ℝ := spreadRate R / b with hℓ
  have ℓ0 : 0 < ℓ := by rw [hℓ]; unfold spreadRate; positivity
  have L : spreadRate R = b * ℓ := by rw [hℓ]; field_simp
  have W0 : (0 : ℝ) < 2 * R + 1 := by positivity
  -- the time
  have t1 : x / (δ * b) ≤ k / n := by
    rw [le_div_iff₀ n0]; refine le_trans (le_of_eq ?_) k1; ring
  have t2 : k / n ≤ x / (δ * b) + 1 / n := by
    rw [div_le_iff₀ n0]; refine k2.trans (le_of_eq ?_); field_simp
  -- the size
  have e1 : A = (2 * R + 1) * (ℓ / δ + 1) := rfl
  have w1 : (ℓ / δ + 1) * x ≤ s / (2 * R + 1) := by
    rw [le_div_iff₀ W0]; refine le_trans (le_of_eq ?_) s1; rw [e1]; ring
  have u1 : b * ℓ / n ≤ 1 := by
    rw [div_le_one n0]
    have a1 : (2 * R + 1) * ℓ ≤ A := by
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ W0.le
      have : ℓ ≤ ℓ / δ := by rw [le_div_iff₀ h0]; exact mul_le_of_le_one_right ℓ0.le h1
      linarith
    have ℓ1 : 1 ≤ ℓ := by
      rw [hℓ, one_le_div (by positivity), hb, spreadRate]
      exact (pow_le_pow_left₀ W0.le (by linarith) 4).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
    have a2 : A ≤ 2 * s := by nlinarith
    calc b * ℓ ≤ b * ℓ ^ 4 := mul_le_mul_of_nonneg_left (le_self_pow₀ ℓ1 (by norm_num)) (by positivity)
      _ = ((2 * R + 1) * ℓ) ^ 4 := by rw [hb]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (a1.trans a2) 4
  have g1 : spreadRate R * (k / n) + 1 / 2 - s / (2 * R + 1) ≤ -x + 3 / 2 := by
    have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ b * ℓ by positivity)
    have r : b * ℓ * (x / (δ * b) + 1 / n) = ℓ / δ * x + b * ℓ / n := by field_simp
    rw [L]
    linarith
  have g2 : -(δ * b * (k / n)) ≤ -x := by
    have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ δ * b by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  -- the exponential
  have ex : Real.exp (-x) = Real.exp (-28) / A ^ 5 := by
    rw [hx, boxTime, neg_add, Real.exp_add, Real.exp_neg, mul_comm 5, Real.exp_mul, Real.exp_log (by linarith)]
    norm_num
    ring
  have xA : x ^ 4 ≤ 28 ^ 4 * A := by
    set a := Real.exp (Real.log A / 4) with ha
    have a4 : a ^ 4 = A := by
      rw [ha, ← Real.exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (by linarith)]
    have l0 := Real.log_nonneg A1
    have a0 : Real.log A / 4 + 1 ≤ a := Real.add_one_le_exp _
    have : x ≤ 28 * a := by rw [hx, boxTime, ← hA]; linarith
    calc x ^ 4 ≤ (28 * a) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
      _ = _ := by rw [mul_pow, a4]
  have nA : n ≤ 256 * 28 ^ 4 * A ^ 5 := by
    calc n ≤ (4 * (A * x)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 256 * A ^ 4 * x ^ 4 := by ring
      _ ≤ 256 * A ^ 4 * (28 ^ 4 * A) := mul_le_mul_of_nonneg_left xA (by positivity)
      _ = _ := by ring
  have ne : n * Real.exp (-x) ≤ 0.000113 := by
    rw [ex]
    calc n * (Real.exp (-28) / A ^ 5) ≤ 256 * 28 ^ 4 * A ^ 5 * (1 / 1400000000000 / A ^ 5) :=
          mul_le_mul nA (div_le_div_of_nonneg_right exp_small (by positivity)) (by positivity) (by positivity)
      _ = 256 * 28 ^ 4 / 1400000000000 := by field_simp
      _ ≤ _ := by norm_num
  have h1' : Real.exp (spreadRate R * (k / n) + 1 / 2 - s / (2 * R + 1)) ≤ 7.39 * Real.exp (-x) := by
    refine (Real.exp_le_exp.2 g1).trans ?_
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have e2 : Real.exp (3 / 2) ≤ Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h2 := Real.exp_le_exp.2 g2
  have h3 : 4 * k * q ≤ 0.012 := by
    have := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * k by positivity)
    refine this.trans (le_of_eq ?_)
    unfold badBlock
    rw [← hk]; field_simp; norm_num
  unfold localError
  rw [← hs, ← hk, ← hb, ← hn]
  have p1 := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2 * n by positivity)
  have p2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * n by positivity)
  linarith

/-- **The size of the permitted probability.** The radius enters only through the logarithm `boxTime`. -/
theorem badBlock_ge (h0 : 0 < δ) (h1 : δ ≤ 1) : 4 / 10 ^ 15 * (δ / boxTime R δ) ^ 5 ≤ badBlock R δ := by
  have x1 : 28 ≤ boxTime R δ := boxTime_ge R h0
  have A1 := boxSize_ge R h0
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have s2 := (cells_bounds R h0).2
  have k2 := (steps_bounds R h0).2
  have k0 := steps_pos R h0
  set A := boxSize R δ with hA
  set x := boxTime R δ with hx
  set s : ℝ := (cells R δ : ℝ) with hs
  set k : ℝ := (steps R δ : ℝ) with hk
  set b : ℝ := (2 * (R : ℝ) + 1) ^ 4 with hb
  have b0 : 0 < b := by positivity
  have A0 : 0 < A := by linarith
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have Av : A * δ ≤ (2 * R + 1) * 221.2 := by
    have e : A = (2 * R + 1) * (spreadRate R / b / δ + 1) := rfl
    have l : spreadRate R / b ≤ 220.2 := by
      rw [div_le_iff₀ b0]
      have : (4 * (R : ℝ) + 3) ^ 4 ≤ 81 * b := by
        calc (4 * (R : ℝ) + 3) ^ 4 ≤ (3 * (2 * R + 1)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = _ := by rw [hb]; ring
      unfold spreadRate
      calc _ ≤ 81 * b * 2.7183 := mul_le_mul this (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    have e2 : A * δ = (2 * R + 1) * (spreadRate R / b + δ) := by rw [e]; field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have bA : b ≤ A ^ 4 := pow_le_pow_left₀ (by linarith) A1 4
  have k3 : k ≤ 257 * A ^ 4 * x ^ 5 / (δ * b) := by
    have c1 : (2 * s) ^ 4 ≤ 256 * (A * x) ^ 4 := by
      calc (2 * s) ^ 4 ≤ (4 * (A * x)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = _ := by ring
    have c2 : δ * b ≤ A ^ 4 * x ^ 5 := by
      have : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ (by linarith)
      calc δ * b ≤ 1 * A ^ 4 := mul_le_mul h1 bA b0.le zero_le_one
        _ ≤ A ^ 4 * x ^ 5 := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) this
    refine k2.trans ?_
    rw [div_add_one (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ x by linarith)
    have e : 256 * (A * x) ^ 4 * x = 256 * A ^ 4 * x ^ 5 := by ring
    linarith
  have k4 : k * δ ^ 5 ≤ 640000000000 * x ^ 5 := by
    have a4 : A ^ 4 * δ ^ 4 ≤ 2400000000 * b := by
      calc A ^ 4 * δ ^ 4 = (A * δ) ^ 4 := by ring
        _ ≤ ((2 * (R : ℝ) + 1) * 221.2) ^ 4 := pow_le_pow_left₀ (by positivity) Av 4
        _ = 221.2 ^ 4 * b := by rw [hb]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) b0.le
    have a5 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ δ ^ 5 by positivity)
    have e : 257 * A ^ 4 * x ^ 5 / (δ * b) * δ ^ 5 = 257 * x ^ 5 / b * (A ^ 4 * δ ^ 4) := by field_simp
    have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 257 * x ^ 5 / b by positivity)
    have e2 : 257 * x ^ 5 / b * (2400000000 * b) = 616800000000 * x ^ 5 := by field_simp; norm_num
    have z : 0 ≤ x ^ 5 := by positivity
    rw [e] at a5; rw [e2] at a6
    linarith
  unfold badBlock
  rw [← hk, le_div_iff₀ k0, div_pow]
  have e : 4 / 10 ^ 15 * (δ ^ 5 / x ^ 5) * k = 4 / 10 ^ 15 * (k * δ ^ 5) / x ^ 5 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have z : 0 ≤ x ^ 5 := by positivity
  linarith

theorem badBlock_pos (h0 : 0 < δ) : 0 < badBlock R δ := div_pos (by norm_num) (steps_pos R h0)

end
end YangMills.LocalBox

#print axioms YangMills.LocalBox.localError_cells
#print axioms YangMills.LocalBox.badBlock_ge
