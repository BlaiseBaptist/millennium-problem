import Mathlib

/-!
# Track H.4: the split of the defect, as real-number lemmas

`q e ≥ 0` with `Σ q_e = 1`, purities `r e = exp(-D_e) ∈ [0,1]`, and `X = exp(-D) = Σ q_e² r_e`.
`0` is the neutral index, and `p = 1 - q 0` is the electric weight.

The bound `X ≤ q 0` (when `q 0` is the largest weight) selects the right root of
`X ≤ (1-p)² + p²`, and gives `D_0 ≤ D` as long as `D ≤ log (1 + √2)`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackH.Alg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q r : ι → ℝ} {o : ι}

theorem sum_erase (hq1 : ∑ e, q e = 1) : ∑ e ∈ Finset.univ.erase o, q e = 1 - q o := by
  rw [← hq1, ← Finset.add_sum_erase _ q (Finset.mem_univ o)]; ring

omit [DecidableEq ι] in
/-- `q_o² r_o ≤ X`. -/
theorem neutral_le (hr0 : ∀ e, 0 ≤ r e) : q o ^ 2 * r o ≤ ∑ e, q e ^ 2 * r e :=
  Finset.single_le_sum (f := fun e => q e ^ 2 * r e)
    (fun e _ => mul_nonneg (sq_nonneg _) (hr0 e)) (Finset.mem_univ o)

/-- `X ≤ q_o² r_o + (1 - q_o)²`. -/
theorem le_neutral_add (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∑ e, q e = 1) (hr1 : ∀ e, r e ≤ 1) :
    ∑ e, q e ^ 2 * r e ≤ q o ^ 2 * r o + (1 - q o) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), ← sum_erase (o := o) hq1]
  have h1 : ∑ e ∈ Finset.univ.erase o, q e ^ 2 * r e ≤ ∑ e ∈ Finset.univ.erase o, q e ^ 2 :=
    Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (sq_nonneg _) (hr1 e)
  have h2 : ∑ e ∈ Finset.univ.erase o, q e ^ 2 ≤ (∑ e ∈ Finset.univ.erase o, q e) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => hq0 e
  linarith

omit [DecidableEq ι] in
/-- `X ≤ max_e q_e`. -/
theorem le_max_weight (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∑ e, q e = 1) (hr1 : ∀ e, r e ≤ 1)
    (hmax : ∀ e, q e ≤ q o) : ∑ e, q e ^ 2 * r e ≤ q o := by
  calc ∑ e, q e ^ 2 * r e ≤ ∑ e, q o * q e := Finset.sum_le_sum fun e _ => by
        have := mul_le_of_le_one_right (sq_nonneg (q e)) (hr1 e)
        nlinarith [mul_le_mul_of_nonneg_right (hmax e) (hq0 e)]
    _ = q o := by rw [← Finset.mul_sum, hq1, mul_one]

omit [DecidableEq ι] in
/-- **Sufficient side**: `D ≤ D_o - 2 log q_o`. -/
theorem defect_le {D Do : ℝ} (hq : 0 < q o) (hr0 : ∀ e, 0 ≤ r e) (hro : r o = Real.exp (-Do))
    (hD : Real.exp (-D) = ∑ e, q e ^ 2 * r e) : D ≤ Do - 2 * Real.log (q o) := by
  have h := neutral_le (q := q) (o := o) hr0
  rw [← hD, hro] at h
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h2
  push_cast at h2
  linarith

/-- **Necessary side**: `D_o ≤ D` if `exp(-D) ≥ √2 - 1`, i.e. `X² + 2X ≥ 1`. -/
theorem neutral_defect_le {D Do : ℝ} (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∑ e, q e = 1)
    (hr1 : ∀ e, r e ≤ 1) (hmax : ∀ e, q e ≤ q o) (hro : r o = Real.exp (-Do))
    (hD : Real.exp (-D) = ∑ e, q e ^ 2 * r e)
    (hX : 1 ≤ Real.exp (-D) ^ 2 + 2 * Real.exp (-D)) : Do ≤ D := by
  have h1 := le_neutral_add (o := o) hq0 hq1 hr1
  have h2 := le_max_weight hq0 hq1 hr1 hmax
  rw [← hD] at h1 h2
  have hle : q o ≤ 1 := hq1 ▸ Finset.single_le_sum (fun e _ => hq0 e) (Finset.mem_univ o)
  have hx := Real.exp_pos (-D)
  obtain ⟨X, hXD⟩ : ∃ X, X = Real.exp (-D) := ⟨_, rfl⟩
  rw [← hXD] at h1 h2 hx hX
  have hq : 0 < q o := hx.trans_le h2
  have key : X ≤ r o := by
    have h3 : q o ^ 2 * X ≤ q o ^ 2 * r o := by
      have h4 : (1 - q o) * (1 - q o) ≤ (1 - q o) * (X * (1 + q o)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  rw [hXD, hro] at key
  linarith [Real.exp_le_exp.1 key]

/-- **Necessary side**: the electric weight `p = 1 - q_o` satisfies `2 p (1-p) ≤ 1 - exp(-D)`
and `p ≤ 1 - exp(-D)`. -/
theorem electric_le {D : ℝ} (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∑ e, q e = 1) (hr1 : ∀ e, r e ≤ 1)
    (hmax : ∀ e, q e ≤ q o) (hD : Real.exp (-D) = ∑ e, q e ^ 2 * r e) :
    2 * (1 - q o) * q o ≤ 1 - Real.exp (-D) ∧ 1 - q o ≤ 1 - Real.exp (-D) := by
  have h1 := le_neutral_add (o := o) hq0 hq1 hr1
  have h2 := le_max_weight hq0 hq1 hr1 hmax
  rw [← hD] at h1 h2
  have h3 := mul_le_of_le_one_right (sq_nonneg (q o)) (hr1 o)
  exact ⟨by nlinarith, by linarith⟩

/-! ## Numerical constants for the threshold `0.058` -/

theorem exp_neg_058 : (0.9436 : ℝ) ≤ Real.exp (-0.058) := by
  have h := Real.exp_bound' (x := 0.029) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have h2 : Real.exp (0.029 : ℝ) ≤ 1.02943 := by
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : Real.exp (0.058 : ℝ) ≤ 1.02943 ^ 2 := by
    rw [show (0.058 : ℝ) = 0.029 + 0.029 by norm_num, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  rw [Real.exp_neg]
  calc (0.9436 : ℝ) ≤ (1.02943 ^ 2)⁻¹ := by norm_num
    _ ≤ _ := inv_anti₀ (Real.exp_pos _) h3

/-- `D ≤ 0.058` forces `p ≤ 0.0291`. -/
theorem electric_le_058 {D q : ℝ} (hD : D ≤ 0.058)
    (h1 : 2 * (1 - q) * q ≤ 1 - Real.exp (-D)) (h2 : 1 - q ≤ 1 - Real.exp (-D)) :
    1 - q ≤ 0.0291 := by
  have h3 : Real.exp (-0.058) ≤ Real.exp (-D) := Real.exp_le_exp.2 (by linarith)
  have h4 := exp_neg_058
  by_contra hc
  push Not at hc
  nlinarith

/-- `-2 log (1 - p) ≤ 0.028` for `p ≤ 0.0139`. -/
theorem neg_two_log_le {q : ℝ} (hq : 1 - 0.0139 ≤ q) : -(2 * Real.log q) ≤ 0.028 := by
  have h0 : 0 < q := by linarith
  have h1 : Real.exp (-0.014) ≤ q := by
    refine le_trans ?_ hq
    rw [Real.exp_neg]
    have : (1.0140979 : ℝ) ≤ Real.exp 0.014 := by
      have := Real.sum_le_exp_of_nonneg (x := 0.014) (by norm_num) 4
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc (Real.exp 0.014)⁻¹ ≤ (1.0140979 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ ≤ _ := by norm_num
  have h2 := (Real.le_log_iff_exp_le h0).2 h1
  linarith

end YangMills.TrackH.Alg
