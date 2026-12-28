import YangMills.TrackSF.Step

/-!
# Track LB: the numbers for each scale factor

One decimation step with scale factor `b` lowers the inverse width by `c0 b = (1 - 1/b²)/3` at weak coupling.
The true coupling falls by `log b / rate = 11 log b/(3π²)`. These expansions are paper arguments
(`docs/tracks/OS.md`); this file proves facts about the two numbers only.

* `relMargin b = 1 - c0 b · rate / log b`: the share of the true drop that is left over.
* `sigmaMin b = log b / (c0 b · rate) - 1`: the decimation box has physical side about `spacing^(-sigmaMin b)`.
* `c0_lt_true`: the margin is positive for every `b ≥ 2`.
* `sigmaMin_eq`: `sigmaMin = m/(1 - m)`, `m = relMargin b`. A larger margin always costs a larger box.
* `exists_rate_iff`: a range `σ` admits a rate `A` exactly when `sigmaMin b < σ`.
* `half_lt_sigmaMin`: for `b ≥ 4`, `sigmaMin b > 1/2`, so an error `R⁴ a^α` needs `α > 2`.
* `sigmaMin_two` to `sigmaMin_eight`, `relMargin_two`, `relMargin_three`: the table.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackLB

open YangMills.TrackSF

/-- `3π²/11`, the exponent of the two-loop length of SU(2). -/
def rate : ℝ := 3 * Real.pi ^ 2 / 11

theorem rate_bounds : (2.6915 : ℝ) < rate ∧ rate < 2.6919 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold rate
  constructor <;> nlinarith

theorem rate_pos : 0 < rate := by linarith [rate_bounds.1]

/-- The relative one-loop margin. -/
def relMargin (b : ℕ) : ℝ := 1 - c0 b * rate / Real.log b

/-- The least exponent of the physical side of the decimation box. -/
def sigmaMin (b : ℕ) : ℝ := Real.log b / (c0 b * rate) - 1

theorem log_pos_of_two_le {b : ℕ} (hb : 2 ≤ b) : 0 < Real.log b :=
  Real.log_pos (by exact_mod_cast hb)

theorem c0_lt_third {b : ℕ} (hb : 2 ≤ b) : c0 b < 1 / 3 := by
  have h : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have : 0 < 1 / (b : ℝ) ^ 2 := by positivity
  unfold c0; linarith

/-- **For every `b ≥ 2` the decimated drop is below the true one.** -/
theorem c0_mul_rate_lt {b : ℕ} (hb : 2 ≤ b) : c0 b * rate < Real.log b := by
  have hr := rate_bounds
  rcases hb.eq_or_lt with rfl | h
  · rw [c0_two]; push_cast; linarith [Real.log_two_gt_d9]
  · have h3 : Real.log 3 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    nlinarith [c0_lt_third hb, Real.log_three_gt_d9]

theorem c0_lt_true {b : ℕ} (hb : 2 ≤ b) : c0 b < Real.log b / rate :=
  (lt_div_iff₀ rate_pos).2 (c0_mul_rate_lt hb)

theorem relMargin_pos {b : ℕ} (hb : 2 ≤ b) : 0 < relMargin b := by
  have := (div_lt_one (log_pos_of_two_le hb)).2 (c0_mul_rate_lt hb)
  unfold relMargin; linarith

/-- **The exact trade-off**, the same for every `b`. -/
theorem sigmaMin_eq {b : ℕ} (hb : 2 ≤ b) : sigmaMin b = relMargin b / (1 - relMargin b) := by
  have h1 := (log_pos_of_two_le hb).ne'
  have h2 := (c0_pos hb).ne'
  have h3 := rate_pos.ne'
  unfold sigmaMin relMargin
  rw [sub_sub_cancel]
  field_simp

theorem sigmaMin_pos {b : ℕ} (hb : 2 ≤ b) : 0 < sigmaMin b := by
  have := (one_lt_div (mul_pos (c0_pos hb) rate_pos)).2 (c0_mul_rate_lt hb)
  unfold sigmaMin; linarith

/-- A rate at which the flow ends gives a box larger than the true length. -/
theorem rate_lt {b : ℕ} (hb : 2 ≤ b) {A : ℝ} (hA : 1 / c0 b < A) : rate < A * Real.log b := by
  have hc := c0_pos hb
  rw [div_lt_iff₀ hc] at hA
  have h1 := c0_mul_rate_lt hb
  have h2 := rate_pos
  have hA0 : 0 < A := by by_contra! h; nlinarith
  nlinarith

/-- **Which `σ` each `b` needs.** -/
theorem exists_rate_iff {b : ℕ} (hb : 2 ≤ b) (σ : ℝ) :
    (∃ A, 1 / c0 b < A ∧ A * Real.log b < (1 + σ) * rate) ↔ sigmaMin b < σ := by
  have hc := c0_pos hb
  have hl := log_pos_of_two_le hb
  have hr := rate_pos
  have e : sigmaMin b < σ ↔ 1 / c0 b < (1 + σ) * rate / Real.log b := by
    unfold sigmaMin
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hc hr), div_lt_div_iff₀ hc hl]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · rintro ⟨A, h1, h2⟩
    exact h1.trans ((lt_div_iff₀ hl).2 h2)
  · intro h
    obtain ⟨A, h1, h2⟩ := exists_between h
    exact ⟨A, h1, (lt_div_iff₀ hl).1 h2⟩

/-- **From `b = 4` on, lattice errors of order `a²` are not enough** against a fourth power of the side. -/
theorem half_lt_sigmaMin {b : ℕ} (hb : 4 ≤ b) : 1 / 2 < sigmaMin b := by
  have h2 : 2 ≤ b := by omega
  have hr := rate_bounds
  have h4 : Real.log 4 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  rw [Real.log_four_eq] at h4
  have hc := c0_lt_third h2
  have : 3 / 2 < Real.log b / (c0 b * rate) := by
    rw [lt_div_iff₀ (mul_pos (c0_pos h2) rate_pos)]
    nlinarith [Real.log_two_gt_d9]
  unfold sigmaMin; linarith

/-! ## The table -/

/-- Bounds on `sigmaMin b` from bounds on `log b`. -/
theorem sigmaMin_bounds {b : ℕ} (hb : 2 ≤ b) {l u : ℝ} (h1 : (1 + l) * c0 b * 2.6919 < Real.log b)
    (h2 : Real.log b < (1 + u) * c0 b * 2.6915) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    l < sigmaMin b ∧ sigmaMin b < u := by
  have hr := rate_bounds
  have hc := c0_pos hb
  have hp := mul_pos hc rate_pos
  have a1 : (1 + l) * c0 b * rate ≤ (1 + l) * c0 b * 2.6919 := by gcongr; exact hr.2.le
  have a2 : (1 + u) * c0 b * 2.6915 ≤ (1 + u) * c0 b * rate := by gcongr; exact hr.1.le
  unfold sigmaMin
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; linarith

theorem sigmaMin_two : 0.0299 < sigmaMin 2 ∧ sigmaMin 2 < 0.0302 := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  apply sigmaMin_bounds le_rfl <;> norm_num [c0] <;> linarith

theorem sigmaMin_three : 0.3773 < sigmaMin 3 ∧ sigmaMin 3 < 0.3777 := by
  have h := Real.log_three_gt_d9
  have h' := Real.log_three_lt_d9
  apply sigmaMin_bounds (by norm_num) <;> norm_num [c0] <;> linarith

theorem sigmaMin_four : 0.647 < sigmaMin 4 ∧ sigmaMin 4 < 0.649 := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have e := Real.log_four_eq
  apply sigmaMin_bounds (by norm_num) <;> norm_num [c0] <;> linarith

theorem sigmaMin_five : 0.868 < sigmaMin 5 ∧ sigmaMin 5 < 0.869 := by
  have h := Real.log_five_gt_d9
  have h' := Real.log_five_lt_d9
  apply sigmaMin_bounds (by norm_num) <;> norm_num [c0] <;> linarith

theorem sigmaMin_six : 1.053 < sigmaMin 6 ∧ sigmaMin 6 < 1.055 := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have k := Real.log_three_gt_d9
  have k' := Real.log_three_lt_d9
  have e : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  apply sigmaMin_bounds (by norm_num) <;> norm_num [c0] <;> linarith

theorem sigmaMin_eight : 1.353 < sigmaMin 8 ∧ sigmaMin 8 < 1.355 := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  apply sigmaMin_bounds (by norm_num) <;> norm_num [c0] <;> linarith

/-- The margin from the exponent. -/
theorem relMargin_eq (b : ℕ) : relMargin b = 1 - 1 / (1 + sigmaMin b) := by
  unfold relMargin sigmaMin
  rw [add_sub_cancel, one_div_div]

theorem relMargin_bounds {b : ℕ} {l u : ℝ} (hl : 0 ≤ l) (h : l < sigmaMin b ∧ sigmaMin b < u) :
    1 - 1 / (1 + l) < relMargin b ∧ relMargin b < 1 - 1 / (1 + u) := by
  rw [relMargin_eq b]
  have h0 : 0 < 1 + l := by linarith
  have h1 := one_div_lt_one_div_of_lt h0 (show 1 + l < 1 + sigmaMin b by linarith [h.1])
  have h2 := one_div_lt_one_div_of_lt (h0.trans (by linarith [h.1]))
    (show 1 + sigmaMin b < 1 + u by linarith [h.2])
  constructor <;> linarith

/-- `b = 2`: the margin is about 2.9%. -/
theorem relMargin_two : 0.029 < relMargin 2 ∧ relMargin 2 < 0.0294 := by
  obtain ⟨h1, h2⟩ := relMargin_bounds (by norm_num) sigmaMin_two
  constructor
  · refine lt_trans ?_ h1; norm_num
  · refine h2.trans ?_; norm_num

/-- `b = 3`: the margin is about 27.4%. -/
theorem relMargin_three : 0.273 < relMargin 3 ∧ relMargin 3 < 0.275 := by
  obtain ⟨h1, h2⟩ := relMargin_bounds (by norm_num) sigmaMin_three
  constructor
  · refine lt_trans ?_ h1; norm_num
  · refine h2.trans ?_; norm_num

/-- `b = 3`: the rate `3.38` ends the flow, and the range `σ = 0.38` is enough for it. -/
theorem rate_three : 1 / c0 3 < 3.38 ∧ (3.38 : ℝ) * Real.log 3 < (1 + 0.38) * rate := by
  constructor
  · norm_num [c0]
  · linarith [rate_bounds.1, Real.log_three_lt_d9]

/-- `b = 2`: the rate `4.01` ends the flow, and the range `σ = 0.033` is enough for it. -/
theorem rate_two : 1 / c0 2 < 4.01 ∧ (4.01 : ℝ) * Real.log 2 < (1 + 0.033) * rate := by
  constructor
  · norm_num [c0]
  · linarith [rate_bounds.1, Real.log_two_lt_d9]

end YangMills.TrackLB

#print axioms YangMills.TrackLB.exists_rate_iff
#print axioms YangMills.TrackLB.sigmaMin_eq
#print axioms YangMills.TrackLB.half_lt_sigmaMin
