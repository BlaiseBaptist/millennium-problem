import YangMills.TrackD.Scalar

/-!
# Track CA: scalar bounds on `[-2, 2]`

Taylor bounds for `cosh` and `sinh`, used by the ball flow in `Moment.lean`.
-/

set_option autoImplicit false

namespace YangMills.TrackCA

open Real

theorem cosh_le {y : ℝ} (hy : y ^ 2 ≤ 4) :
    cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 660 := by
  have h1 : cosh y = 2 * cosh (y / 2) ^ 2 - 1 := by
    have h := Real.cosh_two_mul (y / 2)
    have h2 := Real.cosh_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h
    linarith
  have h2 := TrackD.cosh_le_small (x := y / 2) (by
    rw [abs_le]; constructor <;> nlinarith)
  set w := (y / 2) ^ 2 with hw
  have hw0 : 0 ≤ w := sq_nonneg _
  have hw1 : 0 ≤ 1 - w := by rw [hw]; linarith
  have e4 : (y / 2) ^ 4 = w ^ 2 := by rw [hw]; ring
  have e6 : (y / 2) ^ 6 = w ^ 3 := by rw [hw]; ring
  rw [e4, e6] at h2
  have h3 := pow_le_pow_left₀ (Real.cosh_pos (y / 2)).le h2 2
  have g2 : y ^ 2 = 4 * w := by rw [hw]; ring
  have g4 : y ^ 4 = 16 * w ^ 2 := by rw [hw]; ring
  have g6 : y ^ 6 = 64 * w ^ 3 := by rw [hw]; ring
  have k3 := pow_nonneg hw0 3
  have k4 : w ^ 4 ≤ w ^ 3 := pow_le_pow_of_le_one hw0 (by linarith) (by norm_num)
  have k5 : w ^ 5 ≤ w ^ 3 := pow_le_pow_of_le_one hw0 (by linarith) (by norm_num)
  have k6 : w ^ 6 ≤ w ^ 3 := pow_le_pow_of_le_one hw0 (by linarith) (by norm_num)
  have ex : (1 + w / 2 + w ^ 2 / 24 + 7 / 4320 * w ^ 3) ^ 2
      = 1 + w + w ^ 2 / 3 + (1 / 24 + 7 / 2160) * w ^ 3 + (1 / 576 + 7 / 4320) * w ^ 4
        + 7 / 51840 * w ^ 5 + (7 / 4320) ^ 2 * w ^ 6 := by ring
  rw [ex] at h3
  rw [h1, g2, g4, g6]
  linarith

theorem sinh_le {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 2) :
    sinh y ≤ y + y ^ 3 / 6 + y ^ 5 / 108 := by
  let g : ℝ → ℝ := fun y => y + y ^ 3 / 6 + y ^ 5 / 120 + y ^ 7 / 4620 - sinh y
  have hd : ∀ x, HasDerivAt g (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 660 - cosh x) x := by
    intro x
    have h := ((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).add ((hasDerivAt_pow 7 x).div_const 4620)).sub
      (Real.hasDerivAt_sinh x)
    refine h.congr_deriv ?_
    norm_num; ring
  have hm : MonotoneOn g (Set.Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have := cosh_le (y := x) (by nlinarith [hx.1, hx.2])
      linarith
  have h := hm (Set.left_mem_Icc.2 (by norm_num)) ⟨h0, hy⟩ h0
  simp only [g, sinh_zero] at h
  have h7 : y ^ 7 ≤ 4 * y ^ 5 := by nlinarith [pow_nonneg h0 5, mul_nonneg h0 (sub_nonneg.2 hy)]
  have h5 := pow_nonneg h0 5
  norm_num at h
  linarith

theorem mul_sinh_le {y : ℝ} (hy : y ^ 2 ≤ 4) :
    y * sinh y ≤ y ^ 2 + y ^ 4 / 6 + y ^ 6 / 108 := by
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → x * sinh x ≤ x ^ 2 + x ^ 4 / 6 + x ^ 6 / 108 := by
    intro x h0 h2
    have := mul_le_mul_of_nonneg_left (sinh_le h0 h2) h0
    calc _ ≤ _ := this
      _ = _ := by ring
  rcases le_total 0 y with h | h
  · exact key y h (by nlinarith)
  · have := key (-y) (by linarith) (by nlinarith)
    rw [sinh_neg] at this
    have e2 : (-y) ^ 2 = y ^ 2 := by ring
    have e4 : (-y) ^ 4 = y ^ 4 := by ring
    have e6 : (-y) ^ 6 = y ^ 6 := by ring
    rw [e2, e4, e6] at this
    linarith

/-- `|x (sinh y - y - y³/6)| ≤ (x² y⁴ + y⁶)/216`. -/
theorem mul_sinh_sub_le (x : ℝ) {y : ℝ} (hy : y ^ 2 ≤ 4) :
    |x * (sinh y - y - y ^ 3 / 6)| ≤ (x ^ 2 * y ^ 4 + y ^ 6) / 216 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 2 → |sinh z - z - z ^ 3 / 6| ≤ z ^ 5 / 108 := by
    intro z h0 h2
    have h5 := pow_nonneg h0 5
    have h1 := sinh_le h0 h2
    have h3 : z + z ^ 3 / 6 ≤ sinh z := by
      rcases h0.eq_or_lt with rfl | hp
      · simp
      · have := TrackD.le_mul_sinh z
        have h6 := pow_nonneg h0 6
        refine le_of_mul_le_mul_left ?_ hp
        calc z * (z + z ^ 3 / 6) = z ^ 2 + z ^ 4 / 6 := by ring
          _ ≤ _ := by linarith
    rw [abs_le]; constructor <;> linarith
  have h : |sinh y - y - y ^ 3 / 6| ≤ |y| ^ 5 / 108 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact key y h (by nlinarith)
    · rw [abs_of_nonpos h]
      have := key (-y) (by linarith) (by nlinarith)
      rwa [sinh_neg, show -sinh y - -y - (-y) ^ 3 / 6 = -(sinh y - y - y ^ 3 / 6) by ring,
        abs_neg] at this
  rw [abs_mul]
  have h2 := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  have e : |y| ^ 6 = y ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, pow_mul]
  have e4 : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul]
  have h3 := sq_nonneg (|x| * |y| ^ 2 - |y| ^ 3)
  have e2 : (|x| * |y| ^ 2 - |y| ^ 3) ^ 2 = x ^ 2 * y ^ 4 + y ^ 6 - 2 * (|x| * |y| ^ 5) := by
    rw [← sq_abs x, ← e, ← e4]; ring
  rw [e2] at h3
  linarith

end YangMills.TrackCA
