import YangMills.TrackWC.Modes

/-!
# Track VL, part 2: one mode in a box and in the enlarged box

A mode with scaled momentum `u` (`|u j| ≤ 4`) has spatial eigenvalue `X u = Σ (2 - 2 cos u_j)`, and `X (u / b)` in the box
enlarged by `b`. With `V² = Σ u_j²`:

* `mode_old`: `PC n (X u) ≤ PC (b n) (X (u / b))`, and their logarithms differ by at most `V² (n V + 14)`.
* `PC_X_ge`: `(n V)^10 ≤ K₁ PC n (X u)`, so a mode with large `n V` is negligible.
-/

set_option autoImplicit false

noncomputable section

open Finset YangMills.TrackWC

namespace YangMills.TrackVL

/-- `2 cosh y - 2`. -/
def W (y : ℝ) : ℝ := 2 * Real.cosh y - 2

theorem W_eq (y : ℝ) : W y = 4 * Real.sinh (y / 2) ^ 2 := by
  have := Real.cosh_two_mul (y / 2)
  rw [Real.cosh_sq, mul_div_cancel₀ _ (two_ne_zero)] at this
  unfold W; linarith

theorem W_nonneg (y : ℝ) : 0 ≤ W y := by rw [W_eq]; positivity

theorem W_pos {y : ℝ} (hy : 0 < y) : 0 < W y := by
  rw [W_eq]; have := Real.sinh_pos_iff.2 (half_pos hy); positivity

theorem sq_le_W {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ W y := by
  rw [W_eq]
  have h1 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have := pow_le_pow_left₀ (by linarith) h1 2
  linarith [this, show (y / 2) ^ 2 = y ^ 2 / 4 by ring]

theorem W_mono {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) : W y ≤ W z := by
  unfold W
  have := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hy, abs_of_nonneg (hy.trans h)] : |y| ≤ |z|)
  linarith

theorem le_of_W_le {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : W y ≤ W z) : y ≤ z := by
  unfold W at h
  have := Real.cosh_le_cosh.1 (by linarith : Real.cosh y ≤ Real.cosh z)
  rwa [abs_of_nonneg hy, abs_of_nonneg hz] at this

theorem half_exp_le_sinh {t : ℝ} (ht : 0 ≤ t) : (Real.exp t - 1) / 2 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem W_ge_pow {y : ℝ} (hy : 0 ≤ y) : y ^ 10 ≤ 14400 * 2 ^ 10 * W y := by
  have ht : 0 ≤ y / 2 := by linarith
  have h1 := Real.sum_le_exp_of_nonneg ht 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : 1 + (y / 2) ^ 5 / 120 ≤ Real.exp (y / 2) := by
    have a1 : 0 ≤ (y / 2) ^ 2 := by positivity
    have a2 : 0 ≤ (y / 2) ^ 3 := by positivity
    have a3 : 0 ≤ (y / 2) ^ 4 := by positivity
    norm_num at h1 ⊢
    nlinarith
  have h3 : (y / 2) ^ 5 / 240 ≤ Real.sinh (y / 2) := by linarith [half_exp_le_sinh ht]
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [W_eq]
  nlinarith

theorem W_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : W y ≤ y ^ 2 + y ^ 4 / 2 := by
  have h := Real.cosh_le_exp_half_sq y
  have hz : |y ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hz)).2
  have e : (y ^ 2 / 2) ^ 2 = y ^ 4 / 4 := by ring
  unfold W; linarith

/-- The logarithm of `W` has slope at most `1 + 2 / y`. -/
theorem log_W_sub {y z : ℝ} (hy : 0 < y) (h : y ≤ z) : Real.log (W z) - Real.log (W y) ≤ (z - y) * (1 + 2 / y) := by
  set a := y / 2 with ha
  set d := (z - y) / 2 with hd
  have ha0 : 0 < a := half_pos hy
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hz : z / 2 = a + d := by rw [ha, hd]; ring
  have s1 : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha0
  have hsd : Real.sinh d ≤ d * Real.exp d := by
    have h1 := Real.add_one_le_exp (-(2 * d))
    have h2 : Real.exp (-(2 * d)) * Real.exp d = Real.exp (-d) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos d).le]
  have hca : a * Real.cosh a ≤ (a + 1) * Real.sinh a := by
    have h1 : a * Real.exp (-a) ≤ Real.sinh a := by
      have := Real.self_le_sinh_iff.2 ha0.le
      have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    have h2 : Real.cosh a - Real.sinh a = Real.exp (-a) := Real.cosh_sub_sinh a
    nlinarith
  have hs : Real.sinh (a + d) ≤ Real.sinh a * (Real.exp d * (1 + d / a)) := by
    rw [Real.sinh_add]
    have h1 : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.2 hd0
    have h2 : Real.cosh a ≤ Real.sinh a * (1 + 1 / a) := by
      rw [show Real.sinh a * (1 + 1 / a) = (a + 1) * Real.sinh a / a by field_simp, le_div_iff₀ ha0]; linarith
    calc _ ≤ Real.sinh a * Real.cosh d + Real.sinh a * (1 + 1 / a) * Real.sinh d := by gcongr
      _ = Real.sinh a * ((Real.cosh d + Real.sinh d) + Real.sinh d / a) := by ring
      _ ≤ Real.sinh a * (Real.exp d + d * Real.exp d / a) := by rw [Real.cosh_add_sinh]; gcongr
      _ = _ := by ring
  have hW : W z ≤ W y * (Real.exp d * (1 + d / a)) ^ 2 := by
    rw [W_eq, W_eq, hz, ← ha]
    have := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by linarith)) hs 2
    rw [mul_pow] at this; linarith
  have hq : 0 < 1 + d / a := by positivity
  have h1 := Real.log_le_log (W_pos (hy.trans_le h)) hW
  rw [Real.log_mul (W_pos hy).ne' (by positivity), Real.log_pow, Real.log_mul (Real.exp_pos d).ne' hq.ne', Real.log_exp] at h1
  have h2 := Real.log_le_sub_one_of_pos hq
  have e : (z - y) * (1 + 2 / y) = 2 * (d + d / a) := by rw [hd, ha]; field_simp
  rw [e]; push_cast at h1; linarith

theorem PC_W (n : ℕ) (ω : ℝ) : PC n (W ω) = W (n * ω) := PC_cosh ω n

/-! ## One direction -/

theorem two_sub_cos (u : ℝ) : 2 - 2 * Real.cos u = 4 * Real.sin (u / 2) ^ 2 := by
  have := Real.cos_two_mul (u / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero)] at this
  nlinarith [Real.sin_sq_add_cos_sq (u / 2)]

theorem two_sub_cos_le (u : ℝ) : 2 - 2 * Real.cos u ≤ u ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
theorem two_sub_cos_nonneg (u : ℝ) : 0 ≤ 2 - 2 * Real.cos u := by linarith [Real.cos_le_one u]

theorem two_sub_cos_ge {u : ℝ} (hu : |u| ≤ 4) :
    u ^ 2 / 9 ≤ 2 - 2 * Real.cos u ∧ u ^ 2 - u ^ 4 / 12 ≤ 2 - 2 * Real.cos u := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → t ^ 2 * (1 - t ^ 2 / 6) ^ 2 ≤ Real.sin t ^ 2 := fun t h0 h2 => by
    have h := Real.sin_ge_sub_cube h0
    have h3 : 0 ≤ t - t ^ 3 / 6 := by nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ 1 - t ^ 2 / 6)]
    calc _ = (t - t ^ 3 / 6) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ h3 h 2
  have h := key (|u| / 2) (by positivity) (by linarith)
  have e : 2 - 2 * Real.cos u = 4 * Real.sin (|u| / 2) ^ 2 := by rw [← two_sub_cos, Real.cos_abs]
  have e2 : (|u| / 2) ^ 2 = u ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
  have hu2 : u ^ 2 ≤ 16 := by nlinarith [abs_nonneg u, sq_abs u]
  rw [e2] at h
  rw [e]
  have h0 : 0 ≤ u ^ 2 := sq_nonneg u
  constructor
  · nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ (1 - u ^ 2 / 4 / 6) ^ 2 - 1 / 9)]
  · nlinarith [mul_nonneg h0 (sq_nonneg (u ^ 2))]

theorem two_sub_cos_scale (b : ℕ) (hb : b ≠ 0) (u : ℝ) :
    2 - 2 * Real.cos u ≤ (b : ℝ) ^ 2 * (2 - 2 * Real.cos (u / b)) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have h := abs_sin_mul_le b (u / b / 2)
  rw [show (b : ℝ) * (u / b / 2) = u / 2 by field_simp] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  rw [two_sub_cos, two_sub_cos]; linarith

/-! ## Three directions -/

/-- Spatial eigenvalue at scaled momentum `u`. -/
def X (u : Fin 3 → ℝ) : ℝ := ∑ j, (2 - 2 * Real.cos (u j))

/-- Length of `u`. -/
def Vn (u : Fin 3 → ℝ) : ℝ := √(∑ j, u j ^ 2)

theorem Vn_nonneg (u : Fin 3 → ℝ) : 0 ≤ Vn u := Real.sqrt_nonneg _
theorem Vn_sq (u : Fin 3 → ℝ) : Vn u ^ 2 = ∑ j, u j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem X_nonneg (u : Fin 3 → ℝ) : 0 ≤ X u := sum_nonneg fun _ _ => two_sub_cos_nonneg _

theorem Vn_div (u : Fin 3 → ℝ) (b : ℕ) (hb : b ≠ 0) : (b : ℝ) * Vn (fun j => u j / b) = Vn u := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero hb)
  refine (pow_left_inj₀ (by have := Vn_nonneg fun j => u j / b; positivity) (Vn_nonneg u) two_ne_zero).1 ?_
  rw [mul_pow, Vn_sq, Vn_sq, mul_sum]
  exact sum_congr rfl fun j _ => by field_simp

theorem le_Vn (u : Fin 3 → ℝ) (j : Fin 3) : |u j| ≤ Vn u := by
  refine abs_le_of_sq_le_sq ?_ (Vn_nonneg u)
  rw [Vn_sq]; exact single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

/-- The frequency of a mode, compared with the length of its momentum. -/
theorem om_bounds {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 4) {ω : ℝ} (hω : 0 ≤ ω) (h : X u = W ω) :
    ω ≤ Vn u ∧ Vn u ≤ 7 * ω ∧ Vn u - ω ≤ Vn u ^ 3 := by
  have hV := Vn_nonneg u
  have hV2 := Vn_sq u
  set V := Vn u
  have h1 : X u ≤ V ^ 2 := by rw [hV2]; exact sum_le_sum fun j _ => two_sub_cos_le _
  have h2 : V ^ 2 / 9 ≤ X u := by rw [hV2, sum_div]; exact sum_le_sum fun j _ => (two_sub_cos_ge (hu j)).1
  have h3 : V ^ 2 - V ^ 4 / 12 ≤ X u := by
    have h4 : ∑ j, u j ^ 4 ≤ V ^ 4 := by
      have e : V ^ 4 = (∑ j, u j ^ 2) ^ 2 := by rw [← hV2]; ring
      rw [e, Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [mul_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1)), mul_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 2)),
        mul_nonneg (sq_nonneg (u 1)) (sq_nonneg (u 2))]
    calc V ^ 2 - V ^ 4 / 12 ≤ ∑ j, u j ^ 2 - (∑ j, u j ^ 4) / 12 := by rw [hV2] at *; linarith
      _ = ∑ j, (u j ^ 2 - u j ^ 4 / 12) := by rw [sum_div, sum_sub_distrib]
      _ ≤ _ := sum_le_sum fun j _ => (two_sub_cos_ge (hu j)).2
  have hV48 : V ^ 2 ≤ 48 := by
    rw [hV2, Fin.sum_univ_three]
    have : ∀ j, u j ^ 2 ≤ 16 := fun j => by nlinarith [abs_nonneg (u j), sq_abs (u j), hu j]
    linarith [this 0, this 1, this 2]
  have hωV : ω ≤ V := abs_le_of_sq_le_sq' (by linarith [sq_le_W hω]) hV |>.2
  refine ⟨hωV, ?_, ?_⟩
  · by_cases h1ω : 1 ≤ ω
    · nlinarith
    · have h5 := W_le hω (not_le.1 h1ω).le
      have h6 : ω ^ 4 ≤ ω ^ 2 := pow_le_pow_of_le_one hω (not_le.1 h1ω).le (by norm_num)
      exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  · by_cases hV1 : 1 ≤ V
    · have : V ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
      linarith
    · have h5 := W_le hω (hωV.trans (not_le.1 hV1).le)
      have h6 : ω ^ 4 ≤ V ^ 4 := pow_le_pow_left₀ hω hωV 4
      have h7 : V ^ 2 - ω ^ 2 ≤ V ^ 4 := by linarith [pow_nonneg hV 4]
      rcases hV.eq_or_lt with h0 | h0
      · rw [← h0] at hωV ⊢; norm_num; linarith
      · refine le_of_mul_le_mul_left ?_ h0
        nlinarith [mul_nonneg hω (sub_nonneg.2 hωV)]

/-- **An old mode.** -/
theorem mode_old {n b : ℕ} (hn : n ≠ 0) (hb : b ≠ 0) {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 4) (hV : 0 < Vn u) :
    0 < PC n (X u) ∧ PC n (X u) ≤ PC (b * n) (X fun j => u j / b) ∧
      Real.log (PC (b * n) (X fun j => u j / b)) - Real.log (PC n (X u)) ≤ Vn u ^ 2 * (n * Vn u + 14) := by
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hb)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  obtain ⟨ω, hω, h⟩ := exists_cosh (X_nonneg u)
  obtain ⟨ω', hω', h'⟩ := exists_cosh (X_nonneg fun j => u j / b)
  change X u = W ω at h
  change X (fun j => u j / b) = W ω' at h'
  obtain ⟨a1, a2, a3⟩ := om_bounds hu hω h
  have hu' : ∀ j, |u j / b| ≤ 4 := fun j => by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b), div_le_iff₀ (by linarith)]
    linarith [hu j]
  have b1 := (om_bounds hu' hω' h').1
  have b2 : b * ω' ≤ Vn u := by rw [← Vn_div u b hb]; gcongr
  have hω0 : 0 < ω := by linarith
  have h1 : ω ≤ b * ω' := by
    refine le_of_W_le hω (by positivity) ?_
    rw [← PC_W, ← h', ← h]
    have h2 := PC_b_ge b (X_nonneg fun j => u j / b)
    have h3 : X u ≤ (b : ℝ) ^ 2 * X (fun j => u j / b) := by
      unfold X; rw [mul_sum]; exact sum_le_sum fun j _ => two_sub_cos_scale b hb _
    have h4 : 0 ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 - 1) / 12 * X (fun j => u j / b) ^ 2 := by
      have : 0 ≤ (b : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    linarith
  rw [h, h', PC_W, PC_W]
  have e : ((b * n : ℕ) : ℝ) * ω' = n * (b * ω') := by push_cast; ring
  rw [e]
  have h2 : n * ω ≤ n * (b * ω') := by gcongr
  refine ⟨W_pos (by positivity), W_mono (by positivity) h2, (log_W_sub (by positivity) h2).trans ?_⟩
  have h3 : n * (b * ω') - n * ω ≤ n * Vn u ^ 3 := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) hn0.le
  have h4 : 1 + 2 / (n * ω) ≤ 1 + 14 / (n * Vn u) := by
    have : 2 / (n * ω) ≤ 14 / (n * Vn u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left a2 hn0.le]
    linarith
  calc _ ≤ n * Vn u ^ 3 * (1 + 14 / (n * Vn u)) := mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = _ := by field_simp

/-- The constant of `PC_X_ge`. -/
def K1 : ℝ := 14400 * 2 ^ 10 * 7 ^ 10

theorem K1_pos : 0 < K1 := by unfold K1; positivity

theorem PC_X_ge (n : ℕ) {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 4) : (n * Vn u) ^ 10 ≤ K1 * PC n (X u) := by
  obtain ⟨ω, hω, h⟩ := exists_cosh (X_nonneg u)
  change X u = W ω at h
  have a2 := (om_bounds hu hω h).2.1
  have hV := Vn_nonneg u
  rw [h, PC_W]
  have h1 := W_ge_pow (y := n * ω) (by positivity)
  calc (n * Vn u) ^ 10 ≤ (n * (7 * ω)) ^ 10 := by gcongr
    _ = 7 ^ 10 * (n * ω) ^ 10 := by ring
    _ ≤ 7 ^ 10 * (14400 * 2 ^ 10 * W (n * ω)) := by gcongr
    _ = _ := by unfold K1; ring

/-- Upper bound, for modes of small momentum. -/
theorem PC_X_le (n : ℕ) {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 4) : PC n (X u) ≤ W (n * Vn u) := by
  obtain ⟨ω, hω, h⟩ := exists_cosh (X_nonneg u)
  change X u = W ω at h
  rw [h, PC_W]
  exact W_mono (by positivity) (mul_le_mul_of_nonneg_left (om_bounds hu hω h).1 (Nat.cast_nonneg n))

/-- The term of a mode under a change of `P`. -/
theorem log_term {c P P' : ℝ} (hc : 0 ≤ c) (hP : 0 < P) (h : P ≤ P') :
    0 ≤ Real.log (1 + c / P) - Real.log (1 + c / P') ∧
      Real.log (1 + c / P) - Real.log (1 + c / P') ≤ Real.log P' - Real.log P ∧
      Real.log (1 + c / P) - Real.log (1 + c / P') ≤ c / P * (Real.log P' - Real.log P) := by
  have hP' : 0 < P' := hP.trans_le h
  have h1 : c / P' ≤ c / P := div_le_div_of_nonneg_left hc hP h
  have q1 : 0 < 1 + c / P' := by positivity
  have q2 : 0 < 1 + c / P := by positivity
  refine ⟨sub_nonneg.2 (Real.log_le_log q1 (by linarith)), ?_, ?_⟩
  · have e1 : Real.log (1 + c / P) + Real.log P = Real.log (P + c) := by
      rw [← Real.log_mul q2.ne' hP.ne']; congr 1; field_simp
    have e2 : Real.log (1 + c / P') + Real.log P' = Real.log (P' + c) := by
      rw [← Real.log_mul q1.ne' hP'.ne']; congr 1; field_simp
    have := Real.log_le_log (by linarith : 0 < P + c) (by linarith : P + c ≤ P' + c)
    linarith
  · have h2 : Real.log (1 + c / P) - Real.log (1 + c / P') ≤ (1 + c / P) / (1 + c / P') - 1 := by
      rw [← Real.log_div q2.ne' q1.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (1 + c / P) / (1 + c / P') - 1 ≤ c / P - c / P' := by
      rw [div_sub_one q1.ne', div_le_iff₀ q1]
      have : 0 ≤ (c / P - c / P') * (c / P') := mul_nonneg (by linarith) (by positivity)
      linarith
    have h4 : 1 - P / P' ≤ Real.log P' - Real.log P := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < P / P')
      rw [Real.log_div hP.ne' hP'.ne'] at this; linarith
    have h5 : c / P - c / P' = c / P * (1 - P / P') := by field_simp
    calc _ ≤ c / P * (1 - P / P') := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end YangMills.TrackVL
