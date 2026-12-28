import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Track BE: the partial theta function `p(x) = Σ_{k ≥ 0} (-x)^k e^{-ε k²}`

It decreases on `[0, 1]` for small `ε` (`p_anti`) and satisfies `p(x) = 1 - x e^{-ε} + x² e^{-4ε}
p(x e^{-4ε})` (`p_rec`). It is the certificate in the lower bound for the U(1) flow.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackBE

/-- The Gaussian sequence. -/
def ga (ε : ℝ) (k : ℕ) : ℝ := Real.exp (-(ε * (k : ℝ) ^ 2))

/-- Forward difference. -/
def dd (a : ℕ → ℝ) (k : ℕ) : ℝ := a (k + 1) - a k

/-- `P a x = Σ (-x)^k a_k`. -/
def P (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, (-x) ^ k * a k

theorem ga_pos (ε : ℝ) (k : ℕ) : 0 < ga ε k := Real.exp_pos _

theorem ga_zero (ε : ℝ) : ga ε 0 = 1 := by simp [ga]

theorem ga_summable {ε : ℝ} (hε : 0 < ε) : Summable (ga ε) := by
  have hr : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine Summable.of_nonneg_of_le (fun k => (ga_pos ε k).le) (fun k => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
  rw [← Real.exp_nat_mul, ga]
  refine Real.exp_le_exp.2 ?_
  have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  nlinarith

theorem dd_summable {a : ℕ → ℝ} (h : Summable a) : Summable (dd a) :=
  ((summable_nat_add_iff 1).2 h).sub h

theorem term_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : |(-x) ^ k| ≤ 1 := by
  rw [abs_pow, abs_neg, abs_of_nonneg h0]; exact pow_le_one₀ h0 h1

theorem P_summable {a : ℕ → ℝ} (h : Summable a) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Summable fun k => (-x) ^ k * a k := by
  refine Summable.of_norm_bounded h.abs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (term_le h0 h1 k)

/-- Summation by parts. -/
theorem P_parts {a : ℕ → ℝ} (h : Summable a) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 + x) * P a x = a 0 - x * P (dd a) x := by
  have s := P_summable h h0 h1
  have s' := (summable_nat_add_iff 1).2 s
  have e : P a x = a 0 + ∑' k, (-x) ^ (k + 1) * a (k + 1) := by
    unfold P; rw [s.tsum_eq_zero_add]; simp
  have e2 : x * P (dd a) x = -(∑' k, (-x) ^ (k + 1) * a (k + 1)) - x * P a x := by
    unfold P
    rw [← tsum_mul_left, ← tsum_neg, ← tsum_mul_left, ← (s'.neg).tsum_sub (s.mul_left x)]
    refine tsum_congr fun k => ?_
    unfold dd; ring
  rw [e2]
  linarith

theorem pow_diff {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (k : ℕ) :
    |(-x) ^ k - (-y) ^ k| ≤ k * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (-x) ^ (k + 1) - (-y) ^ (k + 1) =
        (-x) * ((-x) ^ k - (-y) ^ k) + (-y) ^ k * (y - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hx0, abs_sub_comm y x]
    have a1 := mul_le_of_le_one_left (abs_nonneg ((-x) ^ k - (-y) ^ k)) hx1
    have a2 := mul_le_of_le_one_left (abs_nonneg (x - y)) (term_le hy0 hy1 k)
    push_cast; linarith

set_option maxHeartbeats 1000000 in
/-- If `(k + 3) |Δ³a_k|` sums to `s` and the first differences are small, `P a` decreases. -/
theorem P_anti {a : ℕ → ℝ} (ha : Summable a) (a0 : a 0 = 1) {s : ℝ}
    (hs : HasSum (fun k : ℕ => ((k : ℝ) + 3) * |dd (dd (dd a)) k|) s)
    (hsmall : 2 * |dd a 0| + 3 * |dd (dd a) 0| + s ≤ 1 / 4) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) : P a y ≤ P a x := by
  have hx1 := hxy.trans hy1
  have hy0 := hx0.trans hxy
  have S1 := dd_summable ha
  have S2 := dd_summable S1
  have S3 := dd_summable S2
  set A := dd a 0
  set B := dd (dd a) 0
  set T := P (dd (dd (dd a)))
  have form : ∀ z, 0 ≤ z → z ≤ 1 → P a z = 1 / (1 + z) - (z / (1 + z)) * (1 / (1 + z)) * A +
      (z / (1 + z)) ^ 2 * (1 / (1 + z)) * B - (z / (1 + z)) ^ 3 * T z := by
    intro z h0 h1
    have e1 := P_parts ha h0 h1
    have e2 := P_parts S1 h0 h1
    have e3 := P_parts S2 h0 h1
    have hz : (1 + z) ≠ 0 := by positivity
    have f1 : P a z = (a 0 - z * P (dd a) z) / (1 + z) := by rw [← e1]; field_simp
    have f2 : P (dd a) z = (A - z * P (dd (dd a)) z) / (1 + z) := by rw [← e2]; field_simp
    have f3 : P (dd (dd a)) z = (B - z * T z) / (1 + z) := by rw [← e3]; field_simp
    rw [f1, f2, f3, a0]; field_simp; ring
  -- the Lipschitz and sup bounds of the remainder
  have hb : ∀ k : ℕ, 0 ≤ |dd (dd (dd a)) k| := fun k => abs_nonneg _
  have T1 : |T x - T y| ≤ (y - x) * ∑' k : ℕ, (k : ℝ) * |dd (dd (dd a)) k| := by
    have sk : Summable fun k : ℕ => (k : ℝ) * |dd (dd (dd a)) k| :=
      hs.summable.of_nonneg_of_le (fun k => by positivity) fun k => by nlinarith [hb k]
    have : T x - T y = ∑' k, ((-x) ^ k - (-y) ^ k) * dd (dd (dd a)) k := by
      simp only [T, P]
      rw [← (P_summable S3 hx0 hx1).tsum_sub (P_summable S3 hy0 hy1)]
      exact tsum_congr fun k => by ring
    rw [this, ← tsum_mul_left, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (sk.mul_left (y - x)).hasSum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_right (pow_diff hx0 hx1 hy0 hy1 k) (hb k)
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)] at this
    linarith
  have T2 : |T y| ≤ ∑' k : ℕ, |dd (dd (dd a)) k| := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded S3.abs.hasSum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (hb k) (term_le hy0 hy1 k)
  have hsum : (∑' k : ℕ, (k : ℝ) * |dd (dd (dd a)) k|) + 3 * ∑' k : ℕ, |dd (dd (dd a)) k| = s := by
    have sk : Summable fun k : ℕ => (k : ℝ) * |dd (dd (dd a)) k| :=
      hs.summable.of_nonneg_of_le (fun k => by positivity) fun k => by nlinarith [hb k]
    rw [← tsum_mul_left, ← sk.tsum_add (S3.abs.mul_left 3), ← hs.tsum_eq]
    exact tsum_congr fun k => by ring
  set L1 := ∑' k : ℕ, (k : ℝ) * |dd (dd (dd a)) k|
  set L0 := ∑' k : ℕ, |dd (dd (dd a)) k|
  rw [form x hx0 hx1, form y hy0 hy1]
  -- `u = z/(1+z)`, `v = 1/(1+z)`
  set ux := x / (1 + x) with hux
  set uy := y / (1 + y) with huy
  have vx : 1 / (1 + x) = 1 - ux := by rw [hux]; field_simp; ring
  have vy : 1 / (1 + y) = 1 - uy := by rw [huy]; field_simp; ring
  rw [vx, vy]
  have u0 : 0 ≤ ux := by positivity
  have u1 : uy ≤ 1 := by rw [huy, div_le_one (by positivity)]; linarith
  have hd : uy - ux = (y - x) / ((1 + x) * (1 + y)) := by rw [hux, huy]; field_simp; ring
  have hd1 : (y - x) / 4 ≤ uy - ux := by
    rw [hd]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hd2 : uy - ux ≤ y - x := by
    rw [hd]; exact div_le_self (by linarith) (by nlinarith)
  set δ := y - x with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 hxy
  have hu : ux ≤ uy := by linarith
  have u0' : 0 ≤ uy := u0.trans hu
  have ux1 : ux ≤ 1 := hu.trans u1
  have q1 : |(uy * (1 - uy) - ux * (1 - ux)) * A| ≤ 2 * δ * |A| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show uy * (1 - uy) - ux * (1 - ux) = (uy - ux) * (1 - uy - ux) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hu)]
    have : |1 - uy - ux| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - uy - ux)]
  have q2 : |(ux ^ 2 * (1 - ux) - uy ^ 2 * (1 - uy)) * B| ≤ 3 * δ * |B| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show ux ^ 2 * (1 - ux) - uy ^ 2 * (1 - uy) =
      (uy - ux) * (ux ^ 2 + ux * uy + uy ^ 2 - (ux + uy)) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hu)]
    have : |ux ^ 2 + ux * uy + uy ^ 2 - (ux + uy)| ≤ 3 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    nlinarith [abs_nonneg (ux ^ 2 + ux * uy + uy ^ 2 - (ux + uy))]
  have q3 : |ux ^ 3 * T x - uy ^ 3 * T y| ≤ δ * L1 + 3 * δ * L0 := by
    rw [show ux ^ 3 * T x - uy ^ 3 * T y = ux ^ 3 * (T x - T y) - (uy ^ 3 - ux ^ 3) * T y by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ u0 ux1)).trans T1
    · rw [abs_mul]
      refine mul_le_mul ?_ T2 (abs_nonneg _) (by positivity)
      rw [show uy ^ 3 - ux ^ 3 = (uy - ux) * (ux ^ 2 + ux * uy + uy ^ 2) by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 hu) (by positivity))]
      nlinarith [show ux ^ 2 + ux * uy + uy ^ 2 ≤ 3 by nlinarith,
        show 0 ≤ ux ^ 2 + ux * uy + uy ^ 2 by positivity]
  have r1 := (abs_le.1 q1).1
  have r2 := (abs_le.1 q2).1
  have r3 := (abs_le.1 q3).2
  have r4 : δ * (2 * |A| + 3 * |B| + s) ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hsmall hδ0
  rw [← hsum] at r4
  nlinarith

end YangMills.TrackBE
