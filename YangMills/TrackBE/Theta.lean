import YangMills.TrackBE.PartialGa
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Track BE: the alternating theta function is exponentially small and positive at `x = 1`

By Poisson summation `Σ_{n ∈ ℤ} (-x)^n e^{-ε n²} = O(e^{-π²/(4ε)})` for `1 ≤ x ≤ e^{4ε}`. This tiny
number is the only thing that makes the U(1) recursion flow at weak coupling.
-/

set_option autoImplicit false

open Real

noncomputable section

namespace YangMills.TrackBE

theorem theta_pos_part {ε : ℝ} (hε : 0 < ε) {x : ℝ} (h1 : 1 ≤ x) (h2 : exp (-(4 * ε)) * x ≤ 1) :
    HasSum (fun k : ℕ => (-x) ^ k * ga ε k)
      (x ^ 2 * exp (-(4 * ε)) * pt ε (exp (-(4 * ε)) * x) + (1 - x * exp (-ε))) := by
  have hx : 0 < x := by linarith
  have a0 : HasSum (fun k : ℕ => (-(exp (-(4 * ε)) * x)) ^ k * ga ε k)
      (pt ε (exp (-(4 * ε)) * x)) :=
    (P_summable (ga_summable hε) (by positivity) h2).hasSum
  have a1 := a0.mul_left (x ^ 2 * exp (-(4 * ε)))
  have a2 : HasSum (fun k : ℕ => (-x) ^ (k + 2) * ga ε (k + 2))
      (x ^ 2 * exp (-(4 * ε)) * pt ε (exp (-(4 * ε)) * x)) := by
    have e : (fun k : ℕ => (-x) ^ (k + 2) * ga ε (k + 2)) =
        fun k : ℕ => x ^ 2 * exp (-(4 * ε)) * ((-(exp (-(4 * ε)) * x)) ^ k * ga ε k) := by
      funext k
      have e1 : ga ε (k + 2) = exp (-(4 * ε)) * exp (-(4 * ε)) ^ k * ga ε k := by
        unfold ga
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      have e2 : (-(exp (-(4 * ε)) * x)) ^ k = exp (-(4 * ε)) ^ k * (-x) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [e1, e2, pow_add]; ring
    rw [e]; exact a1
  have a3 := (hasSum_nat_add_iff (f := fun k : ℕ => (-x) ^ k * ga ε k) 2).1 a2
  have e3 : ∑ i ∈ Finset.range 2, (-x) ^ i * ga ε i = 1 - x * exp (-ε) := by
    simp [Finset.sum_range_succ, ga]; ring
  rwa [e3] at a3

theorem theta_neg_part {ε : ℝ} (hε : 0 < ε) {x : ℝ} (h1 : 1 ≤ x) :
    HasSum (fun k : ℕ => (-(1 / x)) ^ (k + 1) * ga ε (k + 1)) (pt ε (1 / x) - 1) := by
  have hx : 0 < x := by linarith
  have a1 : HasSum (fun k : ℕ => (-(1 / x)) ^ k * ga ε k) (pt ε (1 / x)) :=
    (P_summable (ga_summable hε) (by positivity) ((div_le_one hx).2 h1)).hasSum
  have := (hasSum_nat_add_iff' (f := fun k : ℕ => (-(1 / x)) ^ k * ga ε k) 1).2 a1
  simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, ga_zero, one_mul] using this

/-- `Σ_{n ∈ ℤ} (-x)^n e^{-ε n²}` in terms of the partial theta function. -/
theorem theta_hasSum {ε : ℝ} (hε : 0 < ε) {x : ℝ} (h1 : 1 ≤ x) (h2 : exp (-(4 * ε)) * x ≤ 1) :
    HasSum (fun n : ℤ => (-x) ^ n * exp (-(ε * (n : ℝ) ^ 2)))
      (pt ε (1 / x) - x * exp (-ε) + x ^ 2 * exp (-(4 * ε)) * pt ε (exp (-(4 * ε)) * x)) := by
  have p1 := theta_pos_part hε h1 h2
  have p2 := theta_neg_part hε h1
  have e1 : (fun k : ℕ => (-x) ^ k * ga ε k) =
      fun k : ℕ => (-x) ^ ((k : ℕ) : ℤ) * exp (-(ε * (((k : ℕ) : ℤ) : ℝ) ^ 2)) := by
    funext k
    rw [zpow_natCast, Int.cast_natCast, ga]
  have e2 : (fun k : ℕ => (-(1 / x)) ^ (k + 1) * ga ε (k + 1)) =
      fun k : ℕ => (-x) ^ (-((k : ℤ) + 1)) * exp (-(ε * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
    funext k
    have e : (-x) ^ (-((k : ℤ) + 1)) = (-(1 / x)) ^ (k + 1) := by
      rw [zpow_neg, ← inv_zpow, one_div, ← inv_neg]
      exact zpow_natCast (-x)⁻¹ (k + 1)
    rw [e, ga]; congr 3; push_cast; ring
  rw [e1] at p1
  rw [e2] at p2
  have := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => (-x) ^ n * exp (-(ε * (n : ℝ) ^ 2))) p1 p2
  rw [show pt ε (1 / x) - x * exp (-ε) + x ^ 2 * exp (-(4 * ε)) * pt ε (exp (-(4 * ε)) * x) =
    x ^ 2 * exp (-(4 * ε)) * pt ε (exp (-(4 * ε)) * x) + (1 - x * exp (-ε)) + (pt ε (1 / x) - 1)
    by ring]
  exact this

/-- `Σ_{n ∈ ℤ} e^{-(n² - n)} ≤ 6`. -/
theorem sum_pronic : Summable (fun n : ℤ => exp (-((n : ℝ) ^ 2 - n))) ∧
    ∑' n : ℤ, exp (-((n : ℝ) ^ 2 - n)) ≤ 6 := by
  set r := exp (-1) with hr
  have r0 : 0 < r := exp_pos _
  have r1 : r ≤ 0.37 := by
    have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
  have g := hasSum_geometric_of_lt_one r0.le (by linarith : r < 1)
  have g1 : HasSum (fun k : ℕ => exp 1 * r ^ k) (exp 1 * (1 - r)⁻¹) := g.mul_left _
  have g2 : HasSum (fun k : ℕ => exp 1 * r ^ (k + 1)) (exp 1 * (r * (1 - r)⁻¹)) := by
    have := (g.mul_left r).mul_left (exp 1)
    simpa only [pow_succ'] using this
  have hj : HasSum (fun n : ℤ => exp 1 * r ^ n.natAbs)
      (exp 1 * (1 - r)⁻¹ + exp 1 * (r * (1 - r)⁻¹)) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa using g1
    · refine g2.congr_fun fun k => ?_
      congr 2
  have hb : ∀ n : ℤ, exp (-((n : ℝ) ^ 2 - n)) ≤ exp 1 * r ^ n.natAbs := by
    intro n
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact (Int.cast_natCast _).symm
    have h2 : (|n| : ℤ) ≤ n ^ 2 - n + 1 := by
      rcases le_or_gt n 0 with h | h
      · rw [abs_of_nonpos h]; nlinarith
      · rw [abs_of_pos h]; nlinarith [sq_nonneg (n - 1)]
    have h3 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 - n + 1 := by exact_mod_cast h2
    rw [h1]; linarith
  refine ⟨hj.summable.of_nonneg_of_le (fun _ => (exp_pos _).le) hb, ?_⟩
  refine (Summable.tsum_le_tsum hb (hj.summable.of_nonneg_of_le (fun _ => (exp_pos _).le) hb)
    hj.summable).trans ?_
  rw [hj.tsum_eq]
  have he := Real.exp_one_lt_d9
  have : (1 - r)⁻¹ ≤ 1 / 0.63 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  have h5 : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 2.175 := by
    norm_num at this ⊢; nlinarith
  norm_num at he h5 ⊢
  nlinarith [Real.exp_pos 1]

/-- Poisson summation for the alternating theta function. -/
theorem theta_poisson {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ((∑' n : ℤ, (-exp L) ^ n * exp (-(ε * (n : ℝ) ^ 2)) : ℝ) : ℂ) =
      (Real.sqrt (π / ε) : ℂ) * ∑' n : ℤ, Complex.exp (((-(π ^ 2 / ε) * (((n : ℝ) - 1 / 2) ^ 2 -
        (L / (2 * π)) ^ 2) : ℝ) : ℂ) + ((-(π / ε) * ((n : ℝ) - 1 / 2) * L : ℝ) : ℂ) * Complex.I) := by
  have ha : 0 < ((ε / π : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h := Complex.tsum_exp_neg_quadratic ha (((L : ℂ) + π * Complex.I) / (2 * π))
  rw [Complex.ofReal_tsum]
  have e1 : ∀ n : ℤ, (((-exp L) ^ n * exp (-(ε * (n : ℝ) ^ 2)) : ℝ) : ℂ) =
      Complex.exp (-π * ((ε / π : ℝ) : ℂ) * n ^ 2 + 2 * π * (((L : ℂ) + π * Complex.I) / (2 * π)) * n) := by
    intro n
    have : -π * ((ε / π : ℝ) : ℂ) * n ^ 2 + 2 * π * (((L : ℂ) + π * Complex.I) / (2 * π)) * n =
        n * (L + π * Complex.I) + (-(ε * (n : ℂ) ^ 2)) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast; ring_nf
  rw [tsum_congr e1, h]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    rw [show ((π / ε : ℝ) : ℂ) = (((ε / π : ℝ) : ℂ))⁻¹ by push_cast; rw [inv_div]]
    rw [Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact pi_ne_zero.symm), one_div]
    norm_num
  · refine tsum_congr fun n => ?_
    congr 1
    push_cast
    field_simp
    have h3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    ring_nf
    simp only [Complex.I_sq, h3, h4]
    ring_nf

theorem theta_term_norm {ε : ℝ} (L : ℝ) (n : ℤ) :
    ‖Complex.exp (((-(π ^ 2 / ε) * (((n : ℝ) - 1 / 2) ^ 2 -
        (L / (2 * π)) ^ 2) : ℝ) : ℂ) + ((-(π / ε) * ((n : ℝ) - 1 / 2) * L : ℝ) : ℂ) * Complex.I)‖ =
      exp (L ^ 2 / (4 * ε)) * exp (-(π ^ 2 / (4 * ε))) * exp (-(π ^ 2 / ε * ((n : ℝ) ^ 2 - n))) := by
  rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have := pi_ne_zero
  by_cases h : ε = 0
  · simp [h]
  · field_simp; ring

/-- The error `e^{-2/ε}`. -/
def del (ε : ℝ) : ℝ := exp (-(2 / ε))

theorem theta_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x : ℝ} (h1 : 1 ≤ x)
    (h2 : exp (-(4 * ε)) * x ≤ 1) :
    ∑' n : ℤ, (-x) ^ n * exp (-(ε * (n : ℝ) ^ 2)) ≤ del ε := by
  have hx : 0 < x := by linarith
  set L := Real.log x with hL
  have hLx : exp L = x := Real.exp_log hx
  have hL0 : 0 ≤ L := Real.log_nonneg h1
  have hL1 : L ≤ 4 * ε := by
    rw [← Real.exp_le_exp, hLx]
    have := mul_le_mul_of_nonneg_left h2 (exp_pos (4 * ε)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
  have hP := theta_poisson hε L
  rw [hLx] at hP
  obtain ⟨sp, bp⟩ := sum_pronic
  have hB : 1 ≤ π ^ 2 / ε := by
    rw [le_div_iff₀ hε]; nlinarith [Real.pi_gt_three]
  set c := exp (L ^ 2 / (4 * ε)) * exp (-(π ^ 2 / (4 * ε))) with hc
  have hc0 : 0 < c := by positivity
  have hbd : ‖∑' n : ℤ, Complex.exp (((-(π ^ 2 / ε) * (((n : ℝ) - 1 / 2) ^ 2 -
        (L / (2 * π)) ^ 2) : ℝ) : ℂ) + ((-(π / ε) * ((n : ℝ) - 1 / 2) * L : ℝ) : ℂ) * Complex.I)‖ ≤
      c * ∑' n : ℤ, exp (-((n : ℝ) ^ 2 - n)) := by
    refine tsum_of_norm_bounded (sp.hasSum.mul_left c) fun n => ?_
    rw [theta_term_norm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hc0.le
    have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
      have : (0 : ℤ) ≤ n ^ 2 - n := by
        rcases le_or_gt n 0 with h | h <;> nlinarith
      exact_mod_cast this
    nlinarith
  have h4 : ∑' n : ℤ, (-x) ^ n * exp (-(ε * (n : ℝ) ^ 2)) ≤ Real.sqrt (π / ε) * (c * 6) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hP, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left bp hc0.le))
      (Real.sqrt_nonneg _)
  refine h4.trans ?_
  -- numerics
  set y := 1 / ε with hy
  have hy1 : 10 ^ 9 ≤ y := by
    rw [hy, le_div_iff₀ hε]; linarith
  have c1 : exp (L ^ 2 / (4 * ε)) ≤ 2 := by
    have h5 : L ^ 2 / (4 * ε) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h6 : exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h2 : exp (1 / 2) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.2 h5).trans h6
  have c2 : exp (-(π ^ 2 / (4 * ε))) ≤ exp (-(2 / ε)) * exp (-(y / 5)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h8 : π ^ 2 / (4 * ε) = π ^ 2 / 4 * y := by rw [hy]; field_simp
    have h9 : 2 / ε = 2 * y := by rw [hy]; field_simp
    rw [h8, h9]; nlinarith
  have c3 : Real.sqrt (π / ε) ≤ 4 * y := by
    rw [Real.sqrt_le_left (by positivity), show π / ε = π * y by rw [hy]; field_simp]
    nlinarith [Real.pi_le_four]
  have c4 : 48 * y * exp (-(y / 5)) ≤ 1 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 5 by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    nlinarith
  unfold del
  calc Real.sqrt (π / ε) * (c * 6) ≤ 4 * y * ((2 * (exp (-(2 / ε)) * exp (-(y / 5)))) * 6) := by
        rw [hc]; gcongr
    _ = exp (-(2 / ε)) * (48 * y * exp (-(y / 5))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le c4

/-- `p(1) ≥ 1/2`: the alternating theta function is positive at `x = 1`. -/
theorem pt_one {ε : ℝ} (hε : 0 < ε) : 1 / 2 ≤ pt ε 1 := by
  have h1 : exp (-(4 * ε)) * 1 ≤ 1 := by
    rw [mul_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have h := (theta_hasSum hε le_rfl h1).tsum_eq
  have hr := pt_rec hε zero_le_one le_rfl
  have hP := theta_poisson hε 0
  rw [Real.exp_zero] at hP
  have e : ∀ n : ℤ, Complex.exp (((-(π ^ 2 / ε) * (((n : ℝ) - 1 / 2) ^ 2 -
        (0 / (2 * π)) ^ 2) : ℝ) : ℂ) + ((-(π / ε) * ((n : ℝ) - 1 / 2) * 0 : ℝ) : ℂ) * Complex.I) =
      ((exp (-(π ^ 2 / ε) * ((n : ℝ) - 1 / 2) ^ 2) : ℝ) : ℂ) := fun n => by
    push_cast; congr 1; ring
  rw [tsum_congr e, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_inj] at hP
  have h0 : 0 ≤ ∑' n : ℤ, (-1 : ℝ) ^ n * exp (-(ε * (n : ℝ) ^ 2)) := by
    rw [hP]; exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun n => (exp_pos _).le)
  rw [h] at h0
  rw [div_one] at h0
  linarith

end YangMills.TrackBE
