import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Track D (ii): scalar inequalities behind the constant `√3/6`
-/

set_option autoImplicit false

namespace YangMills.TrackD

open Real

theorem le_cosh (y : ℝ) : 1 + y ^ 2 / 2 + y ^ 4 / 24 ≤ cosh y := by
  have h := sum_le_hasSum (Finset.range 3) (fun n _ => by
    rw [pow_mul]; positivity) (Real.hasSum_cosh y)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem le_mul_sinh (y : ℝ) : y ^ 2 + y ^ 4 / 6 + y ^ 6 / 120 ≤ y * sinh y := by
  have h := sum_le_hasSum (Finset.range 3) (fun n _ => by
    rw [show y * (y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
      = (y ^ 2) ^ (n + 1) / ((2 * n + 1).factorial : ℝ) by ring]
    positivity) ((Real.hasSum_sinh y).mul_left y)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Taylor bound for `cosh` on `[-1, 1]`. -/
theorem cosh_le_small {x : ℝ} (hx : |x| ≤ 1) :
    cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 24 + 7 / 4320 * x ^ 6 := by
  have h1 := (abs_le.1 (Real.exp_bound hx (n := 6) (by norm_num))).2
  have h2 := (abs_le.1 (Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 6) (by norm_num))).2
  have h3 : |x| ^ 6 = x ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, pow_mul]
  rw [abs_neg] at h2
  rw [h3] at h1 h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [Real.cosh_eq]
  nlinarith [h1, h2]

theorem cosh_le6 {y : ℝ} (hy : y ^ 2 ≤ 3) :
    cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 600 := by
  have h1 : cosh y = 2 * cosh (y / 2) ^ 2 - 1 := by
    have h := Real.cosh_two_mul (y / 2)
    have h2 := Real.cosh_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h
    linarith
  have h2 := cosh_le_small (x := y / 2) (by
    apply abs_le_of_sq_le_sq' _ (by norm_num) |> abs_le.2
    nlinarith)
  set w := (y / 2) ^ 2 with hw
  have hw0 : 0 ≤ w := sq_nonneg _
  have hw1 : 0 ≤ 3 / 4 - w := by rw [hw]; linarith
  have e4 : (y / 2) ^ 4 = w ^ 2 := by rw [hw]; ring
  have e6 : (y / 2) ^ 6 = w ^ 3 := by rw [hw]; ring
  rw [e4, e6] at h2
  have h3 := pow_le_pow_left₀ (Real.cosh_pos (y / 2)).le h2 2
  have g2 : y ^ 2 = 4 * w := by rw [hw]; ring
  have g4 : y ^ 4 = 16 * w ^ 2 := by rw [hw]; ring
  have g6 : y ^ 6 = 64 * w ^ 3 := by rw [hw]; ring
  have k3 := pow_nonneg hw0 3
  have k4 : w ^ 4 ≤ 3 / 4 * w ^ 3 := by nlinarith
  have k5 : w ^ 5 ≤ 3 / 4 * w ^ 4 := by nlinarith [pow_nonneg hw0 4]
  have k6 : w ^ 6 ≤ 3 / 4 * w ^ 5 := by nlinarith [pow_nonneg hw0 5]
  have ex : (1 + w / 2 + w ^ 2 / 24 + 7 / 4320 * w ^ 3) ^ 2
      = 1 + w + w ^ 2 / 3 + (1 / 24 + 7 / 2160) * w ^ 3 + (1 / 576 + 7 / 4320) * w ^ 4
        + 7 / 51840 * w ^ 5 + (7 / 4320) ^ 2 * w ^ 6 := by ring
  rw [ex] at h3
  rw [h1, g2, g4, g6]
  linarith

theorem cosh_le {y : ℝ} (hy : y ^ 2 ≤ 3) : cosh y ≤ 1 + 13 / 20 * y ^ 2 := by
  have h := cosh_le6 hy
  have h2 := sq_nonneg y
  have h4 : y ^ 4 ≤ 3 * y ^ 2 := by nlinarith
  have h6 : y ^ 6 ≤ 3 * y ^ 4 := by nlinarith [pow_nonneg h2 2]
  linarith

/-- Even part of `(1 − y/4)² e^y`. -/
theorem even_part_le {y : ℝ} (hy : y ^ 2 ≤ 3) :
    (1 + y ^ 2 / 16) * cosh y - y * sinh y / 2 ≤ 1 + y ^ 2 / 16 - y ^ 4 / 120 := by
  have h := mul_le_mul_of_nonneg_left (cosh_le6 hy) (by positivity : 0 ≤ 1 + y ^ 2 / 16)
  have h2 := le_mul_sinh y
  have h6 : y ^ 6 ≤ 3 * y ^ 4 := by nlinarith [pow_nonneg (sq_nonneg y) 2]
  have h8 : y ^ 8 ≤ 3 * y ^ 6 := by nlinarith [pow_nonneg (sq_nonneg y) 3]
  have h4 : 0 ≤ y ^ 4 := by positivity
  nlinarith

/-! Positivity certificates in the Bernstein basis of `[0, 3]`. -/

theorem cert_r1 {k : ℝ} (h0 : 0 ≤ k) (h3 : 0 ≤ 3 - k) :
    0 ≤ (1273/23040) * k ^ 0 + (-18601/1152000) * k ^ 1 + (-13/184320) * k ^ 2 + (2989/36864000) * k ^ 3 + (43/73728000) * k ^ 4 + (-19/55296000) * k ^ 5 + (1/106168320) * k ^ 6 := by
  have h : (1273/23040) * k ^ 0 + (-18601/1152000) * k ^ 1 + (-13/184320) * k ^ 2 + (2989/36864000) * k ^ 3 + (43/73728000) * k ^ 4 + (-19/55296000) * k ^ 5 + (1/106168320) * k ^ 6
      = (1273/16796160) * (k ^ 0 * (3 - k) ^ 6) + (36233/93312000) * (k ^ 1 * (3 - k) ^ 5) + (180001/223948800) * (k ^ 2 * (3 - k) ^ 4) + (22866143/26873856000) * (k ^ 3 * (3 - k) ^ 3) + (2844109/5971968000) * (k ^ 4 * (3 - k) ^ 2) + (573539/4478976000) * (k ^ 5 * (3 - k) ^ 1) + (2458589/214990848000) * (k ^ 6 * (3 - k) ^ 0) := by ring
  rw [h]; positivity

theorem cert_r0 {k : ℝ} (h0 : 0 ≤ k) (h3 : 0 ≤ 3 - k) :
    0 ≤ (42091/921600) * k ^ 0 + (-30277/2560000) * k ^ 1 + (-37651/46080000) * k ^ 2 + (88231/2211840000) * k ^ 3 + (531/163840000) * k ^ 4 + (-1111/8847360000) * k ^ 5 + (1/2123366400) * k ^ 6 := by
  have h : (42091/921600) * k ^ 0 + (-30277/2560000) * k ^ 1 + (-37651/46080000) * k ^ 2 + (88231/2211840000) * k ^ 3 + (531/163840000) * k ^ 4 + (-1111/8847360000) * k ^ 5 + (1/2123366400) * k ^ 6
      = (42091/671846400) * (k ^ 0 * (3 - k) ^ 6) + (1832057/5598720000) * (k ^ 1 * (3 - k) ^ 5) + (7684867/11197440000) * (k ^ 2 * (3 - k) ^ 4) + (390969823/537477120000) * (k ^ 3 * (3 - k) ^ 3) + (28472539/71663616000) * (k ^ 4 * (3 - k) ^ 2) + (69733363/716636160000) * (k ^ 5 * (3 - k) ^ 1) + (4891379/859963392000) * (k ^ 6 * (3 - k) ^ 0) := by ring
  rw [h]; positivity

theorem cert_fac {k : ℝ} (h0 : 0 ≤ k) (h3 : 0 ≤ 3 - k) :
    0 ≤ (1201/2304) * k ^ 0 + (167/57600) * k ^ 1 + (-307/230400) * k ^ 2 + (11/5529600) * k ^ 3 + (47/11059200) * k ^ 4 + (-13/29491200) * k ^ 5 + (1/84934656) * k ^ 6 := by
  have h : (1201/2304) * k ^ 0 + (167/57600) * k ^ 1 + (-307/230400) * k ^ 2 + (11/5529600) * k ^ 3 + (47/11059200) * k ^ 4 + (-13/29491200) * k ^ 5 + (1/84934656) * k ^ 6
      = (1201/1679616) * (k ^ 0 * (3 - k) ^ 6) + (60217/13996800) * (k ^ 1 * (3 - k) ^ 5) + (66991/6220800) * (k ^ 2 * (3 - k) ^ 4) + (19288003/1343692800) * (k ^ 3 * (3 - k) ^ 3) + (1925417/179159040) * (k ^ 4 * (3 - k) ^ 2) + (10236289/2388787200) * (k ^ 5 * (3 - k) ^ 1) + (4891033/6879707136) * (k ^ 6 * (3 - k) ^ 0) := by ring
  rw [h]; positivity

theorem cert_E {k : ℝ} (h0 : 0 ≤ k) (h3 : 0 ≤ 3 - k) :
    0 ≤ (13/80) * k ^ 0 + (13/1920) * k ^ 1 + (-13/23040) * k ^ 2 + (-13/368640) * k ^ 3 + (13/8847360) * k ^ 4 := by
  have h : (13/80) * k ^ 0 + (13/1920) * k ^ 1 + (-13/23040) * k ^ 2 + (-13/368640) * k ^ 3 + (13/8847360) * k ^ 4
      = (13/6480) * (k ^ 0 * (3 - k) ^ 4) + (143/17280) * (k ^ 1 * (3 - k) ^ 3) + (2639/207360) * (k ^ 2 * (3 - k) ^ 2) + (637/73728) * (k ^ 3 * (3 - k) ^ 1) + (57967/26542080) * (k ^ 4 * (3 - k) ^ 0) := by ring
  rw [h]; positivity

/-- `1 + k/8 + k²/192`, a lower bound for the partition function at `|a|² = k`. -/
noncomputable def zD (k : ℝ) : ℝ := 1 + k / 8 + k ^ 2 / 192

/-- Weight of the arithmetic–geometric step. -/
noncomputable def rh (k : ℝ) : ℝ := 1 - k / 24

/-- Upper bound for the gradient moment. -/
noncomputable def v0 (k q : ℝ) : ℝ :=
  3 / 4 + (5 * k - 2 * q) / 384 - (7 * k ^ 2 - 4 * q * k) / 7680

/-- Upper bound for the residual moment, with `L` the absorbed coefficient. -/
noncomputable def tq (k q L : ℝ) : ℝ :=
  ((4 * q * k + k ^ 2) / 64 + L ^ 2 / 4 - q * L / 2 + L * (2 * q + k) / 12)
    + 13 / 20 * (q * k ^ 2 / 8 + (6 * q * k ^ 2 + k ^ 3) / 128 + L ^ 2 * (2 * q + k) / 24
      - 10 * q * k ^ 2 / 64 - q * k * L / 4 + L * (4 * q * k + k ^ 2) / 32)

noncomputable def bB (k q : ℝ) : ℝ :=
  (6 + q / 2) * rh k * zD k - 4 * v0 k q - 3 * rh k ^ 2 * zD k

theorem bB_nonneg {k q : ℝ} (hq : 0 ≤ q) (hqk : q ≤ k) (hk : k ≤ 3) : 0 ≤ bB k q := by
  have hk0 : 0 ≤ k := hq.trans hqk
  have hm : 0 ≤ 3 - k := by linarith
  have e : bB k q = k * (31 / 96 - k ^ 2 / 1536 - k ^ 3 / 36864) + 9 / 640 * k ^ 2
      + q * (25 / 48 - k ^ 3 / 9216) + 19 / 480 * (k * q) := by
    unfold bB rh zD v0; ring
  have h2 : k ^ 2 ≤ 9 := by nlinarith
  have h3 : k ^ 3 ≤ 27 := by nlinarith
  rw [e]
  have a1 : 0 ≤ 31 / 96 - k ^ 2 / 1536 - k ^ 3 / 36864 := by linarith
  have a2 : 0 ≤ 25 / 48 - k ^ 3 / 9216 := by linarith
  positivity

/-- The polynomial inequality that closes the estimate at `|a|² = k ≤ 3`, `q = ⟨a,e⟩² ≤ k`. -/
theorem poly_cert {k q : ℝ} (hq : 0 ≤ q) (hqk : q ≤ k) (hk : k ≤ 3) :
    3 * zD k * rh k ^ 2 * tq k q q ≤ bB k q ^ 2 := by
  have hk0 : 0 ≤ k := hq.trans hqk
  have hm : 0 ≤ 3 - k := by linarith
  have hd : 0 ≤ k - q := by linarith
  have h0 := mul_nonneg (sq_nonneg k) (cert_r0 hk0 hm)
  have h1 := mul_nonneg (mul_nonneg hk0 hq) (cert_r1 hk0 hm)
  have h2 := mul_nonneg (sq_nonneg (q - 3 / 20 * k))
    (add_nonneg (cert_fac hk0 hm) (mul_nonneg (cert_E hk0 hm) hd))
  have h3 := add_nonneg (add_nonneg h0 h1) h2
  refine sub_nonneg.1 (h3.trans (le_of_eq ?_))
  unfold bB tq rh zD v0
  ring

end YangMills.TrackD
