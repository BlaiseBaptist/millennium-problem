import YangMills.TrackY.Lagrange
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Track Y: a two-constants theorem with the small set a real interval

`interval_to_disc`: let `f` be holomorphic on the disc `|z − c| < R'` (`c` real) with `|f| ≤ M`
there, and `|f| ≤ M e^{−s}` on the real interval `[c − R/32, c]`, where `R < R'`. Then
`|f| ≤ M e^{2 − s/4}` on the whole disc `|z − c| ≤ R/32`, in particular on `[c, c + R/32]`.

Proof: Taylor polynomial of degree `n = ⌊s/4⌋` at `c` (Cauchy estimates), then Lagrange
interpolation of that polynomial at `n + 1` nodes of the interval (`lagrange_bound_exp`).
-/

set_option autoImplicit false

open Finset Polynomial Metric

namespace YangMills.TrackY

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem exp_one_sq_le : Real.exp 1 * Real.exp 1 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- The arithmetic at the end of `interval_to_disc`. -/
theorem numeric {M s : ℝ} {n : ℕ} (hM : 0 ≤ M) (hn1 : (n : ℝ) ≤ s / 4) (hn2 : s / 4 < n + 1) :
    M * (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹
      + (M * Real.exp (-s) + M * (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹)
        * (4 ^ n * Real.exp (n + 1)) ≤ M * Real.exp (2 - s / 4) := by
  have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hem : 0 < Real.exp (-1) := Real.exp_pos _
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  -- (i) `(1/32)^n ≤ e^{-n}`
  have hi : ((1 : ℝ) / 32) ^ n ≤ Real.exp (-(n : ℝ)) := by
    have : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    nlinarith
  -- (ii) `(1/32)^n 4^n e^n ≤ e^{-n}`
  have hii : ((1 : ℝ) / 32) ^ n * 4 ^ n * Real.exp n ≤ Real.exp (-(n : ℝ)) := by
    have e1 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have e2 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e1, e2, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have := exp_one_sq_le
    nlinarith
  -- (iii) `4^n ≤ e^{2n}`
  have hiii : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
    have : Real.exp (2 * (n : ℝ)) = Real.exp 2 ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) four_le_exp_two n
  set x := Real.exp (1 - s / 4) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hnx : Real.exp (-(n : ℝ)) ≤ x := Real.exp_le_exp.2 (by linarith)
  have hsplit : Real.exp ((n : ℝ) + 1) = Real.exp n * Real.exp 1 := Real.exp_add _ _
  have hA : Real.exp (-s) * (4 ^ n * Real.exp (n + 1)) ≤ x := by
    calc Real.exp (-s) * (4 ^ n * Real.exp (n + 1))
        ≤ Real.exp (-s) * (Real.exp (2 * n) * Real.exp (n + 1)) := by gcongr
      _ = Real.exp (-s + 2 * n + (n + 1)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ x := Real.exp_le_exp.2 (by linarith)
  have hB : ((1 : ℝ) / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹ ≤ x / 31 := by
    have : ((1 : ℝ) / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹ = (1 / 32) ^ n / 31 := by
      rw [pow_succ]; norm_num; ring
    rw [this]
    exact div_le_div_of_nonneg_right (hi.trans hnx) (by norm_num)
  have hC : ((1 : ℝ) / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹ * (4 ^ n * Real.exp (n + 1))
      ≤ 3 * x / 31 := by
    have : ((1 : ℝ) / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹ * (4 ^ n * Real.exp (n + 1))
        = ((1 / 32) ^ n * 4 ^ n * Real.exp n) * Real.exp 1 / 31 := by
      rw [pow_succ, hsplit]; norm_num; ring
    rw [this]
    have h5 : (1 / 32 : ℝ) ^ n * 4 ^ n * Real.exp n * Real.exp 1 ≤ x * 3 :=
      mul_le_mul (hii.trans hnx) h3 (Real.exp_pos _).le hx0.le
    linarith
  have hfin : Real.exp (2 - s / 4) = x * Real.exp 1 := by
    rw [hx, ← Real.exp_add]; congr 1; ring
  rw [hfin]
  have key : (1 / 32 : ℝ) ^ (n + 1) * (1 - 1 / 32)⁻¹
      + (Real.exp (-s) + (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹) * (4 ^ n * Real.exp (n + 1))
      ≤ x * Real.exp 1 := by nlinarith
  calc M * (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹
        + (M * Real.exp (-s) + M * (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹)
          * (4 ^ n * Real.exp (n + 1))
      = M * ((1 / 32 : ℝ) ^ (n + 1) * (1 - 1 / 32)⁻¹
        + (Real.exp (-s) + (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹) * (4 ^ n * Real.exp (n + 1))) := by
        ring
    _ ≤ M * (x * Real.exp 1) := mul_le_mul_of_nonneg_left key hM

/-- **Two constants, real interval version.** -/
theorem interval_to_disc {f : ℂ → ℂ} {c R R' M s : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) R')) (hM : ∀ z ∈ ball (c : ℂ) R', ‖f z‖ ≤ M)
    (hε : ∀ t : ℝ, c - R / 32 ≤ t → t ≤ c → ‖f t‖ ≤ M * Real.exp (-s))
    (z : ℂ) (hz : ‖z - (c : ℂ)‖ ≤ R / 32) : ‖f z‖ ≤ M * Real.exp (2 - s / 4) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self (hR.trans hRR')))
  have hball : ∀ w : ℂ, ‖w - (c : ℂ)‖ ≤ R / 32 → w ∈ ball (c : ℂ) R' := fun w hw => by
    rw [mem_ball_iff_norm]; linarith
  rcases lt_or_ge s 0 with hs | hs
  · refine (hM z (hball z hz)).trans ?_
    have : 1 ≤ Real.exp (2 - s / 4) := Real.one_le_exp (by linarith)
    nlinarith
  set n : ℕ := ⌊s / 4⌋₊ with hn
  have hn1 : (n : ℝ) ≤ s / 4 := Nat.floor_le (by linarith)
  have hn2 : s / 4 < n + 1 := Nat.lt_floor_add_one _
  set a : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c with ha
  have hdc : DiffContOnCl ℂ f (ball (c : ℂ) R) :=
    hf.diffContOnCl_ball (closedBall_subset_ball hRR')
  have hcoef : ∀ k, ‖a k‖ ≤ M / R ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdc
      (C := M) fun w hw => hM w (by
        rw [mem_sphere_iff_norm] at hw; rw [mem_ball_iff_norm, hw]; exact hRR')
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    simp only [ha, norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hfac]
    calc ‖iteratedDeriv k f c‖ ≤ k.factorial * M / R ^ k := h
      _ = k.factorial * (M / R ^ k) := by ring
  set P : ℂ[X] := ∑ k ∈ range (n + 1), C (a k) * (X - C (c : ℂ)) ^ k with hP
  have hdeg : P.degree < (n + 1 : ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k hk => ?_)
    have hk' : k < n + 1 := mem_range.1 hk
    calc (C (a k) * (X - C (c : ℂ)) ^ k).degree
        ≤ (C (a k)).degree + ((X - C (c : ℂ)) ^ k).degree := degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) := by
          refine add_le_add degree_C_le ((degree_pow_le _ _).trans ?_)
          rw [degree_X_sub_C]; simp
      _ = (k : WithBot ℕ) := zero_add _
      _ < (n + 1 : ℕ) := by exact_mod_cast hk'
  have hevalP : ∀ w : ℂ, P.eval w = ∑ k ∈ range (n + 1), a k * (w - c) ^ k := fun w => by
    simp [hP, eval_finsetSum]
  set τ : ℝ := M * (1 / 32) ^ (n + 1) * (1 - 1 / 32)⁻¹ with hτ
  -- Taylor remainder on the small disc
  have htail : ∀ w : ℂ, ‖w - (c : ℂ)‖ ≤ R / 32 → ‖f w - P.eval w‖ ≤ τ := by
    intro w hw
    have hsum := Complex.hasSum_taylorSeries_on_ball hf (hball w hw)
    have hsum' : HasSum (fun k : ℕ => a k * (w - c) ^ k) (f w) := by
      have e : (fun k : ℕ => a k * (w - c) ^ k)
          = fun k : ℕ => (k.factorial : ℂ)⁻¹ • (w - c) ^ k • iteratedDeriv k f c := by
        funext k
        simp only [ha, smul_eq_mul]; ring
      rw [e]; exact hsum
    have hshift := (hasSum_nat_add_iff' (n + 1)).2 hsum'
    rw [← hevalP] at hshift
    have hgeo : HasSum (fun k : ℕ => M * (1 / 32) ^ (n + 1) * (1 / 32 : ℝ) ^ k) τ :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hshift.norm_le_of_bounded hgeo fun k => ?_
    rw [norm_mul, norm_pow]
    have hRk : (0 : ℝ) < R ^ (k + (n + 1)) := pow_pos hR _
    calc ‖a (k + (n + 1))‖ * ‖w - (c : ℂ)‖ ^ (k + (n + 1))
        ≤ M / R ^ (k + (n + 1)) * (R / 32) ^ (k + (n + 1)) :=
          mul_le_mul (hcoef _) (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
            (by positivity)
      _ = M * (1 / 32) ^ (n + 1) * (1 / 32 : ℝ) ^ k := by
          have e : (1 / 32 : ℝ) ^ (n + 1) * (1 / 32 : ℝ) ^ k = 1 / 32 ^ (k + (n + 1)) := by
            rw [← pow_add, one_div_pow, add_comm]
          rw [mul_assoc, e, div_pow]
          field_simp
  have hρ : 0 < R / 32 := by positivity
  have hnodes : ∀ j ∈ range (n + 1),
      ‖P.eval ((c + -(R / 32 / (n + 1)) * j : ℝ) : ℂ)‖ ≤ M * Real.exp (-s) + τ := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hnp : (0 : ℝ) < n + 1 := by positivity
    set t : ℝ := c + -(R / 32 / (n + 1)) * j with ht
    have h0 : 0 ≤ R / 32 / (n + 1) * j := by positivity
    have h1 : R / 32 / (n + 1) * j ≤ R / 32 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnp]; nlinarith
    have htc : t ≤ c := by rw [ht]; linarith
    have htc' : c - R / 32 ≤ t := by rw [ht]; linarith
    have hnt : ‖(t : ℂ) - (c : ℂ)‖ ≤ R / 32 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have := htail t hnt
    calc ‖P.eval (t : ℂ)‖ = ‖f t - (f t - P.eval (t : ℂ))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f t‖ + ‖f t - P.eval (t : ℂ)‖ := norm_sub_le _ _
      _ ≤ M * Real.exp (-s) + τ := add_le_add (hε t htc' htc) this
  have hPz := lagrange_bound_exp n P hdeg hρ hnodes z hz
  calc ‖f z‖ = ‖(f z - P.eval z) + P.eval z‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - P.eval z‖ + ‖P.eval z‖ := norm_add_le _ _
    _ ≤ τ + (M * Real.exp (-s) + τ) * (4 ^ n * Real.exp (n + 1)) := add_le_add (htail z hz) hPz
    _ ≤ M * Real.exp (2 - s / 4) := numeric hM0 hn1 hn2

end YangMills.TrackY

#print axioms YangMills.TrackY.interval_to_disc
