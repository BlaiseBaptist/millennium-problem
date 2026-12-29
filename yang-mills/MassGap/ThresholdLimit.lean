import MassGap.ThresholdModel

/-! # The box test cannot have a threshold of 0.19 or more

**The mass gap is not proved.** The function `W` of `ThresholdModel.lean` has all the properties that the descent uses, without any error. This file bounds its defect at every size.

* `W_defect_ge`: at every size `s ≥ 1` the defect is at least `0.12`. So it never decays;
* `W_defect_le`: at every size `s ≥ 4096` the defect is at most `0.19`;
* `no_threshold`: so no box test on `L × (2 L)³` with the threshold `0.19` or more can give decay, if it uses only `Near` or `Twisted`. This holds for every group of fluxes.

The present threshold is `0.05`. A gain of a factor of four is impossible with these properties. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Threshold
open Real Finset Syl
open CoverSeed (Twisted zeroClass)

/-! ## The energies from below -/

theorem cosh_small {y : ℝ} (h : y ^ 2 / 2 ≤ 1) : cosh y ≤ 1 + y ^ 2 / 2 + (y ^ 2 / 2) ^ 2 := by
  have z0 : 0 ≤ y ^ 2 / 2 := by positivity
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := y ^ 2 / 2) (by rwa [abs_of_nonneg z0]))).2
  linarith [cosh_le_exp_half_sq y]

theorem le_en {b c d : ℕ} {x : ℕ × ℕ × ℕ} {y : ℝ} (y0 : 0 ≤ y) (h : cosh y ≤ 1 + (gapc b x.1 + gapc c x.2.1 + gapc d x.2.2)) : y ≤ en b c d x := by
  rw [← cosh_en, cosh_le_cosh, abs_of_nonneg y0, abs_of_nonneg (en_nonneg b c d x)] at h
  exact h

/-- The momentum. -/
def mom (s j : ℕ) : ℝ := (2 * j + 1) * π / (4 * s)

theorem gapc_mom (s j : ℕ) : gapc (2 * s) j = 1 - cos (mom s j) := by
  unfold gapc mom; push_cast; congr 3; ring

theorem mom_pos {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : 0 < mom s j := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  unfold mom; positivity

theorem mom_le {s j : ℕ} (hs : 1 ≤ s) (hj : j < 2 * s) : mom s j ≤ π := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  unfold mom
  rw [div_le_iff₀ (by positivity)]
  have : (2 * j + 1 : ℝ) ≤ 4 * s := by exact_mod_cast (by omega : 2 * j + 1 ≤ 4 * s)
  nlinarith [pi_pos]

theorem mul_mom {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : 2 * s * mom s j = (2 * j + 1) * (π / 2) := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  unfold mom; field_simp; ring

/-- Small momenta: the energy is nearly the length of the momentum. -/
theorem en_small {s : ℕ} (hs : 1 ≤ s) {x : ℕ × ℕ × ℕ} (sm : mom s x.1 + mom s x.2.1 + mom s x.2.2 ≤ 0.0346) {y : ℝ} (y0 : 0 ≤ y)
    (hy : y ^ 2 ≤ 0.998 * (mom s x.1 ^ 2 + mom s x.2.1 ^ 2 + mom s x.2.2 ^ 2)) : y ≤ en (2 * s) (2 * s) (2 * s) x := by
  have p1 := mom_pos hs x.1
  have p2 := mom_pos hs x.2.1
  have p3 := mom_pos hs x.2.2
  have c : ∀ p : ℝ, 0 < p → p ≤ 0.0346 → 0.4999 * p ^ 2 ≤ 1 - cos p := fun p h0 h1 => by
    have := (abs_le.1 (cos_bound (x := p) (by rw [abs_of_pos h0]; linarith))).2
    rw [abs_of_pos h0] at this
    have : p ^ 2 ≤ 0.0012 := by nlinarith
    have : p ^ 4 ≤ 0.0012 * p ^ 2 := by nlinarith [sq_nonneg p]
    linarith [sq_nonneg p]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = mom s x.1 ^ 2 + mom s x.2.1 ^ 2 + mom s x.2.2 ^ 2 := ⟨_, rfl⟩
  have Q1 : Q ≤ 0.0012 := by rw [hQ]; nlinarith [mul_pos p1 p2, mul_pos p1 p3, mul_pos p2 p3]
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at hy
  refine le_en y0 ((cosh_small (by linarith)).trans ?_)
  rw [gapc_mom, gapc_mom, gapc_mom]
  have a1 := c _ p1 (by linarith)
  have a2 := c _ p2 (by linarith)
  have a3 := c _ p3 (by linarith)
  have : (y ^ 2 / 2) ^ 2 ≤ 0.0006 * (y ^ 2 / 2) := by nlinarith [sq_nonneg y]
  linarith

/-- All momenta: a crude bound. -/
theorem en_crude {s : ℕ} (hs : 1 ≤ s) {x : ℕ × ℕ × ℕ} (h1 : x.1 < 2 * s) (h2 : x.2.1 < 2 * s) (h3 : x.2.2 < 2 * s) :
    0.1443 * (mom s x.1 + mom s x.2.1 + mom s x.2.2) ≤ en (2 * s) (2 * s) (2 * s) x := by
  have p1 := mom_pos hs x.1
  have p2 := mom_pos hs x.2.1
  have p3 := mom_pos hs x.2.2
  have q1 := mom_le hs h1
  have q2 := mom_le hs h2
  have q3 := mom_le hs h3
  have pi1 := pi_lt_d2
  have c : ∀ p : ℝ, 0 < p → p ≤ π → 0.2 * p ^ 2 ≤ 1 - cos p := fun p h0 h1 => by
    have := cos_le_one_sub_mul_cos_sq (x := p) (by rwa [abs_of_pos h0])
    have : 0.2 ≤ 2 / π ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [pi_pos]
    nlinarith [sq_nonneg p]
  have a1 := c _ p1 q1
  have a2 := c _ p2 q2
  have a3 := c _ p3 q3
  obtain ⟨u, hu⟩ : ∃ u, u = mom s x.1 + mom s x.2.1 + mom s x.2.2 := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 9.45 := by rw [hu]; linarith
  have uQ : u ^ 2 ≤ 3 * (mom s x.1 ^ 2 + mom s x.2.1 ^ 2 + mom s x.2.2 ^ 2) := by
    rw [hu]; nlinarith [sq_nonneg (mom s x.1 - mom s x.2.1), sq_nonneg (mom s x.1 - mom s x.2.2), sq_nonneg (mom s x.2.1 - mom s x.2.2)]
  rw [← hu]
  have uu : u ^ 2 ≤ 89.4 := by nlinarith
  have z : (0.1443 * u) ^ 2 / 2 ≤ 1 := by nlinarith
  refine le_en (by positivity) ((cosh_small z).trans ?_)
  rw [gapc_mom, gapc_mom, gapc_mom]
  have : ((0.1443 * u) ^ 2 / 2) ^ 2 ≤ 1 * ((0.1443 * u) ^ 2 / 2) := by
    rw [sq ((0.1443 * u) ^ 2 / 2)]; exact mul_le_mul_of_nonneg_right z (by positivity)
  nlinarith

/-! ## Numbers -/

theorem num1 : exp (-0.9055) ≤ 0.4044 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9055) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [exp_neg]
  refine (inv_anti₀ (by norm_num) (show (2.4728 : ℝ) ≤ _ by norm_num at h ⊢; linarith)).trans (by norm_num)

theorem num2 : exp (-5.19) ≤ 0.0056 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.19) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e1 := exp_one_gt_d9
  have e5 : exp 5.19 = exp 1 ^ 5 * exp 0.19 := by rw [← exp_nat_mul, ← exp_add]; norm_num
  have : (178.6 : ℝ) ≤ exp 5.19 := by
    rw [e5]
    calc (178.6 : ℝ) ≤ 2.718 ^ 5 * 1.209 := by norm_num
      _ ≤ _ := by gcongr <;> norm_num at * <;> linarith
  rw [exp_neg]
  exact (inv_anti₀ (by norm_num) this).trans (by norm_num)

theorem num3 : exp (-0.11) ≤ 0.897 := by
  have h := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.11)
  rw [exp_neg]
  refine (inv_anti₀ (by norm_num) (show (1.11605 : ℝ) ≤ _ by norm_num at h ⊢; linarith)).trans (by norm_num)

theorem num4 : exp (-20) ≤ 1 / 1000000 := by
  have e1 := exp_one_gt_d9
  have : (1000000 : ℝ) ≤ exp 20 := by
    rw [show exp 20 = exp 1 ^ 20 by rw [← exp_nat_mul]; norm_num]
    calc (1000000 : ℝ) ≤ 2.7 ^ 20 := by norm_num
      _ ≤ _ := by gcongr; linarith
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) this

theorem num5 : (0.065 : ℝ) ≤ exp (-2.73) := by
  have e1 := exp_one_lt_d9
  have h := exp_bound_div_one_sub_of_interval (x := 0.01) (by norm_num) (by norm_num)
  have e : exp 2.73 = exp 1 ^ 2 * (exp 1 * exp (-0.27)) := by rw [← exp_nat_mul, ← exp_add, ← exp_add]; norm_num
  have g : exp (-0.27) ≤ 0.7644 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.27) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [exp_neg]
    refine (inv_anti₀ (by norm_num) (show (1.3097 : ℝ) ≤ _ by norm_num at h ⊢; linarith)).trans (by norm_num)
  have : exp 2.73 ≤ 15.38 := by
    rw [e]
    calc _ ≤ (2.7183 : ℝ) ^ 2 * (2.7183 * 0.7644) := by gcongr <;> linarith
      _ ≤ _ := by norm_num
  rw [exp_neg]
  exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) this)

/-- An upper bound for `phi` of second order. -/
theorem phi_le {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1 / 4) : phi B ≤ 2 * B - 2 * B ^ 2 + B ^ 3 + 4 * B ^ 4 := by
  unfold phi
  have hB : |(-B)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := (abs_le.1 (abs_log_sub_add_sum_range_le hB 3)).2
  simp only [sum_range_succ, sum_range_zero, abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  have q : B ^ (3 + 1) / (1 - B) ≤ 4 / 3 * B ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg h0 4) (by linarith : (0 : ℝ) ≤ 1 - 4 * B)]
  have l : B ^ 2 - B ^ 4 ≤ log (1 + B ^ 2) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + B ^ 2 by positivity)
    refine le_trans ?_ this
    rw [show 1 - (1 + B ^ 2)⁻¹ = B ^ 2 / (1 + B ^ 2) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg h0 6]
  have c3 := pow_nonneg h0 3
  have c4 := pow_nonneg h0 4
  norm_num at h q
  nlinarith

/-! ## The defect never decays -/

/-- **At every size the defect is at least `0.12`.** One mode is enough. -/
theorem W_defect_ge {s : ℕ} (hs : 1 ≤ s) : 0.12 ≤ A4 W s (2 * s) (2 * s) (2 * s) := by
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [defect_eq (by omega)]
  have mem : ((0, 0, 0) : ℕ × ℕ × ℕ) ∈ modes (2 * s) (2 * s) (2 * s) := by simp only [modes, mem_product, mem_range]; omega
  refine le_trans ?_ (single_le_sum (fun x _ => phi_nonneg (exp_pos _).le (exp_le_one_iff.2 ?_)) mem)
  · obtain ⟨E, hE⟩ : ∃ E, E = en (2 * s) (2 * s) (2 * s) (0, 0, 0) := ⟨_, rfl⟩
    have E0 : 0 ≤ E := hE ▸ en_nonneg _ _ _ _
    have up : E ^ 2 / 2 ≤ 3 * (mom s 0 ^ 2 / 2) := by
      have a := cosh_en (2 * s) (2 * s) (2 * s) (0, 0, 0)
      rw [← hE, gapc_mom] at a
      have b := one_sub_sq_div_two_le_cos (x := mom s 0)
      have c : 1 + E ^ 2 / 2 ≤ cosh E := by
        have h1 := self_le_sinh_iff.2 (show 0 ≤ E / 2 by positivity)
        have h2 := cosh_two_mul (E / 2)
        rw [cosh_sq, mul_div_cancel₀ E two_ne_zero] at h2
        nlinarith
      dsimp only at a
      linarith
    have p := mul_mom hs 0
    push_cast at p
    have p0 := mom_pos hs 0
    have sE : 2 * (s * E) ≤ 2.73 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      have pi := pi_lt_d4
      have : (2 * (s * E)) ^ 2 ≤ 3 * (2 * s * mom s 0) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 8 * s ^ 2 by positivity)]
      refine this.trans ?_
      rw [p]; nlinarith [pi_pos]
    have B1 : (0.065 : ℝ) ≤ exp (-(2 * (s * E))) := num5.trans (exp_le_exp.2 (by linarith))
    rw [← hE]
    refine le_trans ?_ (phi_mono (by norm_num) B1 (exp_le_one_iff.2 (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ s) E0; linarith)))
    exact le_trans (by norm_num) (phi_ge_lin (by norm_num) (by norm_num))
  · have := mul_nonneg (by linarith : (0 : ℝ) ≤ s) (en_nonneg (2 * s) (2 * s) (2 * s) x)
    linarith

/-! ## The defect is small -/

theorem geo {X : ℝ} (h0 : 0 ≤ X) (h1 : X < 1) (m : ℕ) : ∑ j ∈ range m, X ^ (2 * j + 1) ≤ X / (1 - X ^ 2) := by
  have h2 : X ^ 2 < 1 := by nlinarith
  have := (summable_geometric_of_lt_one (by positivity) h2).sum_le_tsum (range m) fun j _ => pow_nonneg (sq_nonneg X) j
  rw [tsum_geometric_of_lt_one (by positivity) h2] at this
  rw [div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this h0)
  rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← pow_mul]; ring

/-- The weight of a mode. -/
def wt (X : ℝ) (x : ℕ × ℕ × ℕ) : ℝ := X ^ (2 * x.1 + 1) * (X ^ (2 * x.2.1 + 1) * X ^ (2 * x.2.2 + 1))

theorem sum_wt {X : ℝ} (h0 : 0 ≤ X) (h1 : X < 1) (m : ℕ) : ∑ x ∈ modes m m m, wt X x ≤ (X / (1 - X ^ 2)) ^ 3 := by
  have e : ∑ x ∈ modes m m m, wt X x = (∑ j ∈ range m, X ^ (2 * j + 1)) ^ 3 := by
    unfold modes wt
    simp_rw [sum_product, ← mul_sum, ← sum_mul]; ring
  rw [e]
  exact pow_le_pow_left₀ (sum_nonneg fun j _ => by positivity) (geo h0 h1 m) 3

/-- The number of half waves of a mode. -/
def cnt (x : ℕ × ℕ × ℕ) : ℕ := (2 * x.1 + 1) + ((2 * x.2.1 + 1) + (2 * x.2.2 + 1))

theorem wt_eq (X : ℝ) (x : ℕ × ℕ × ℕ) : wt X x = X ^ cnt x := by unfold wt cnt; rw [← pow_add, ← pow_add]

theorem exp_le_wt {a X : ℝ} (h : exp (-a) ≤ X) (x : ℕ × ℕ × ℕ) : exp (-(a * cnt x)) ≤ wt X x := by
  rw [wt_eq, show -(a * cnt x) = cnt x * -a by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

/-- Every mode. -/
theorem mode_le {s : ℕ} (hs : 4096 ≤ s) {x : ℕ × ℕ × ℕ} (hx : x ∈ modes (2 * s) (2 * s) (2 * s)) :
    exp (-(2 * (s * en (2 * s) (2 * s) (2 * s) x))) ≤ wt 0.4044 x + 1 / 1000000 * wt 0.897 x := by
  have s1 : (4096 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : 1 ≤ s := by omega
  simp only [modes, mem_product, mem_range] at hx
  obtain ⟨u, hu⟩ : ∃ u, u = mom s x.1 + mom s x.2.1 + mom s x.2.2 := ⟨_, rfl⟩
  have p1 := mom_pos h1 x.1
  have p2 := mom_pos h1 x.2.1
  have p3 := mom_pos h1 x.2.2
  have u0 : 0 < u := by rw [hu]; positivity
  have su : 2 * s * u = cnt x * (π / 2) := by
    rw [hu, mul_add, mul_add, mul_mom h1, mul_mom h1, mul_mom h1]; unfold cnt; push_cast; ring
  have pi1 := pi_gt_d4
  have c0 : (0 : ℝ) ≤ cnt x := Nat.cast_nonneg _
  have w1 : 0 ≤ wt 0.4044 x := by unfold wt; positivity
  have w2 : 0 ≤ wt 0.897 x := by unfold wt; positivity
  rcases le_total u 0.0346 with h | h
  · have e := en_small h1 (x := x) (y := 0.5767 * u) (hu ▸ h) (by positivity) (by
      rw [hu]
      nlinarith [sq_nonneg (mom s x.1 - mom s x.2.1), sq_nonneg (mom s x.1 - mom s x.2.2), sq_nonneg (mom s x.2.1 - mom s x.2.2)])
    refine le_trans (exp_le_exp.2 (neg_le_neg ?_)) ((exp_le_wt num1 x).trans (by linarith))
    have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 2 * s by positivity)
    nlinarith
  · have e := en_crude h1 (x := x) hx.1 hx.2.1 hx.2.2
    rw [← hu] at e
    refine le_trans (exp_le_exp.2 (neg_le_neg (?_ : (0.11 : ℝ) * cnt x + 20 ≤ _))) ?_
    · have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 2 * s by positivity)
      have := mul_le_mul s1 h (by norm_num) (by linarith)
      nlinarith
    · rw [neg_add, exp_add, mul_comm]
      have := mul_le_mul num4 (exp_le_wt num3 x) (exp_pos _).le (by norm_num)
      linarith

/-- The first mode and the three next ones, with their true energies. -/
theorem mode_first {s : ℕ} (hs : 4096 ≤ s) {x : ℕ × ℕ × ℕ} {n v : ℝ} (v0 : 0 ≤ v)
    (h1 : mom s x.1 + mom s x.2.1 + mom s x.2.2 ≤ 5 * mom s 0) (h2 : mom s x.1 ^ 2 + mom s x.2.1 ^ 2 + mom s x.2.2 ^ 2 = n * mom s 0 ^ 2)
    (hv : v ^ 2 ≤ 0.998 * n) : exp (-(2 * (s * en (2 * s) (2 * s) (2 * s) x))) ≤ exp (-(v * 1.5707)) := by
  have s1 : (4096 : ℝ) ≤ s := by exact_mod_cast hs
  have p0 := mom_pos (by omega : 1 ≤ s) 0
  have m := mul_mom (by omega : 1 ≤ s) 0
  push_cast at m
  have small : mom s 0 ≤ 0.0004 := by nlinarith [pi_lt_d4]
  have e := en_small (by omega : 1 ≤ s) (x := x) (y := v * mom s 0) (by linarith) (by positivity) (by rw [h2]; nlinarith [sq_nonneg (mom s 0)])
  refine exp_le_exp.2 (neg_le_neg ?_)
  have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 2 * s by positivity)
  have : v * 1.5707 ≤ v * (2 * s * mom s 0) := mul_le_mul_of_nonneg_left (by rw [m]; linarith [pi_gt_d4]) v0
  linarith

theorem mom_one (s : ℕ) : mom s 1 = 3 * mom s 0 := by unfold mom; push_cast; ring

/-- **At every size from `4096` on the defect is at most `0.19`.** The true value is about `0.166`. -/
theorem W_defect_le {s : ℕ} (hs : 4096 ≤ s) : A4 W s (2 * s) (2 * s) (2 * s) ≤ 0.19 := by
  rw [defect_eq (by omega)]
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ × ℕ → ℝ, f = fun x => exp (-(2 * (s * en (2 * s) (2 * s) (2 * s) x))) := ⟨_, rfl⟩
  have fx : ∀ x, exp (-(2 * (s * en (2 * s) (2 * s) (2 * s) x))) = f x := fun x => by rw [hf]
  simp_rw [fx]
  have f0 : ∀ x, 0 ≤ f x := fun x => by rw [hf]; exact (exp_pos _).le
  have all : ∀ x ∈ modes (2 * s) (2 * s) (2 * s), phi (f x) ≤ 2 * (wt 0.4044 x + 1 / 1000000 * wt 0.897 x) := fun x hx =>
    (phi_le_two_mul (f0 x)).trans (mul_le_mul_of_nonneg_left (by rw [hf]; exact mode_le hs hx) (by norm_num))
  have a0 : f (0, 0, 0) ≤ 0.06614 := by
    have := mode_first hs (x := (0, 0, 0)) (n := 3) (v := 1.7303) (by norm_num) (by dsimp only; linarith [mom_pos (by omega : 1 ≤ s) 0]) (by dsimp only; ring) (by norm_num)
    rw [fx] at this
    refine this.trans (le_trans (exp_le_exp.2 (by norm_num : -(1.7303 * 1.5707 : ℝ) ≤ (3 : ℕ) * -0.9055)) ?_)
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le num1 3).trans (by norm_num)
  have b0 : phi (f (0, 0, 0)) ≤ 0.124 :=
    (phi_mono (f0 _) a0 (by norm_num)).trans ((phi_le (by norm_num) (by norm_num)).trans (by norm_num))
  have a1 : ∀ x : ℕ × ℕ × ℕ, x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (0, 0, 1) → phi (f x) ≤ 0.0112 := fun x hx => by
    have h : f x ≤ exp (-(3.31 * 1.5707)) := by
      rw [← fx]
      refine mode_first hs (n := 11) (by norm_num) ?_ ?_ (by norm_num) <;> rcases hx with rfl | rfl | rfl <;> dsimp only <;> rw [mom_one] <;> linarith
    have := h.trans ((exp_le_exp.2 (by norm_num)).trans num2)
    linarith [phi_le_two_mul (f0 x)]
  obtain ⟨J, hJ⟩ : ∃ J, J = modes (2 * s) (2 * s) (2 * s) := ⟨_, rfl⟩
  have mem : ∀ i j k : ℕ, i < 2 → j < 2 → k < 2 → (i, j, k) ∈ J := fun i j k _ _ _ => by rw [hJ]; simp only [modes, mem_product, mem_range]; omega
  have S1 := sum_wt (X := 0.4044) (by norm_num) (by norm_num) (2 * s)
  have S2 := sum_wt (X := 0.897) (by norm_num) (by norm_num) (2 * s)
  rw [← hJ] at all S1 S2 ⊢
  -- take out four modes
  let c : ℕ × ℕ × ℕ → ℝ := fun x => (if x = (0, 0, 0) then 2 * 0.4044 ^ 3 - 0.124 else 0) + ((if x = (1, 0, 0) then 2 * 0.4044 ^ 5 - 0.0112 else 0) +
    ((if x = (0, 1, 0) then 2 * 0.4044 ^ 5 - 0.0112 else 0) + if x = (0, 0, 1) then 2 * 0.4044 ^ 5 - 0.0112 else 0))
  have key : ∀ x ∈ J, phi (f x) + c x ≤ 2 * (wt 0.4044 x + 1 / 1000000 * wt 0.897 x) := fun x hx => by
    have w2 : 0 ≤ wt 0.897 x := by unfold wt; positivity
    by_cases h0 : x = (0, 0, 0)
    · subst h0
      have : wt 0.4044 (0, 0, 0) = 0.4044 ^ 3 := by rw [wt_eq]; rfl
      simp only [c, if_true, Prod.mk.injEq, zero_ne_one, false_and, and_false, if_false, add_zero]
      rw [this]; linarith
    by_cases h1 : x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (0, 0, 1)
    · have b := a1 x h1
      have e : wt 0.4044 x = 0.4044 ^ 5 := by rw [wt_eq]; rcases h1 with rfl | rfl | rfl <;> rfl
      have cx : c x = 2 * 0.4044 ^ 5 - 0.0112 := by rcases h1 with rfl | rfl | rfl <;> simp [c]
      rw [e, cx]; linarith
    · push Not at h1
      have cx : c x = 0 := by simp [c, h0, h1.1, h1.2.1, h1.2.2]
      rw [cx, add_zero]; exact all x hx
  have T := sum_le_sum key
  have C : ∑ x ∈ J, c x = (2 * 0.4044 ^ 3 - 0.124) + ((2 * 0.4044 ^ 5 - 0.0112) + ((2 * 0.4044 ^ 5 - 0.0112) + (2 * 0.4044 ^ 5 - 0.0112))) := by
    simp only [c, sum_add_distrib, sum_ite_eq', mem 0 0 0 (by omega) (by omega) (by omega), mem 1 0 0 (by omega) (by omega) (by omega),
      mem 0 1 0 (by omega) (by omega) (by omega), mem 0 0 1 (by omega) (by omega) (by omega), if_true]
  rw [sum_add_distrib, C, ← mul_sum, sum_add_distrib, ← mul_sum] at T
  norm_num at S1 S2 T ⊢
  linarith

/-! ## No larger threshold -/

/-- **No threshold `θ ≥ 0.19` is possible.** For every finite group of fluxes there are functions with these properties:

* `Twisted` and `Near` hold without error, for all sides;
* at every size `L ≥ 4096` the defect of the class zero on `L × (2 L)³` is at most `0.19`;
* it is at least `0.12` at every size, so there is no decay. -/
theorem no_threshold (A : Type) [AddCommGroup A] [Fintype A] : ∃ Z : (Directions → A) → (Axis → ℕ) → ℝ,
    (∀ lo hi, 1 ≤ lo → Twisted Z 0 lo hi) ∧ (∀ lo hi, FluxSeed.Near (zeroClass Z) 0 lo hi) ∧
    (∀ L, 4096 ≤ L → A4 (zeroClass Z) L (2 * L) (2 * L) (2 * L) ≤ 0.19) ∧ ∀ L, 1 ≤ L → 0.12 ≤ A4 (zeroClass Z) L (2 * L) (2 * L) (2 * L) :=
  ⟨Zm A, fun _ _ h => twisted_W h, fun lo hi => zeroClass_Zm (A := A) ▸ near_W lo hi, fun _ h => zeroClass_Zm (A := A) ▸ W_defect_le h,
    fun _ h => zeroClass_Zm (A := A) ▸ W_defect_ge h⟩

/-- **The descent with the threshold `0.19` is false**, for any lower bound `M` on the size and any rate `r > 0`. `FluxSeed.defect_le` is this statement with `0.05`, `M = 256`
and `r = 1 / 100`. -/
theorem descent_false {θ : ℝ} (hθ : 0.19 ≤ θ) (M : ℕ) {r K : ℝ} (hr : 0 < r) :
    ¬ ∀ (Y : ℕ → ℕ → ℕ → ℕ → ℝ) (lo hi L S : ℕ), FluxSeed.Near Y 0 lo hi → M ≤ L → lo ≤ L → A4 Y L (2 * L) (2 * L) (2 * L) ≤ θ → L ≤ S → 2 * S ≤ hi →
      A4 Y S (2 * S) (2 * S) (2 * S) ≤ K * exp (-(r * (S / L))) := by
  intro h
  obtain ⟨L, hL⟩ : ∃ L, L = max M 4096 := ⟨_, rfl⟩
  have L1 : 4096 ≤ L := hL ▸ le_max_right _ _
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have lim : Filter.Tendsto (fun n : ℕ => K * exp (-(r * (((n + 1) * L : ℕ) / L : ℝ)))) Filter.atTop (nhds (K * 0)) := by
    refine Filter.Tendsto.const_mul K (tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hr ?_))
    have e : (fun n : ℕ => (((n + 1) * L : ℕ) / L : ℝ)) = fun n : ℕ => (n : ℝ) + 1 := by funext n; push_cast; field_simp
    rw [e]; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (show (0 : ℝ) < 0.12 by norm_num)).exists
  have a := h W 1 (2 * ((n + 1) * L)) L ((n + 1) * L) (near_W _ _) (hL ▸ le_max_left _ _) (by omega) ((W_defect_le L1).trans hθ)
    (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have b := W_defect_ge (s := (n + 1) * L) (Nat.mul_pos (by omega) (by omega))
  linarith

end YangMills.Threshold

#print axioms YangMills.Threshold.no_threshold
#print axioms YangMills.Threshold.descent_false
#print axioms YangMills.Threshold.W_defect_le
#print axioms YangMills.Threshold.W_defect_ge
