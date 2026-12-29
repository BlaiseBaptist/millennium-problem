import YangMills.TrackHE.Hk

/-!
# Track HE, part 5: a weight of positive type as a character series, and its width

For a continuous class function `f` with nonnegative coefficients (`Nn f`), `an f n = ∫ f χ_n ≥ 0`:

* `eq_series`: `f = Σ an χ_n`, and `Σ an (n+1)` converges.
* `width_le`: if `f` has width `κ` then `Σ an Dn ≤ κ f(1)`, `Dn = n(n+1)(n+2)/3` the derivative of `χ_n` at the identity.
* `chi_lip_dq`: for `n ≥ 2` the chordal Lipschitz constant of `χ_n` is at most `Dn / 2`. For `n = 1` it is `Dn = 2`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion Filter Topology YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace NNReal

noncomputable section

namespace YangMills.TrackHE

open TrackF TrackCN TrackBE
open TrackD hiding S2

/-- The derivative of `χ_n` at the identity, as a function of `ht`. -/
def Dn (n : ℕ) : ℝ := n * (n + 1) * (n + 2) / 3

theorem Dn_nonneg (n : ℕ) : 0 ≤ Dn n := by unfold Dn; positivity

/-! ### Lipschitz constants of the characters -/

/-- The chord dominates the difference of the class angles. -/
theorem angle_le (x y : S2) : 2 * |Real.sin ((Real.arccos (ht x) - Real.arccos (ht y)) / 2)| ≤ dq x y := by
  refine le_of_sq_le_sq ?_ (dq_nonneg _ _)
  have hx := abs_le.1 (abs_ht_le x)
  have hy := abs_le.1 (abs_ht_le y)
  have e : dq x y ^ 2 = normSq (qt x - qt y) := by
    unfold dq; rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have c1 := Real.cos_sq ((Real.arccos (ht x) - Real.arccos (ht y)) / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at c1
  have c2 := Real.sin_sq_add_cos_sq ((Real.arccos (ht x) - Real.arccos (ht y)) / 2)
  rw [Real.cos_sub, Real.cos_arccos hx.1 hx.2, Real.cos_arccos hy.1 hy.2, Real.sin_arccos, Real.sin_arccos] at c1
  rw [mul_pow, sq_abs, e]
  have n1 := normSq_qt x
  have n2 := normSq_qt y
  simp only [ht_re] at c1 c2 ⊢
  rw [Quaternion.normSq_def'] at n1 n2 ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  set a := (qt x).re; set a1 := (qt x).imI; set a2 := (qt x).imJ; set a3 := (qt x).imK
  set b := (qt y).re; set b1 := (qt y).imI; set b2 := (qt y).imJ; set b3 := (qt y).imK
  have h : a1 * b1 + a2 * b2 + a3 * b3 ≤ √(1 - a ^ 2) * √(1 - b ^ 2) := by
    rw [← Real.sqrt_mul (by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3])]
    refine Real.le_sqrt_of_sq_le ?_
    rw [show 1 - a ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 by linarith, show 1 - b ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 by linarith]
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]
  nlinarith

theorem abs_sin_nat_mul_le (m : ℕ) (s : ℝ) : |Real.sin (m * s)| ≤ m * |Real.sin s| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, one_mul]
    have a := mul_le_mul ih (Real.abs_cos_le_one s) (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (m * s)) (abs_nonneg (Real.sin s))
    linarith

theorem chi_step (n : ℕ) (x : S2) : chi (n + 2) x = chi n x + 2 * Real.cos ((n + 2 : ℕ) * Real.arccos (ht x)) := by
  have hx := abs_le.1 (abs_ht_le x)
  have hT : (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1 + 1)).eval (ht x) = Real.cos ((n + 2 : ℕ) * Real.arccos (ht x)) := by
    conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
    rw [Polynomial.Chebyshev.T_real_cos]
    have e : (((n : ℤ) + 1 + 1 : ℤ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
  have h := Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ ((n : ℤ) + 1)
  have h' := congrArg (Polynomial.eval (ht x)) h
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hT] at h'
  have r := chi_rec n x
  have e1 : chi (n + 2) x = ht x * chi (n + 1) x + Real.cos ((n + 2 : ℕ) * Real.arccos (ht x)) := by
    unfold chi; push_cast at h' ⊢; rw [← h', show (n : ℤ) + 2 = n + 1 + 1 by ring]
  linarith

theorem cos_lip (m : ℕ) (x y : S2) :
    |2 * Real.cos (m * Real.arccos (ht x)) - 2 * Real.cos (m * Real.arccos (ht y))| ≤ 2 * m * dq x y := by
  rw [← mul_sub, Real.cos_sub_cos, abs_mul, abs_mul, abs_mul]
  have h := abs_sin_nat_mul_le m ((Real.arccos (ht x) - Real.arccos (ht y)) / 2)
  rw [show (m : ℝ) * Real.arccos (ht x) - m * Real.arccos (ht y) = m * (Real.arccos (ht x) - Real.arccos (ht y)) by ring,
    mul_div_assoc]
  have h2 := angle_le x y
  have h3 := Real.abs_sin_le_one ((m * Real.arccos (ht x) + m * Real.arccos (ht y)) / 2)
  have h4 := abs_nonneg (Real.sin (m * ((Real.arccos (ht x) - Real.arccos (ht y)) / 2)))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_two, show |(-2 : ℝ)| = 2 by norm_num]
  have h5 := mul_le_mul_of_nonneg_left h2 hm
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]

theorem chi_lip_dq {n : ℕ} (hn : 2 ≤ n) (x y : S2) : |chi n x - chi n y| ≤ Dn n / 2 * dq x y := by
  have hd := dq_nonneg x y
  have key : ∀ n, 2 ≤ n → |chi n x - chi n y| ≤ Dn n / 2 * dq x y ∧ |chi (n + 1) x - chi (n + 1) y| ≤ Dn (n + 1) / 2 * dq x y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have c2 := cos_lip 2 x y
      have c3 := cos_lip 3 x y
      constructor
      · have h : ∀ z, chi 2 z = 1 + 2 * Real.cos ((2 : ℕ) * Real.arccos (ht z)) := fun z => by
          have := chi_step 0 z; rwa [zero_add, chi_zero] at this
        rw [h, h, add_sub_add_left_eq_sub]
        refine c2.trans (le_of_eq ?_); unfold Dn; push_cast; ring
      · have h : ∀ z, chi 3 z = 2 * ht z + 2 * Real.cos ((3 : ℕ) * Real.arccos (ht z)) := fun z => by
          have := chi_step 1 z; rwa [chi_one'] at this
        have a := abs_ht_sub_le x y
        show |chi 3 x - chi 3 y| ≤ _
        rw [h, h, show ∀ p q r s : ℝ, 2 * p + q - (2 * r + s) = 2 * (p - r) + (q - s) by intros; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
        have : Dn (2 + 1) / 2 = 10 := by unfold Dn; norm_num
        rw [this]; push_cast at c3 ⊢; linarith
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, chi_step, chi_step, add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add ih.1 (cos_lip (n + 2) x y)).trans ?_)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hd
      unfold Dn; push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  exact (key n hn).1

theorem Dn_ge {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) + 1 ≤ 3 / 8 * Dn n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Dn
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ n + 4), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ n + 4)) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]

/-! ### The series -/

variable {f : S2 → ℝ}

theorem ic {g : S2 → ℝ} (h : Continuous g) : Integrable g hS := integrable_of_cont _ h

/-- The coefficient of `χ_n`. -/
def an (f : S2 → ℝ) (n : ℕ) : ℝ := ∫ u, f u * chi n u ∂hS

theorem an_nonneg (hf : Nn f) (n : ℕ) : 0 ≤ an f n := (hf.mul (Nn.of_cone (chi_mem n))).integral_nonneg

theorem an_chi (m n : ℕ) : an (chi m) n = if m = n then 1 else 0 := by
  unfold an
  split_ifs with h
  · subst h; exact TrackHK.int_chi_self m
  · exact int_chi_mul h

/-- Any finite part of the series drops by at most the whole. -/
theorem part_drop (hf : Nn f) (N : ℕ) (x : S2) :
    ∑ n ∈ Finset.range N, an f n * (chi n 1 - chi n x) ≤ f 1 - f x := by
  have cone_case : ∀ g ∈ cone, ∑ n ∈ Finset.range N, an g n * (chi n 1 - chi n x) ≤ g 1 - g x := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f h =>
      obtain ⟨m, rfl⟩ := h
      simp only [an_chi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
      have h1 : 0 ≤ chi m 1 - chi m x := by
        rw [chi_at_one]; have := (abs_le.1 (abs_chi_le m x)).2; linarith
      split_ifs <;> linarith
    | zero => simp [an]
    | add f g hf hg h1 h2 =>
      have e : ∀ n, an (f + g) n = an f n + an g n := fun n => by
        unfold an
        rw [← integral_add (ic (show Continuous fun u => f u * chi n u from (cone_cont hf).mul (cont_chi n)))
          (ic (show Continuous fun u => g u * chi n u from (cone_cont hg).mul (cont_chi n)))]
        congr 1; funext u; simp only [Pi.add_apply]; ring
      simp only [e, add_mul, Finset.sum_add_distrib, Pi.add_apply]; linarith
    | smul a f _ h =>
      have e : ∀ n, an (a • f) n = (a : ℝ) * an f n := fun n => by
        unfold an
        rw [← integral_const_mul]; congr 1; funext u
        show (a : ℝ) * f u * _ = _; ring
      have e2 : ∀ y, (a • f) y = (a : ℝ) * f y := fun _ => rfl
      simp only [e, e2, mul_assoc, ← Finset.mul_sum, ← mul_sub]
      exact mul_le_mul_of_nonneg_left h a.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C := ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * (2 * (n + 1)) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun n _ => by positivity
  obtain ⟨g, hg, h⟩ := hf.2 (ε / (C + 2)) (by positivity)
  have hg' := cone_case g hg
  have ha : ∀ n, |an f n - an g n| ≤ ε / (C + 2) * (n + 1) := fun n => by
    unfold an
    rw [← integral_sub (ic (show Continuous fun u => f u * chi n u from hf.1.mul (cont_chi n)))
      (ic (show Continuous fun u => g u * chi n u from (cone_cont hg).mul (cont_chi n)))]
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ _u, ε / (C + 2) * ((n : ℝ) + 1) ∂hS := by
          refine integral_mono (integrable_of_cont _ (((hf.1.mul (cont_chi n)).sub ((cone_cont hg).mul (cont_chi n))).abs))
            (integrable_const _) fun u => ?_
          show |f u * chi n u - g u * chi n u| ≤ _
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (h u) (abs_chi_le n u) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hs : ∑ n ∈ Finset.range N, an f n * (chi n 1 - chi n x) ≤
      ∑ n ∈ Finset.range N, an g n * (chi n 1 - chi n x) + ε / (C + 2) * C := by
    rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := (abs_le.1 (ha n)).2
    have h2 : 0 ≤ chi n 1 - chi n x := by rw [chi_at_one]; have := (abs_le.1 (abs_chi_le n x)).2; linarith
    have h3 : chi n 1 - chi n x ≤ 2 * (n + 1) := by rw [chi_at_one]; have := (abs_le.1 (abs_chi_le n x)).1; linarith
    have h4 := mul_le_mul_of_nonneg_right h1 h2
    have h5 : ε / (C + 2) * ((n : ℝ) + 1) * (chi n 1 - chi n x) ≤ ε / (C + 2) * ((n : ℝ) + 1) * (2 * (n + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have e : ε / (C + 2) * C + 2 * (ε / (C + 2)) = ε := by field_simp
  have h1 := (abs_le.1 (h 1)).1
  have h2 := (abs_le.1 (h x)).2
  linarith

/-- The mean over the group of the bound above: finite parts of the value at the identity. -/
theorem part_val (hf : Nn f) (N : ℕ) : ∑ n ∈ Finset.range N, an f (n + 1) * ((n : ℝ) + 2) ≤ f 1 - an f 0 := by
  have h : ∫ x, ∑ n ∈ Finset.range (N + 1), an f n * (chi n 1 - chi n x) ∂hS ≤ ∫ x, (f 1 - f x) ∂hS :=
    integral_mono (integrable_of_cont _ (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_const.sub (cont_chi n))))
      (integrable_of_cont _ (continuous_const.sub hf.1)) fun x => part_drop hf (N + 1) x
  rw [integral_finsetSum _ fun n _ => ic (show Continuous fun x => an f n * (chi n 1 - chi n x) from
      continuous_const.mul (continuous_const.sub (cont_chi n))),
    integral_sub (integrable_const _) (ic hf.1), Finset.sum_range_succ'] at h
  have e0 : an f 0 = ∫ x, f x ∂hS := by unfold an; simp only [chi_zero, mul_one]
  have e1 : ∀ n, ∫ x, an f (n + 1) * (chi (n + 1) 1 - chi (n + 1) x) ∂hS = an f (n + 1) * ((n : ℝ) + 2) := fun n => by
    rw [integral_const_mul, integral_sub (integrable_const _) (integrable_of_cont _ (cont_chi _)), integral_chi (by omega),
      chi_at_one]
    simp; ring_nf; simp
  simp only [e1, chi_zero, sub_self, mul_zero, integral_zero, add_zero] at h
  rw [e0]
  simpa using h

theorem an_summable (hf : Nn f) : Summable fun n => an f n * ((n : ℝ) + 1) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := f 1 - an f 0) (fun n => mul_nonneg (an_nonneg hf _) (by positivity)) fun N => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (part_val hf N)
  push_cast; ring

theorem term_le (hf : Nn f) (n : ℕ) (x : S2) : ‖an f n * chi n x‖ ≤ an f n * ((n : ℝ) + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (an_nonneg hf n)]
  exact mul_le_mul_of_nonneg_left (abs_chi_le n x) (an_nonneg hf n)

/-- **The series converges to the weight.** -/
theorem eq_series (hf : Nn f) (cf : IsClass f) (x : S2) : f x = ∑' n, an f n * chi n x := by
  set S : S2 → ℝ := fun x => ∑' n, an f n * chi n x with hS'
  have cS : Continuous S := continuous_tsum (fun n => continuous_const.mul (cont_chi n)) (an_summable hf) (term_le hf)
  have aS : ∀ m, ∫ u, S u * chi m u ∂hS = an f m := fun m => by
    have e : ∀ u, S u * chi m u = ∑' n, an f n * chi n u * chi m u := fun u => by simp only [hS']; rw [tsum_mul_right]
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (F := fun n u => an f n * chi n u * chi m u)
      (fun n => ic (show Continuous fun u => an f n * chi n u * chi m u from (continuous_const.mul (cont_chi n)).mul (cont_chi m)))]
    · rw [tsum_eq_single m]
      · simp only [mul_assoc]; rw [integral_const_mul, TrackHK.int_chi_self, mul_one]
      · intro n hn; simp only [mul_assoc]; rw [integral_const_mul, int_chi_mul hn, mul_zero]
    · refine ((an_summable hf).mul_right ((m : ℝ) + 1)).of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) fun n => ?_
      calc _ ≤ ∫ _u, an f n * ((n : ℝ) + 1) * ((m : ℝ) + 1) ∂hS := by
            refine integral_mono (integrable_of_cont _ (((continuous_const.mul (cont_chi n)).mul (cont_chi m)).norm))
              (integrable_const _) fun u => ?_
            show ‖an f n * chi n u * chi m u‖ ≤ _
            rw [norm_mul]
            exact mul_le_mul (term_le hf n u) (abs_chi_le m u) (norm_nonneg _)
              (mul_nonneg (an_nonneg hf n) (by positivity))
        _ = _ := by simp
  set g : S2 → ℝ := fun x => f x - S x with hg
  have cg : Continuous g := hf.1.sub cS
  have clg : IsClass g := fun u v => by simp only [hg, hS', cf u v, chi_conj]
  have g0 : ∀ m, ∫ u, g u * chi m u ∂hS = 0 := fun m => by
    have e : ∀ u, g u * chi m u = f u * chi m u - S u * chi m u := fun u => by simp only [hg]; ring
    simp only [e]
    rw [integral_sub (ic (show Continuous fun u => f u * chi m u from hf.1.mul (cont_chi m)))
      (ic (show Continuous fun u => S u * chi m u from cS.mul (cont_chi m))), aS]
    exact sub_self _
  have gg : ∫ u, g u * g u ∂hS = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg fun u => mul_self_nonneg _)
    set A := ∫ u, |g u| ∂hS with hA
    have A0 : 0 ≤ A := integral_nonneg fun u => abs_nonneg _
    obtain ⟨s, a, h⟩ := exists_comb cg clg (ε := ε / (A + 1)) (by positivity)
    have cc := cont_comb s a
    have e1 : ∫ u, g u * comb s a u ∂hS = 0 := by
      have e : ∀ u, g u * comb s a u = ∑ i ∈ s, a i * (g u * chi i u) := fun u => by
        unfold comb; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [e]
      rw [integral_finsetSum _ fun i _ => ic (show Continuous fun u => a i * (g u * chi i u) from
        continuous_const.mul (cg.mul (cont_chi i)))]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, g0, mul_zero]
    have e2 : ∫ u, g u * g u ∂hS = ∫ u, g u * (g u - comb s a u) ∂hS := by
      have e : ∀ u, g u * (g u - comb s a u) = g u * g u - g u * comb s a u := fun u => by ring
      simp only [e]
      rw [integral_sub (ic (show Continuous fun u => g u * g u from cg.mul cg))
        (ic (show Continuous fun u => g u * comb s a u from cg.mul cc)), e1, sub_zero]
    rw [e2, zero_add]
    calc _ ≤ ∫ u, |g u| * (ε / (A + 1)) ∂hS := by
          refine integral_mono (integrable_of_cont _ (cg.mul (cg.sub cc))) (integrable_of_cont _ (cg.abs.mul continuous_const)) fun u => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)
      _ = A * (ε / (A + 1)) := by rw [integral_mul_const]
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hz : (fun u => g u * g u) = fun _ => 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun u => mul_self_nonneg (g u)) (integrable_of_cont _ (cg.mul cg))).1 gg
    haveI : hS.IsOpenPosMeasure := by unfold hS haarG; infer_instance
    exact (cg.mul cg).ae_eq_iff_eq hS continuous_const |>.1 h1
  have := congrFun hz x
  have h0 : g x = 0 := mul_self_eq_zero.1 this
  simp only [hg] at h0
  linarith

/-! ### The width -/

/-- `χ_n` near the identity: `(n + 1) - Dn z` up to `C z²`, `z = 1 - ht`. -/
theorem chi_taylor (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S2, |chi n x - (n + 1) + Dn n * (1 - ht x)| ≤ C * (1 - ht x) ^ 2 := by
  have key : ∀ n : ℕ, (∃ C : ℝ, 0 ≤ C ∧ ∀ x : S2, |chi n x - (n + 1) + Dn n * (1 - ht x)| ≤ C * (1 - ht x) ^ 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S2, |chi (n + 1) x - ((n + 1 : ℕ) + 1) + Dn (n + 1) * (1 - ht x)| ≤ C * (1 - ht x) ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨0, le_rfl, fun x => ?_⟩, 0, le_rfl, fun x => ?_⟩
      · simp [chi_zero, Dn]
      · rw [zero_add, chi_one']; unfold Dn; push_cast
        rw [show 2 * ht x - (1 + 1) + 1 * (1 + 1) * (1 + 2) / 3 * (1 - ht x) = 0 by ring]; simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨⟨C, hC, h1⟩, C', hC', h2⟩ := ih
      refine ⟨2 * C' + C + 2 * Dn (n + 1), by have := Dn_nonneg (n + 1); positivity, fun x => ?_⟩
      have e : chi (n + 1 + 1) x - ((n + 1 + 1 : ℕ) + 1) + Dn (n + 1 + 1) * (1 - ht x) =
          2 * ht x * (chi (n + 1) x - ((n + 1 : ℕ) + 1) + Dn (n + 1) * (1 - ht x))
            - (chi n x - (n + 1) + Dn n * (1 - ht x)) + 2 * Dn (n + 1) * (1 - ht x) ^ 2 := by
        rw [show n + 1 + 1 = n + 2 from rfl, chi_rec]; unfold Dn; push_cast; ring
      rw [e]
      have a1 : |2 * ht x * (chi (n + 1) x - ((n + 1 : ℕ) + 1) + Dn (n + 1) * (1 - ht x))| ≤ 2 * (C' * (1 - ht x) ^ 2) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (by have := abs_ht_le x; linarith) (h2 x) (abs_nonneg _) (by norm_num)
      have a2 : |2 * Dn (n + 1) * (1 - ht x) ^ 2| = 2 * Dn (n + 1) * (1 - ht x) ^ 2 :=
        abs_of_nonneg (by have := Dn_nonneg (n + 1); positivity)
      refine (abs_add_le _ _).trans ?_
      rw [a2]
      have a3 := abs_sub (2 * ht x * (chi (n + 1) x - ((n + 1 : ℕ) + 1) + Dn (n + 1) * (1 - ht x))) (chi n x - (n + 1) + Dn n * (1 - ht x))
      have := h1 x
      linarith
  exact (key n).1

/-- **The width bounds the first moment of the coefficients.** -/
theorem width_le (hf : Nn f) (cf : IsClass f) (hf0 : ∀ x, 0 < f x) {κ : ℝ} (C : Curv torusSU2 f κ) (N : ℕ) :
    ∑ n ∈ Finset.range N, an f n * Dn n ≤ κ * f 1 := by
  choose E hE hT using chi_taylor
  set A := ∑ n ∈ Finset.range N, an f n * E n with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun n _ => mul_nonneg (an_nonneg hf n) (hE n)
  set B := ∑ n ∈ Finset.range N, an f n * Dn n with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun n _ => mul_nonneg (an_nonneg hf n) (Dn_nonneg n)
  have f1 := hf0 1
  have main : ∀ s : ℝ, 0 < s → s ≤ 1 → B * (1 / 2 - 5 / 96 * s ^ 2) ≤ κ * f 1 / 2 + A * s ^ 2 := by
    intro s hs hs1
    have hb := abs_le.1 (Real.cos_bound (abs_le.2 ⟨by linarith, hs1⟩))
    rw [abs_of_pos hs] at hb
    have hs0 : 0 < s ^ 2 := by positivity
    have hz0 : 0 ≤ 1 - Real.cos s := by linarith [Real.cos_le_one s]
    have hz1 : 1 - Real.cos s ≤ s ^ 2 := by nlinarith [hb.1, pow_le_pow_of_le_one hs.le hs1 (show 2 ≤ 4 by norm_num)]
    have hd := part_drop hf N (γsu2 s)
    have h1 : B * (1 - Real.cos s) - A * (1 - Real.cos s) ^ 2 ≤ f 1 - f (γsu2 s) := by
      refine le_trans ?_ hd
      rw [hA, hB, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      have h := (abs_le.1 (hT n (γsu2 s))).2
      rw [ht_torus] at h
      rw [chi_at_one]
      nlinarith [mul_le_mul_of_nonneg_left h (an_nonneg hf n)]
    have hC := C 1 s 1
    have e1 : ∀ r, (1 : S2) * torusSU2.γ r * 1⁻¹ * 1 = γsu2 r := fun r => by
      show (1 : S2) * γsu2 r * 1⁻¹ * 1 = γsu2 r
      group
    rw [e1, e1, class_even cf] at hC
    have h2 : f 1 - f (γsu2 s) ≤ κ * s ^ 2 / 2 * f 1 := by
      have l := Real.log_le_sub_one_of_pos (div_pos (hf0 (γsu2 s)) f1)
      rw [Real.log_div (hf0 _).ne' f1.ne'] at l
      have : -(κ * s ^ 2 / 2) ≤ f (γsu2 s) / f 1 - 1 := by linarith
      have := mul_le_mul_of_nonneg_right this f1.le
      rw [sub_mul, div_mul_cancel₀ _ f1.ne'] at this
      linarith
    have h3 : s ^ 2 * (1 / 2 - 5 / 96 * s ^ 2) ≤ 1 - Real.cos s := by nlinarith [hb.2]
    have h4 := mul_le_mul_of_nonneg_left h3 B0
    have h5 : A * (1 - Real.cos s) ^ 2 ≤ A * (s ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz1 2) A0
    refine le_of_mul_le_mul_left ?_ hs0
    nlinarith
  have ht : Tendsto (fun s : ℝ => κ * f 1 / 2 + A * s ^ 2 - B * (1 / 2 - 5 / 96 * s ^ 2)) (𝓝[>] 0)
      (𝓝 (κ * f 1 / 2 + A * 0 ^ 2 - B * (1 / 2 - 5 / 96 * 0 ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ κ * f 1 / 2 + A * s ^ 2 - B * (1 / 2 - 5 / 96 * s ^ 2) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    linarith [main s hs.1 hs.2]
  have := ge_of_tendsto ht hev
  linarith

end YangMills.TrackHE

#print axioms YangMills.TrackHE.eq_series
#print axioms YangMills.TrackHE.width_le
#print axioms YangMills.TrackHE.chi_lip_dq
