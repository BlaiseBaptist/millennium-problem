import YangMills.TrackF.Positivity

/-!
# Track F: the normalized recursion is NOT monotone in the initial coefficients

With `ζ = 4`, `b = 2` (four dimensions) raising `c_1` (spin 1) from `1/10` to `3/10` lowers the
spin-1/2 coefficient after one step. So no comparison may use monotonicity of normalized
coefficients in the initial data; only `raw_step_mono` is available.
-/

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

noncomputable section

namespace YangMills.TrackF

/-- `1 + 2 · (1/100) χ_{1/2} + 3 c χ_1`. -/
def fc (c : ℝ) (u : S2) : ℝ := chi 0 u + 1 / 50 * chi 1 u + 3 * c * chi 2 u

theorem chi_rec (n : ℕ) (u : S2) : chi (n + 2) u = 2 * ht u * chi (n + 1) u - chi n u := by
  have := congrArg (Polynomial.eval (ht u)) (Polynomial.Chebyshev.U_add_two ℝ (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at this
  exact_mod_cast this

theorem integral_comb (a : Fin 10 → ℝ) : ∫ u, ∑ k, a k * chi k u ∂hS = a 0 := by
  rw [integral_finsetSum (f := fun (k : Fin 10) u => a k * chi k u) _ fun k _ =>
      integrable_of_cont hS (continuous_const.mul (cont_chi k)),
    Finset.sum_eq_single 0]
  · rw [integral_const_mul]; simp [chi_zero]
  · intro k _ hk
    rw [integral_const_mul, integral_chi (Nat.one_le_iff_ne_zero.2 fun h => hk (Fin.ext h)), mul_zero]
  · simp

theorem chi_2 (u : S2) : chi 2 u = (-1) * ht u ^ 0 + (4) * ht u ^ 2 := by
  rw [chi_rec 0, chi_one_eq, chi_zero]; ring
theorem chi_3 (u : S2) : chi 3 u = (-4) * ht u ^ 1 + (8) * ht u ^ 3 := by
  rw [chi_rec 1, chi_2, chi_one_eq]; ring
theorem chi_4 (u : S2) : chi 4 u = (1) * ht u ^ 0 + (-12) * ht u ^ 2 + (16) * ht u ^ 4 := by
  rw [chi_rec 2, chi_3, chi_2]; ring
theorem chi_5 (u : S2) : chi 5 u = (6) * ht u ^ 1 + (-32) * ht u ^ 3 + (32) * ht u ^ 5 := by
  rw [chi_rec 3, chi_4, chi_3]; ring
theorem chi_6 (u : S2) : chi 6 u = (-1) * ht u ^ 0 + (24) * ht u ^ 2 + (-80) * ht u ^ 4 + (64) * ht u ^ 6 := by
  rw [chi_rec 4, chi_5, chi_4]; ring
theorem chi_7 (u : S2) : chi 7 u = (-8) * ht u ^ 1 + (80) * ht u ^ 3 + (-192) * ht u ^ 5 + (128) * ht u ^ 7 := by
  rw [chi_rec 5, chi_6, chi_5]; ring
theorem chi_8 (u : S2) : chi 8 u = (1) * ht u ^ 0 + (-40) * ht u ^ 2 + (240) * ht u ^ 4 + (-448) * ht u ^ 6 + (256) * ht u ^ 8 := by
  rw [chi_rec 6, chi_7, chi_6]; ring
theorem chi_9 (u : S2) : chi 9 u = (10) * ht u ^ 1 + (-160) * ht u ^ 3 + (672) * ht u ^ 5 + (-1024) * ht u ^ 7 + (512) * ht u ^ 9 := by
  rw [chi_rec 7, chi_8, chi_7]; ring

theorem fc_pos {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 3 / 10) (u : S2) : 0 < fc c u := by
  have h := abs_le.1 (abs_ht_le u)
  rw [fc, chi_zero, chi_one_eq, chi_2]
  nlinarith [mul_nonneg h0 (sq_nonneg (ht u))]

theorem fc_cone {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Nn (fun u => a * chi 0 u + b * chi 1 u + c * chi 2 u) :=
  (((Nn.of_cone (chi_mem 0)).smul ha).add ((Nn.of_cone (chi_mem 1)).smul hb)).add
    ((Nn.of_cone (chi_mem 2)).smul hc)

theorem int_lo0 : ∫ u, fc (1/10) u ^ 4 ∂hS = 10478577/6250000 := by
  have h := integral_comb ![10478577/6250000, 63729/312500, 13242153/6250000, 19697/156250, 5041801/6250000, 4389/156250, 33129/250000, 27/12500, 81/10000, 0]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)) h
  simp [Fin.sum_univ_succ, fc, chi_zero, chi_one_eq, chi_2, chi_3, chi_4, chi_5, chi_6, chi_7,
    chi_8, chi_9]
  ring

theorem int_lo1 : ∫ u, fc (1/10) u ^ 4 * chi 1 u ∂hS = 63729/312500 := by
  have h := integral_comb ![63729/312500, 2372073/625000, 103123/312500, 9141977/3125000, 12043/78125, 2935013/3125000, 9453/312500, 17577/125000, 27/12500, 81/10000]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)) h
  simp [Fin.sum_univ_succ, fc, chi_zero, chi_one_eq, chi_2, chi_3, chi_4, chi_5, chi_6, chi_7,
    chi_8, chi_9]
  ring

theorem int_hi0 : ∫ u, fc (3/10) u ^ 4 ∂hS = 67218177/6250000 := by
  have h := integral_comb ![67218177/6250000, 286947/312500, 132271353/6250000, 140081/156250, 91492201/6250000, 57717/156250, 1221561/250000, 729/12500, 6561/10000, 0]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)) h
  simp [Fin.sum_univ_succ, fc, chi_zero, chi_one_eq, chi_2, chi_3, chi_4, chi_5, chi_6, chi_7,
    chi_8, chi_9]
  ring

theorem int_hi1 : ∫ u, fc (3/10) u ^ 4 * chi 1 u ∂hS = 286947/312500 := by
  have h := integral_comb ![286947/312500, 19948953/625000, 567109/312500, 111881777/3125000, 98899/78125, 61015613/3125000, 133659/312500, 692793/125000, 729/12500, 6561/10000]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)) h
  simp [Fin.sum_univ_succ, fc, chi_zero, chi_one_eq, chi_2, chi_3, chi_4, chi_5, chi_6, chi_7,
    chi_8, chi_9]
  ring

/-- **Failure of monotonicity.** `f ≤ g` coefficientwise, both positive weights with nonnegative
coefficients, but after one four-dimensional step the first coefficient of `g` is smaller. -/
theorem normalized_step_not_monotone : ∃ f g : S2 → ℝ, (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
    IsClass f ∧ IsClass g ∧ Nn f ∧ Nn g ∧ Nn (g - f) ∧
    coef (mkStep hS 2 (2 ^ (4 - 2)) g) 1 < coef (mkStep hS 2 (2 ^ (4 - 2)) f) 1 := by
  have e : ∀ c, fc c = fun u => 1 * chi 0 u + 1 / 50 * chi 1 u + 3 * c * chi 2 u := fun c => by
    funext u; simp [fc]
  have hn : ∀ c : ℝ, 0 ≤ c → Nn (fc c) := fun c hc => by
    rw [e]; exact fc_cone (by norm_num) (by norm_num) (by positivity)
  have hcl : ∀ c, IsClass (fc c) := fun c g u => by simp only [fc, chi_conj]
  refine ⟨fc (1 / 10), fc (3 / 10), fc_pos (by norm_num) (by norm_num),
    fc_pos (by norm_num) (by norm_num), hcl _, hcl _, hn _ (by norm_num), hn _ (by norm_num), ?_, ?_⟩
  · have := fc_cone (a := 0) (b := 0) (c := 3 / 5) le_rfl le_rfl (by norm_num)
    convert this using 1
    funext u; simp only [Pi.sub_apply, fc]; ring
  · rw [coef_mkStep (hn _ (by norm_num)).1 (fc_pos (by norm_num) (by norm_num)) (hcl _) (by norm_num),
      coef_mkStep (hn _ (by norm_num)).1 (fc_pos (by norm_num) (by norm_num)) (hcl _) (by norm_num)]
    simp only [show 2 ^ (4 - 2) = 4 from rfl, coef]
    rw [int_lo0, int_lo1, int_hi0, int_hi1]
    norm_num

end YangMills.TrackF

#print axioms YangMills.TrackF.normalized_step_not_monotone
