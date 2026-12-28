import YangMills.TrackJ.TwoLevel

/-!
# Track J: a `WilsonLike` family with a level crossing (violates T2)

With `q = exp (-σ β)`, `r = 2^18` and `A = 2 / (1 + r + 2r²)`:

* `f = (A/2) (1 + r q + 2 r² q²)`, the strong-coupling level, `f = 1` at `β = 0`;
* `g = A (1 + q − 2 q²)`, the other level, `g = 0` at `β = 0`.

As `β → ∞`, `f → A/2 < A ← g`, so the levels cross at some `β_c`, where the defect is `log 2` at
every `L`. The point is that `f^V + g^V` still has nonnegative coefficients in `q` for every `V`,
although `g^V` alone does not. In degree `j`:
* `18 j ≤ V`: the coefficient of `(1 + q − 2q²)^V` is positive (`low_coeff`, by recursion);
* `18 j ≥ V`: `f^V` dominates, since `2^{-V} r^j ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace YangMills.TrackJ.FirstOrder

/-- `1 + X − 2X²`. -/
def P : ℝ[X] := 1 + X - 2 * X ^ 2
/-- `1 + X + 2X²`, the coefficientwise absolute value of `P`. -/
def Q : ℝ[X] := 1 + X + 2 * X ^ 2

theorem coeff_P_mul (p : ℝ[X]) (n : ℕ) :
    (P * p).coeff (n + 2) = p.coeff (n + 2) + p.coeff (n + 1) - 2 * p.coeff n := by
  have : P * p = p + X * p - C 2 * (X ^ 2 * p) := by
    unfold P; rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  rw [this, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow_mul, coeff_X_mul]

theorem abs_coeff_le (V : ℕ) : ∀ n, |(P ^ V).coeff n| ≤ (Q ^ V).coeff n := by
  have hP : ∀ p : ℝ[X], P * p = p + X * p - C 2 * (X ^ 2 * p) := fun p => by
    unfold P; rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  have hQ : ∀ p : ℝ[X], Q * p = p + X * p + C 2 * (X ^ 2 * p) := fun p => by
    unfold Q; rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  induction V with
  | zero => intro n; simp only [pow_zero, coeff_one]; split_ifs <;> simp
  | succ V ih =>
    intro n
    rw [pow_succ', pow_succ', hP, hQ]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    have h1 : |(X * P ^ V).coeff n| ≤ (X * Q ^ V).coeff n := by
      cases n with
      | zero => simp
      | succ n => simpa only [coeff_X_mul] using ih n
    have h2 : |if 2 ≤ n then (P ^ V).coeff (n - 2) else 0| ≤
        if 2 ≤ n then (Q ^ V).coeff (n - 2) else 0 := by
      split_ifs
      · exact ih _
      · simp
    have h0 := ih n
    rw [abs_le] at h0 h1 h2 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- Three-term recursion for the coefficients of `P^V`, from `P (P^V)' = V P' P^V`. -/
theorem coeff_rec (V m : ℕ) : ((m : ℝ) + 2) * (P ^ V).coeff (m + 2) =
    ((V : ℝ) - m - 1) * (P ^ V).coeff (m + 1) - (4 * V - 2 * m) * (P ^ V).coeff m := by
  have hd : derivative P = 1 - C 4 * X := by
    unfold P
    simp only [derivative_sub, derivative_add, derivative_one, derivative_X, derivative_mul,
      derivative_X_pow, derivative_ofNat]
    rw [show (C 4 : ℝ[X]) = 4 from rfl]
    norm_num
    rw [show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  have h : P * derivative (P ^ V) = C (V : ℝ) * (P ^ V) - C (4 * V : ℝ) * (X * P ^ V) := by
    cases V with
    | zero => simp
    | succ k =>
      rw [derivative_pow_succ, hd]
      simp only [C_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      ring
  have hc := congrArg (fun p => coeff p (m + 1)) h
  cases m with
  | zero =>
    have e : P * derivative (P ^ V) = derivative (P ^ V) + X * derivative (P ^ V)
        - C 2 * (X ^ 2 * derivative (P ^ V)) := by
      unfold P; rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
    simp only [e, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
      coeff_X_pow_mul'] at hc
    norm_num at hc ⊢
    linarith
  | succ m =>
    simp only [coeff_P_mul, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative] at hc
    push_cast at hc ⊢
    linarith

theorem coeff_zero (V : ℕ) : (P ^ V).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow]; simp [P]

theorem coeff_one' (V : ℕ) : (P ^ V).coeff 1 = V := by
  have : (P ^ V).coeff 1 = (derivative (P ^ V)).coeff 0 := by rw [coeff_derivative]; simp
  rw [this, coeff_zero_eq_eval_zero, derivative_pow]
  simp [P]

/-- In degrees `≤ V/18` the coefficients of `P^V` grow by a factor `≥ 8` at every step. -/
theorem low_ratio (V : ℕ) : ∀ j, 18 * (j + 1) ≤ V →
    0 < (P ^ V).coeff j ∧ 8 * (P ^ V).coeff j ≤ (P ^ V).coeff (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro h
    have : (18 : ℝ) ≤ V := by exact_mod_cast (by omega : 18 ≤ V)
    rw [zero_add, coeff_zero, coeff_one']
    constructor <;> linarith
  | succ m ih =>
    intro h
    obtain ⟨h0, h8⟩ := ih (by omega)
    have hV : (18 : ℝ) * (m + 2) ≤ V := by exact_mod_cast (by omega : 18 * (m + 2) ≤ V)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : 0 < (P ^ V).coeff (m + 1) := by linarith
    refine ⟨h1, ?_⟩
    have hrec := coeff_rec V m
    have h2 : (4 * (V : ℝ) - 2 * m) * (P ^ V).coeff m ≤ (V / 2) * (P ^ V).coeff (m + 1) := by
      calc (4 * (V : ℝ) - 2 * m) * (P ^ V).coeff m ≤ (4 * V) * (P ^ V).coeff m :=
            mul_le_mul_of_nonneg_right (by linarith) h0.le
        _ ≤ (4 * V) * ((P ^ V).coeff (m + 1) / 8) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    have h3 : 8 * ((m : ℝ) + 2) * (P ^ V).coeff (m + 1) ≤
        ((V : ℝ) / 2 - m - 1) * (P ^ V).coeff (m + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) h1.le
    have h4 : ((m : ℝ) + 2) * (8 * (P ^ V).coeff (m + 1)) ≤
        ((m : ℝ) + 2) * (P ^ V).coeff (m + 1 + 1) := by
      rw [show m + 1 + 1 = m + 2 from rfl, hrec]; linarith
    exact le_of_mul_le_mul_left h4 (by linarith)

theorem low_coeff {V j : ℕ} (h : 18 * j ≤ V) : 0 ≤ (P ^ V).coeff j := by
  cases j with
  | zero => rw [coeff_zero]; norm_num
  | succ j => obtain ⟨h0, h8⟩ := low_ratio V j h; linarith

/-! ## The polynomial `f^V + g^V` -/

/-- The tilt. -/
def r : ℝ := 2 ^ 18
/-- Normalisation, `f = 1` at `β = 0`. -/
def A : ℝ := 2 / (1 + r + 2 * r ^ 2)

theorem r_pos : 0 < r := by unfold r; norm_num
theorem A_pos : 0 < A := by unfold A; have := r_pos; positivity
theorem A_norm : A / 2 * (1 + r + 2 * r ^ 2) = 1 := by
  unfold A; have := r_pos; field_simp

/-- `f^V + g^V` as a polynomial in `q`. -/
def ZP (V : ℕ) : ℝ[X] := C ((A / 2) ^ V) * (Q ^ V).comp (C r * X) + C (A ^ V) * P ^ V

theorem ZP_coeff_nonneg (V j : ℕ) : 0 ≤ (ZP V).coeff j := by
  have hA := A_pos
  unfold ZP
  rw [coeff_add, coeff_C_mul, coeff_C_mul, comp_C_mul_X_coeff]
  have habs := abs_coeff_le V j
  have hQ : 0 ≤ (Q ^ V).coeff j := (abs_nonneg _).trans habs
  have hAV : 0 < A ^ V := pow_pos hA V
  by_cases h : 18 * j ≤ V
  · have := low_coeff h
    have := r_pos
    positivity
  · have h2 : (1 : ℝ) ≤ (1 / 2) ^ V * r ^ j := by
      have : (2 : ℝ) ^ V ≤ 2 ^ (18 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
      unfold r
      rw [← pow_mul, one_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
      exact this
    have h3 := (abs_le.1 habs).1
    have h4 : (Q ^ V).coeff j ≤ (1 / 2) ^ V * r ^ j * (Q ^ V).coeff j :=
      le_mul_of_one_le_left hQ h2
    have h5 : 0 ≤ A ^ V * ((1 / 2) ^ V * r ^ j * (Q ^ V).coeff j + (P ^ V).coeff j) :=
      mul_nonneg hAV.le (by linarith)
    calc (0 : ℝ) ≤ _ := h5
      _ = _ := by rw [div_eq_mul_one_div A 2, mul_pow]; ring

/-- The strong-coupling level. -/
def F (q : ℝ) : ℝ := A / 2 * (1 + r * q + 2 * (r * q) ^ 2)
/-- The weak-coupling level. -/
def G (q : ℝ) : ℝ := A * (1 + q - 2 * q ^ 2)

theorem ZP_eval (V : ℕ) (q : ℝ) : (ZP V).eval q = F q ^ V + G q ^ V := by
  unfold ZP F G P Q
  simp only [eval_add, eval_mul, eval_C, eval_comp, eval_pow, eval_sub, eval_one, eval_X,
    eval_ofNat, mul_pow]

theorem F_one : F 1 = 1 := by unfold F; rw [mul_one]; exact A_norm
theorem G_one : G 1 = 0 := by unfold G; norm_num

theorem ZP_natDegree (V : ℕ) : (ZP V).natDegree ≤ 2 * V := by
  have hP : P.natDegree ≤ 2 := by unfold P; compute_degree
  have hQ : Q.natDegree ≤ 2 := by unfold Q; compute_degree
  have hX : (C r * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  unfold ZP
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    calc _ ≤ (V * 2) * 1 := Nat.mul_le_mul (natDegree_pow_le_of_le V hQ) hX
      _ = 2 * V := by ring
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le V hP).trans (by omega))

theorem F_pos {q : ℝ} (hq : 0 ≤ q) : 0 < F q := by
  unfold F; have := A_pos; have := r_pos; positivity

theorem G_nonneg {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ G q := by
  unfold G
  exact mul_nonneg A_pos.le (by nlinarith)

/-! ## The family -/

/-- `f` and `g` at `q = exp (-σ β)`. -/
def fam (σ : ℝ) : Family :=
  twoLevel (fun β => F (Real.exp (-(σ * β)))) (fun β => G (Real.exp (-(σ * β))))

variable {σ : ℝ}

theorem q_le_one (hσ : 0 ≤ σ) {β : ℝ} (hβ : 0 ≤ β) : Real.exp (-(σ * β)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hσ hβ))

theorem fam_wilsonLike (hσ : 0 ≤ σ) (hσ3 : σ ≤ 3) : WilsonLike (fam σ) where
  symSpec β hβ := twoLevel_symSpec (F_pos (Real.exp_pos _).le)
    (G_nonneg (Real.exp_pos _).le (q_le_one hσ hβ))
  laplace a b c d := by
    by_cases hV : a * b * c * d = 0
    · refine isLaplace_of_poly (σ := σ) 1 0 hσ ?_ (by simp) (by simp) (by simp [hV]) fun β => ?_
      · intro n; rw [coeff_one]; split_ifs <;> norm_num
      · simp [fam, twoLevel, hV]
    · refine isLaplace_of_poly (σ := σ) (ZP (a * b * c * d)) (2 * (a * b * c * d)) hσ
        (ZP_coeff_nonneg _) ?_ (ZP_natDegree _) ?_ fun β => ?_
      · rw [ZP_eval, F_one, G_one, one_pow, zero_pow hV, add_zero]
      · have : (0 : ℝ) ≤ ((a * b * c * d : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
      · rw [ZP_eval, fam, twoLevel, if_neg hV]
  strong := twoLevel_strong (fun β _ => F_pos (Real.exp_pos _).le)
    (fun β hβ => G_nonneg (Real.exp_pos _).le (q_le_one hσ hβ)) fun β hβ => by
      set q := Real.exp (-(σ * β)) with hq
      have hq0 : 0 < q := Real.exp_pos _
      have hq1 : q ≤ 1 := q_le_one hσ hβ
      have h1 : 1 - q ≤ 3 * β := by
        have := Real.add_one_le_exp (-(σ * β)); nlinarith
      rw [div_le_iff₀ (F_pos hq0.le)]
      have hA := A_pos
      have hr := r_pos
      have hF : A / 2 ≤ F q := by
        unfold F
        exact le_mul_of_one_le_right (by positivity)
          (by have : 0 ≤ r * q + 2 * (r * q) ^ 2 := by positivity
              linarith)
      calc G q = A * ((1 - q) * (1 + 2 * q)) := by unfold G; ring
        _ ≤ A * ((3 * β) * 3) := by
            refine mul_le_mul_of_nonneg_left ?_ hA.le
            exact mul_le_mul h1 (by linarith) (by linarith) (by linarith)
        _ = 18 * β * (A / 2) := by ring
        _ ≤ 18 * β * F q := mul_le_mul_of_nonneg_left hF (by linarith)

/-- For `q ≥ 1/4` the strong-coupling level dominates by a factor `2`. -/
theorem ratio_half {q : ℝ} (hq : 1 / 4 ≤ q) : G q / F q ≤ 1 / 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hA := A_pos
  rw [div_le_iff₀ (F_pos hq0)]
  have hrq : (2 : ℝ) ^ 16 ≤ r * q := by
    unfold r; nlinarith
  have h1 : (4 : ℝ) * (1 + q - 2 * q ^ 2) ≤ 1 + r * q + 2 * (r * q) ^ 2 := by
    have : 1 + q - 2 * q ^ 2 ≤ 2 := by nlinarith [sq_nonneg (q - 1 / 4)]
    nlinarith [sq_nonneg (r * q)]
  calc G q = A / 4 * (4 * (1 + q - 2 * q ^ 2)) := by unfold G; ring
    _ ≤ A / 4 * (1 + r * q + 2 * (r * q) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 2 * F q := by unfold F; ring

/-- The levels cross at a finite coupling. -/
theorem exists_crossing (hσ : 0 < σ) :
    ∃ β, 0 ≤ β ∧ F (Real.exp (-(σ * β))) = G (Real.exp (-(σ * β))) := by
  have hr := r_pos
  have hA := A_pos
  set β₁ := Real.log (8 * r) / σ
  have h8r : (1 : ℝ) ≤ 8 * r := by unfold r; norm_num
  have hβ₁ : 0 ≤ β₁ := div_nonneg (Real.log_nonneg h8r) hσ.le
  have hq1 : Real.exp (-(σ * β₁)) = 1 / (8 * r) := by
    rw [mul_div_cancel₀ _ hσ.ne', Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hcF : ContinuousOn (fun β => F (Real.exp (-(σ * β)))) (Set.Icc 0 β₁) := by
    unfold F; fun_prop
  have hcG : ContinuousOn (fun β => G (Real.exp (-(σ * β)))) (Set.Icc 0 β₁) := by
    unfold G; fun_prop
  obtain ⟨β, hβ, h⟩ := isPreconnected_Icc.intermediate_value₂ (Set.left_mem_Icc.2 hβ₁)
    (Set.right_mem_Icc.2 hβ₁) hcG hcF
    (by simp only [mul_zero, neg_zero, Real.exp_zero, F_one, G_one]; norm_num)
    (by
      simp only [hq1]
      have e : r * (1 / (8 * r)) = 1 / 8 := by field_simp
      have hs : 1 / (8 * r) ≤ 1 / 8 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        unfold r; norm_num
      have hs0 : 0 < 1 / (8 * r) := by positivity
      unfold F G
      rw [e]
      have : (1 : ℝ) / 2 * (1 + 1 / 8 + 2 * (1 / 8) ^ 2) ≤
          1 + 1 / (8 * r) - 2 * (1 / (8 * r)) ^ 2 := by nlinarith
      calc A / 2 * (1 + 1 / 8 + 2 * (1 / 8) ^ 2)
          = A * (1 / 2 * (1 + 1 / 8 + 2 * (1 / 8) ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hA.le)
  exact ⟨β, hβ.1, h.symm⟩

/-- **Obstruction to T2.** However large `B` is, some `WilsonLike` family meets the seed at every
`L ≥ 256` for all `β ≤ B` and has defect exactly `log 2` at every scale at some later `β`. -/
theorem exists_wilsonLike_not_allCouplings (B : ℝ) :
    ∃ Z : Family, WilsonLike Z ∧ (∀ β, 0 ≤ β → β ≤ B → ∀ L, 256 ≤ L → SeedAtOf Z β L) ∧
      ∃ β, B < β ∧ 0 ≤ β ∧ ∀ L, 0 < L → defectOf Z β L = Real.log 2 := by
  set σ : ℝ := 1 / (|B| + 1)
  have hB : 0 < |B| + 1 := by positivity
  have hσ : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by
    rw [div_le_one hB]; linarith [abs_nonneg B]
  have hhalf : ∀ β, 0 ≤ β → β ≤ B →
      G (Real.exp (-(σ * β))) / F (Real.exp (-(σ * β))) ≤ 1 / 2 := by
    intro β _ hβB
    refine ratio_half ?_
    have h1 : σ * β ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hB]; linarith [le_abs_self B]
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    have h3 := Real.exp_neg_one_gt_d9
    linarith
  refine ⟨fam σ, fam_wilsonLike hσ.le (by linarith), fun β hβ hβB L hL => ?_, ?_⟩
  · exact twoLevel_seed_of_half (F_pos (Real.exp_pos _).le)
      (G_nonneg (Real.exp_pos _).le (q_le_one hσ.le hβ)) (hhalf β hβ hβB) hL
  · obtain ⟨β, hβ, hFG⟩ := exists_crossing hσ
    have hF := F_pos (Real.exp_pos (-(σ * β))).le
    refine ⟨β, ?_, hβ, fun L hL => ?_⟩
    · by_contra hc
      have := hhalf β hβ (not_lt.1 hc)
      rw [← hFG, div_self hF.ne'] at this
      norm_num at this
    · have key := defectOf_twoLevel (f := fun β => F (Real.exp (-(σ * β))))
        (g := fun β => G (Real.exp (-(σ * β)))) (β := β) hF (hFG ▸ hF.le) hL
      rw [fam, key]
      simp only [← hFG, div_self hF.ne', one_pow]
      norm_num
      ring

end YangMills.TrackJ.FirstOrder
