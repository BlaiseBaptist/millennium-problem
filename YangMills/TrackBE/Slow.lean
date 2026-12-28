import YangMills.TrackBE.Circle
import YangMills.TrackBE.Linear

/-!
# Track BE: U(1) stays at weak coupling for exponentially many steps; the separation

For `b = 2`, `d = 4` one step maps the dual constant `τ` to at most `τ + 12 e^{-4/τ}`
(`u1_step`). From the Wilson weight `τ = 8/β`, so nothing happens for `e^{β/5}` steps.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

theorem LC.mono {τ τ' : ℝ} {c : ℤ → ℝ} (h : LC τ c) (hle : τ ≤ τ') : LC τ' c := fun k =>
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hle)) (sq_nonneg _)).trans (h k)

theorem exp_small {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 9) : Real.exp (-(4 / τ)) ≤ τ / 8 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 / τ by positivity)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ h1
  have h2 : (4 / τ) ^ 2 / 2 = 8 / τ * (1 / τ) := by field_simp; norm_num
  have h3 : 1 ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
  rw [h2, inv_div]
  have : 0 < 8 / τ := by positivity
  have : 0 < 4 / τ := by positivity
  nlinarith

/-- Convolution on `ℤ`: `τ ↦ τ/2 + 2 e^{-4/τ}`. -/
theorem LC.conv' {τ : ℝ} {c d : ℤ → ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 9) (hc0 : ∀ k, 0 < c k)
    (hd0 : ∀ k, 0 < d k) (hc : Summable c) (hd : Summable d) (Lc : LC τ c) (Ld : LC τ d) :
    LC (τ / 2 + 2 * Real.exp (-(4 / τ))) (zconv c d) := by
  intro k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (LC.conv hτ hτ1 hc0 hd0 hc hd Lc Ld k)
  have e : del (τ / 2) = Real.exp (-(4 / τ)) := by
    unfold del; congr 2; field_simp; norm_num
  rw [e]
  set δ := Real.exp (-(4 / τ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 / 2 := (exp_small hτ hτ1).trans (by linarith)
  have h1 : Real.exp (-(2 * δ)) ≤ 1 - δ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp (2 * δ))
    rw [inv_le_comm₀ (by linarith) (by linarith), ← one_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc Real.exp (-(τ / 2 + 2 * δ)) = Real.exp (-(2 * δ)) * Real.exp (-(τ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The weight has positive Fourier coefficients with dual constant `τ`. -/
def Dual (τ : ℝ) (f : T1 → ℝ) : Prop := ∃ c, Rep f c ∧ LC τ c

/-- **One U(1) step, `b = 2`, `d = 4`: `τ ↦ τ + 12 e^{-4/τ}`.** -/
theorem u1_step {f : T1 → ℝ} {τ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 10 ^ 9) (h : Dual τ f) :
    Dual (τ + 12 * Real.exp (-(4 / τ))) (mkStep hU 2 (2 ^ (4 - 2)) f) := by
  obtain ⟨c, hc, Lc⟩ := h
  set δ := Real.exp (-(4 / τ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 := exp_small hτ hτ1
  -- square
  have r2 := hc.mul hc
  have L2 := LC.conv' hτ hτ1 hc.pos hc.pos hc.sum hc.sum Lc Lc
  set τ₁ := τ / 2 + 2 * δ with hτ₁
  have hτ₁0 : 0 < τ₁ := by positivity
  have hτ₁1 : τ₁ ≤ τ := by linarith
  -- fourth power
  have r4 := r2.mul r2
  have L4 := LC.conv' hτ₁0 (hτ₁1.trans hτ1) r2.pos r2.pos r2.sum r2.sum L2 L2
  have L4' := L4.mono (show τ₁ / 2 + 2 * Real.exp (-(4 / τ₁)) ≤ τ / 4 + 3 * δ by
    have : Real.exp (-(4 / τ₁)) ≤ δ := Real.exp_le_exp.2
      (neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hτ₁0 hτ₁1))
    linarith)
  set e := zconv (zconv c c) (zconv c c)
  set g : T1 → ℝ := fun u => f u ^ (2 ^ (4 - 2)) with hg
  have eg : (fun u => f u * f u * (f u * f u)) = g := by funext u; simp only [hg]; norm_num; ring
  rw [eg] at r4
  have cg : Continuous g := by fun_prop
  have g0 : ∀ x, 0 < g x := fun x => pow_pos (hf0 x) _
  -- four-fold convolution
  have k1 := r4.conv cg r4
  have k2 := k1.conv (continuous_conv hU cg cg) r4
  have k3 := k2.conv (continuous_conv hU (continuous_conv hU cg cg) cg) r4
  have hZ : 0 < (∫ y, g y ∂hU) ^ (2 ^ 2) := pow_pos (integral_pos_of_cont hU cg g0) _
  have k4 := k3.div_const hZ
  refine ⟨_, k4, fun k => ?_⟩
  have h1 := L4' k
  have ep := r4.pos
  have h2 := pow_le_pow_left₀ (by have := ep k; positivity) h1 4
  have h3 : Real.exp (-(τ + 12 * δ)) = Real.exp (-(τ / 4 + 3 * δ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3]
  have hZ2 := (sq_pos_of_pos hZ)
  have h4 := div_le_div_of_nonneg_right h2 hZ2.le
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> field_simp

/-- As long as `12 n e^{-2/τ} ≤ τ` the dual constant has at most doubled. -/
theorem u1_flow {f : T1 → ℝ} {τ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hτ : 0 < τ)
    (hτ1 : 2 * τ ≤ 1 / 10 ^ 9) (h : Dual τ f) (n : ℕ) (hn : 12 * n * Real.exp (-(2 / τ)) ≤ τ) :
    Dual (2 * τ) (mkFlow hU 2 4 f n) := by
  have key : ∀ m ≤ n, Dual (τ + 12 * m * Real.exp (-(2 / τ))) (mkFlow hU 2 4 f m) := by
    intro m
    induction m with
    | zero => intro _; simpa [mkFlow] using h
    | succ m ih =>
      intro hm
      have hE := Real.exp_pos (-(2 / τ))
      have hmn : 12 * (m : ℝ) * Real.exp (-(2 / τ)) ≤ τ := by
        refine le_trans ?_ hn
        have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
        gcongr
      have h0 := mkFlow_cont_pos hU hf hf0 2 4 m
      set σ := τ + 12 * m * Real.exp (-(2 / τ)) with hσ
      have hσ0 : 0 < σ := by positivity
      have hσ2 : σ ≤ 2 * τ := by linarith
      obtain ⟨c, hc, Lc⟩ := u1_step h0.1 h0.2 hσ0 (hσ2.trans hτ1) (ih (by omega))
      refine ⟨c, hc, Lc.mono ?_⟩
      have : Real.exp (-(4 / σ)) ≤ Real.exp (-(2 / τ)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [div_le_div_iff₀ hτ hσ0]; linarith
      push_cast
      linarith
  obtain ⟨c, hc, Lc⟩ := key n le_rfl
  exact ⟨c, hc, Lc.mono (by linarith)⟩

/-- A small dual constant forces a large logarithm somewhere. -/
theorem large_log {f : T1 → ℝ} {τ M : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (h : Dual τ f) (hM : ∀ u, |Real.log (f u)| ≤ M) : Real.exp (-(2 * M)) ≤ τ := by
  obtain ⟨c, hc, Lc⟩ := h
  have hZ : ∫ u, f u ∂hU = c 0 := by
    have := hc.coeff 0
    simp only [neg_zero, zpow_zero, one_mul] at this
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  set a := Real.exp (-M) with ha
  have lo : ∀ u, a ≤ f u := fun u => by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (hf0 u), Real.log_exp]; exact (abs_le.1 (hM u)).1
  have hi : c 0 ≤ Real.exp M := by
    rw [← hZ]
    calc ∫ u, f u ∂hU ≤ ∫ _u : T1, Real.exp M ∂hU := by
          refine integral_mono (integrable_of_cont hU hf) (integrable_const _) fun u => ?_
          simp only
          rw [← Real.log_le_log_iff (hf0 u) (Real.exp_pos _), Real.log_exp]
          exact (abs_le.1 (hM u)).2
      _ = _ := by simp
  -- each of `c 1`, `c (-1)` is at most `c 0 - a`
  have bd : ∀ l : ℤ, l ≠ 0 → c l ≤ c 0 - a := by
    intro l hl
    have h1 : ∫ x, zz x ^ (-l) * ((f x - a : ℝ) : ℂ) ∂hU = c l := by
      have e : ∀ x, zz x ^ (-l) * ((f x - a : ℝ) : ℂ) =
          zz x ^ (-l) * (f x : ℂ) - (a : ℂ) * zz x ^ (-l) := fun x => by push_cast; ring
      simp only [e]
      have i1 : Integrable (fun x => zz x ^ (-l) * (f x : ℂ)) hU :=
        intC ((cont_zpow _).mul (Complex.continuous_ofReal.comp hf))
      have i2 : Integrable (fun x => (a : ℂ) * zz x ^ (-l)) hU :=
        intC (continuous_const.mul (cont_zpow _))
      rw [integral_sub i1 i2, hc.coeff, integral_const_mul, int_zpow,
        if_neg (neg_ne_zero.2 hl), mul_zero, sub_zero]
    have h2 : ‖(c l : ℂ)‖ ≤ ∫ x, (f x - a) ∂hU := by
      rw [← h1]
      refine norm_integral_le_of_norm_le (integrable_of_cont hU (by fun_prop))
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, zz_zpow_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (lo x))]
    rw [Complex.norm_real, Real.norm_of_nonneg (hc.pos l).le,
      integral_sub (integrable_of_cont hU hf) (integrable_const _), hZ] at h2
    simpa using h2
  have h1 := Lc 0
  rw [zero_add, zero_sub] at h1
  have b1 := bd 1 (by norm_num)
  have b2 := bd (-1) (by norm_num)
  have p0 := hc.pos 0
  have p1 := hc.pos 1
  have p2 := hc.pos (-1)
  have h3 : c 1 * c (-1) ≤ (c 0 - a) ^ 2 := by nlinarith
  have h4 : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
  have ha0 : 0 < a := Real.exp_pos _
  -- `(1 - τ) c₀² ≤ (c₀ - a)²`, hence `2 a c₀ - a² ≤ τ c₀²`
  have h5 : (1 - τ) * c 0 ^ 2 ≤ (c 0 - a) ^ 2 :=
    (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans (h1.trans h3)
  have h6 : a ≤ c 0 := by linarith
  have h7 : a * c 0 ≤ τ * c 0 ^ 2 := by nlinarith
  have h8 : a ≤ τ * c 0 := by
    have : a * c 0 ≤ (τ * c 0) * c 0 := by rw [mul_assoc, ← sq]; exact h7
    exact le_of_mul_le_mul_right this p0
  have hτ0 : 0 ≤ τ := by
    by_contra! hc'
    nlinarith
  have h9 : a ≤ τ * Real.exp M := h8.trans (mul_le_mul_of_nonneg_left hi hτ0)
  have h10 := mul_le_mul_of_nonneg_right h9 ha0.le
  have e1 : a * a = Real.exp (-(2 * M)) := by rw [ha, ← Real.exp_add]; congr 1; ring
  have e2 : τ * Real.exp M * a = τ := by
    rw [ha, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [e1, e2] at h10

theorem dual_wilson {β : ℝ} (hβ : 8 ≤ β) : Dual (8 / β) (wilsonW u1 β) := by
  refine ⟨_, rep_wilson (by linarith), fun k => ?_⟩
  have h := bes_LC (h := β / 2) (by linarith) k
  rw [show 4 / (β / 2) = 8 / β by field_simp; norm_num] at h
  have h2 := div_le_div_of_nonneg_right h (sq_pos_of_pos (Real.exp_pos β)).le
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> field_simp

/-- **U(1) stays at weak coupling for `e^{β/5}` steps** (`b = 2`, `d = 4`, `β ≥ 2·10¹⁰`): at every
such step the weight still has `|log f_n| ≥ (1/2) log (β/16)` somewhere. -/
theorem u1_slow {β : ℝ} (hβ : 2 * 10 ^ 10 ≤ β) {n : ℕ} (hn : (n : ℝ) ≤ Real.exp (β / 5)) :
    ∃ u, 1 / 2 * Real.log (β / 16) ≤ |Real.log (mkFlow hU 2 4 (wilsonW u1 β) n u)| := by
  have hβ0 : 0 < β := by linarith
  have hD := u1_flow (continuous_wilsonW u1 β) (wilsonW_pos u1 β) (τ := 8 / β) (by positivity)
    (by rw [mul_div_assoc', div_le_iff₀ hβ0]; linarith) (dual_wilson (by linarith)) n (by
      have e : 2 / (8 / β) = β / 4 := by field_simp; norm_num
      rw [e]
      have h1 : (n : ℝ) * Real.exp (-(β / 4)) ≤ Real.exp (-(β / 20)) := by
        calc _ ≤ Real.exp (β / 5) * Real.exp (-(β / 4)) :=
              mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(β / 20)) ≤ 8 / β / 12 := by
        have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ β / 20 by positivity)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        refine le_trans ?_ h3
        rw [show (8 / β / 12)⁻¹ = 3 / 2 * β by field_simp; norm_num]
        nlinarith
      linarith)
  have hc := mkFlow_cont_pos hU (continuous_wilsonW u1 β) (wilsonW_pos u1 β) 2 4 n
  have cL : Continuous fun u => |Real.log (mkFlow hU 2 4 (wilsonW u1 β) n u)| :=
    (hc.1.log fun u => (hc.2 u).ne').abs
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : T1), trivial⟩ cL.continuousOn
  refine ⟨u, ?_⟩
  have h := large_log hc.1 hc.2 hD fun v => hu (Set.mem_univ v)
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, show 2 * (8 / β) = (β / 16)⁻¹ by field_simp; norm_num, Real.log_inv] at h2
  linarith

/-- **Separation.** Same recursion, same coupling, `b = 2`, `d = 4`, `β ≥ 2·10¹⁰`: SU(2) has
`|log f_n| ≤ 1` at every step from `147 β + 200` on, and U(1) has `|log f_n| ≥ 10` somewhere at
every step up to `e^{β/5}`. -/
theorem su2_u1_separation {β : ℝ} (hβ : 2 * 10 ^ 10 ≤ β) :
    (∀ n : ℕ, 147 * β + 200 ≤ n → ∀ u, |Real.log (mkFlow hS 2 4 (wilsonW UGroup.su2 β) n u)| ≤ 1) ∧
    (∀ n : ℕ, (n : ℝ) ≤ Real.exp (β / 5) →
      ∃ u, 10 ≤ |Real.log (mkFlow hU 2 4 (wilsonW u1 β) n u)|) := by
  constructor
  · intro n hn u
    have h1 : (1 : ℝ) ≤ n := by linarith
    refine su2_linear_steps (by linarith) le_rfl le_rfl one_pos (by exact_mod_cast h1) ?_ u
    have h2 : Real.log (Real.pi ^ 2 / 1) ≤ 2.32 := by
      rw [div_one, Real.log_pow]
      have h3 := Real.log_le_sub_one_of_pos (show 0 < Real.pi / Real.exp 1 by positivity)
      rw [Real.log_div Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h3
      have h4 : Real.pi / Real.exp 1 ≤ 1.16 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]
        have := Real.exp_one_gt_d9; have := Real.pi_lt_d2
        norm_num at *; linarith
      push_cast; linarith
    push_cast
    linarith
  · intro n hn
    obtain ⟨u, hu⟩ := u1_slow hβ hn
    refine ⟨u, le_trans ?_ hu⟩
    have : 20 ≤ Real.log (β / 16) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc Real.exp 1 ^ 20 ≤ 2.72 ^ 20 := by gcongr; norm_num at h1 ⊢; linarith
        _ ≤ 1.25 * 10 ^ 9 := by norm_num
        _ ≤ _ := by linarith
    linarith

end YangMills.TrackBE

#print axioms YangMills.TrackBE.u1_step
#print axioms YangMills.TrackBE.u1_slow
#print axioms YangMills.TrackBE.su2_u1_separation
