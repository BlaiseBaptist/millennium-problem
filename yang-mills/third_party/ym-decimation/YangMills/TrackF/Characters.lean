import YangMills.TrackF.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Track F: SU(2) characters and the Migdal–Kadanoff recursion on coefficients

`chi n u = U_n(Re tr u / 2)` is the character of dimension `n + 1` (`n = 2j`), and
`coef f n = ∫ f χ_n / ((n+1) ∫ f)` the normalized coefficient `c_j`.

* `chi_product`: `∫ χ_n(x u y u⁻¹) du = χ_n(x) χ_n(y) / (n+1)`.
* `coef_mkStep`: `c_n(new) = (c_n(f^ζ))^{b²}`, the recursion (2.19)–(2.22) of Tomboulis at `r = 1`.

Bounds, positivity and the flow of the coefficients are in `Coefficients.lean`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open Polynomial (Chebyshev.U Chebyshev.T)

noncomputable section

namespace YangMills.TrackF

/-- Half the trace, `cos` of the class angle. -/
def ht (u : S2) : ℝ := (trace (u : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

/-- The SU(2) character of dimension `n + 1`. -/
def chi (n : ℕ) (u : S2) : ℝ := (Chebyshev.U ℝ n).eval (ht u)

theorem cont_ht : Continuous ht :=
  (Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const 2

theorem cont_chi (n : ℕ) : Continuous (chi n) := (Polynomial.continuous _).comp cont_ht

theorem ht_eq (u : S2) : ht u = (ea u).re := by
  have := (su2_entries u).1
  unfold ht
  rw [trace_fin_two, this]
  simp [ea]

theorem ht_mul_comm (u v : S2) : ht (u * v) = ht (v * u) := by
  unfold ht
  rw [Submonoid.coe_mul, Submonoid.coe_mul, trace_mul_comm]

theorem ht_conj (g u : S2) : ht (g * u * g⁻¹) = ht u := by
  rw [ht_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem ht_inv (u : S2) : ht u⁻¹ = ht u := by
  unfold ht
  rw [UGroup.coe_inv, star_eq_conjTranspose, trace_conjTranspose]
  simp

theorem ht_torus (s : ℝ) : ht (γsu2 s) = Real.cos s := by
  rw [ht_eq]; exact ph_re s

/-- The class angle of `γ(θ) u γ(φ) u⁻¹` is an affine function of `|u₀₀|²`. -/
theorem ht_double (θ φ : ℝ) (u : S2) : ht (γsu2 θ * (u * γsu2 φ * u⁻¹)) =
    Real.cos (θ - φ) + (Real.cos (θ + φ) - Real.cos (θ - φ)) * qA u := by
  have e0 : ∀ v : S2, ea (γsu2 θ * v) = ph θ * ea v := fun v => by
    have e1 : ea (γsu2 θ) = ph θ := rfl
    have e2 : ec (γsu2 θ) = 0 := rfl
    rw [ea_mul, e1, e2]; simp
  have e3 : ea (u * γsu2 φ * u⁻¹) = ph φ * qA u + ph (-φ) * qB u := by
    have h1 := (su2_entries u).2
    simp only [ea, Submonoid.coe_mul, mul_apply, Fin.sum_univ_two, UGroup.coe_inv, star_apply,
      γsu2, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, h1, qA, qB, ec,
      map_zero, neg_zero, mul_zero, add_zero, zero_add, conj_ph, ← Complex.mul_conj,
      RCLike.star_def, map_neg, Complex.conj_conj]
    ring
  have hB : qB u = 1 - qA u := by linarith [qA_add_qB u]
  rw [ht_eq, e0, e3, hB]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ph_re, ph_im, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.cos_sub]
  ring

/-- `(α - β) ∫₀¹ U_n(β + (α - β) x) dx = (T_{n+1}(α) - T_{n+1}(β)) / (n+1)`. -/
theorem int_U_affine (n : ℕ) (α β : ℝ) :
    (α - β) * ∫ x in (0 : ℝ)..1, (Chebyshev.U ℝ n).eval (β + (α - β) * x) =
      ((Chebyshev.T ℝ (n + 1)).eval α - (Chebyshev.T ℝ (n + 1)).eval β) / (n + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => (Chebyshev.T ℝ (n + 1)).eval (β + (α - β) * x) / (n + 1))
      ((α - β) * (Chebyshev.U ℝ n).eval (β + (α - β) * x)) x := by
    intro x _
    have h1 := (Chebyshev.T ℝ (n + 1)).hasDerivAt (β + (α - β) * x)
    have h2 : HasDerivAt (fun x => β + (α - β) * x) (α - β) x := by
      simpa using ((hasDerivAt_id x).const_mul (α - β)).const_add β
    have h3 := (h1.comp x h2).div_const ((n : ℝ) + 1)
    rw [Polynomial.Chebyshev.T_derivative_eq_U] at h3
    refine h3.congr_deriv ?_
    rw [add_sub_cancel_right, Polynomial.eval_mul, Polynomial.eval_intCast]
    push_cast
    field_simp
  have hc : Continuous fun x : ℝ => (α - β) * (Chebyshev.U ℝ n).eval (β + (α - β) * x) :=
    continuous_const.mul ((Polynomial.continuous _).comp (by fun_prop))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp; ring

/-- The product formula on the torus, for `sin θ sin φ ≠ 0`. -/
theorem chi_torus (n : ℕ) (θ φ : ℝ) (h : Real.sin θ * Real.sin φ ≠ 0) :
    ∫ u, chi n (γsu2 θ * (u * γsu2 φ * u⁻¹)) ∂hS =
      chi n (γsu2 θ) * chi n (γsu2 φ) / (n + 1) := by
  set α := Real.cos (θ + φ) with hα
  set β := Real.cos (θ - φ) with hβ
  have hαβ : α - β = -2 * (Real.sin θ * Real.sin φ) := by
    rw [hα, hβ, Real.cos_add, Real.cos_sub]; ring
  have e1 : ∫ u, chi n (γsu2 θ * (u * γsu2 φ * u⁻¹)) ∂hS =
      ∫ x in (0 : ℝ)..1, (Chebyshev.U ℝ n).eval (β + (α - β) * x) := by
    have := integral_poly ((Chebyshev.U ℝ n).comp
      (Polynomial.C β + Polynomial.C (α - β) * Polynomial.X))
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [chi, ht_double]
    rfl
  have e2 := int_U_affine n α β
  have hT : ∀ t : ℝ, (Chebyshev.T ℝ (n + 1)).eval (Real.cos t) = Real.cos ((n + 1) * t) := by
    intro t
    have := Polynomial.Chebyshev.T_real_cos t (n + 1)
    push_cast at this
    exact this
  have hU : ∀ t : ℝ, chi n (γsu2 t) * Real.sin t = Real.sin ((n + 1) * t) := by
    intro t
    have := Polynomial.Chebyshev.U_real_cos t n
    rw [chi, ht_torus]
    push_cast at this
    exact this
  rw [hα, hβ, hT, hT, ← hα, ← hβ, hαβ, mul_add, mul_sub, Real.cos_add, Real.cos_sub, ← hU,
    ← hU] at e2
  rw [e1, hαβ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) h)
  rw [e2]; field_simp; ring

/-- **Product formula for characters**: `∫ χ_n(x u y u⁻¹) du = χ_n(x) χ_n(y) / (n+1)`. -/
theorem chi_product (n : ℕ) (x y : S2) :
    ∫ u, chi n (x * (u * y * u⁻¹)) ∂hS = chi n x * chi n y / (n + 1) := by
  obtain ⟨v, θ, -, rfl⟩ := su2_cover x
  obtain ⟨w, φ, -, rfl⟩ := su2_cover y
  have e : ∫ u, chi n (v * γsu2 θ * v⁻¹ * (u * (w * γsu2 φ * w⁻¹) * u⁻¹)) ∂hS =
      ∫ u, chi n (γsu2 θ * (u * γsu2 φ * u⁻¹)) ∂hS := by
    rw [← integral_mul_left_eq_self (μ := hS)
      (fun u => chi n (γsu2 θ * (u * γsu2 φ * u⁻¹))) v⁻¹,
      ← integral_mul_right_eq_self (μ := hS)
      (fun u => chi n (γsu2 θ * (v⁻¹ * u * γsu2 φ * (v⁻¹ * u)⁻¹))) w]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [chi]
    congr 1
    rw [← ht_conj v (γsu2 θ * _)]
    congr 1
    group
  have c : ∀ g h : S2, chi n (g * h * g⁻¹) = chi n h := fun g h => by simp only [chi, ht_conj]
  rw [e, c, c]
  -- both sides are continuous in the angles, and equal on a dense set
  have cγ : Continuous γsu2 := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ph] <;> fun_prop
  have cL : Continuous fun p : ℝ × ℝ => ∫ u, chi n (γsu2 p.1 * (u * γsu2 p.2 * u⁻¹)) ∂hS := by
    have hF : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : S2) =>
        chi n (γsu2 p.1 * (u * γsu2 p.2 * u⁻¹))) := by
      refine (cont_chi n).comp ?_
      exact (cγ.comp (continuous_fst.comp continuous_fst)).mul
        ((continuous_snd.mul (cγ.comp (continuous_snd.comp continuous_fst))).mul
          continuous_snd.inv)
    have := continuous_parametric_integral_of_continuous (μ := hS) hF (isCompact_univ (X := S2))
    simpa using this
  have cR : Continuous fun p : ℝ × ℝ => chi n (γsu2 p.1) * chi n (γsu2 p.2) / (n + 1) :=
    (((cont_chi n).comp (cγ.comp continuous_fst)).mul
      ((cont_chi n).comp (cγ.comp continuous_snd))).div_const _
  have dn : Dense {t : ℝ | Real.sin t ≠ 0} := by
    have : {t : ℝ | Real.sin t ≠ 0} = {t : ℝ | Real.sin t = 0}ᶜ := rfl
    rw [this]
    refine Set.Countable.dense_compl ℝ ?_
    have : {t : ℝ | Real.sin t = 0} = Set.range fun k : ℤ => (k : ℝ) * Real.pi := by
      ext t; simp [Real.sin_eq_zero_iff]
    rw [this]; exact Set.countable_range _
  have := Continuous.ext_on (dn.prod dn) cL cR fun p hp => chi_torus n p.1 p.2 (mul_ne_zero hp.1 hp.2)
  exact congrFun this (θ, φ)

/-! ## Coefficients -/

/-- The normalized character coefficient. -/
def coef (f : S2 → ℝ) (n : ℕ) : ℝ := (∫ u, f u * chi n u ∂hS) / ((n + 1) * ∫ u, f u ∂hS)

/-- Class functions. -/
def IsClass (f : S2 → ℝ) : Prop := ∀ g u, f (g * u * g⁻¹) = f u

/-- `∫ g(y) χ_n(x y) dy = χ_n(x) ∫ g χ_n / (n+1)` for class functions `g`. -/
theorem int_chi_shift {g : S2 → ℝ} (hg : Continuous g) (cg : IsClass g) (n : ℕ) (x : S2) :
    ∫ y, g y * chi n (x * y) ∂hS = chi n x * (∫ y, g y * chi n y ∂hS) / (n + 1) := by
  have hχ := cont_chi n
  have h1 : ∀ v : S2, ∫ y, g y * chi n (x * (v * y * v⁻¹)) ∂hS = ∫ y, g y * chi n (x * y) ∂hS := by
    intro v
    rw [← integral_mul_left_eq_self (μ := hS) (fun y => g y * chi n (x * y)) v,
      ← integral_mul_right_eq_self (μ := hS) (fun y => g (v * y) * chi n (x * (v * y))) v⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← mul_assoc, cg v y]
  have h2 : ∫ y, g y * chi n (x * y) ∂hS =
      ∫ v, ∫ y, g y * chi n (x * (v * y * v⁻¹)) ∂hS ∂hS := by
    simp only [h1]; simp
  have hF : Continuous (Function.uncurry fun v y : S2 => g y * chi n (x * (v * y * v⁻¹))) := by
    show Continuous fun p : S2 × S2 => g p.2 * chi n (x * (p.1 * p.2 * p.1⁻¹))
    fun_prop
  rw [h2, integral_integral_swap (integrable_of_cont (hS.prod hS) hF)]
  simp only [integral_const_mul, chi_product]
  rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Convolution multiplies the integrals against characters. -/
theorem int_conv_chi {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) (cg : IsClass g)
    (n : ℕ) : ∫ z, conv hS f g z * chi n z ∂hS =
      (∫ x, f x * chi n x ∂hS) * (∫ y, g y * chi n y ∂hS) / (n + 1) := by
  have hχ := cont_chi n
  have s1 : ∫ z, conv hS f g z * chi n z ∂hS =
      ∫ x, f x * ∫ y, g y * chi n (x * y) ∂hS ∂hS := by
    have h1 : ∀ z, conv hS f g z * chi n z = ∫ x, f x * g (x⁻¹ * z) * chi n z ∂hS := fun z => by
      rw [integral_mul_const]; rfl
    simp only [h1]
    have hF : Continuous (Function.uncurry fun z x : S2 => f x * g (x⁻¹ * z) * chi n z) := by
      show Continuous fun p : S2 × S2 => f p.2 * g (p.2⁻¹ * p.1) * chi n p.1
      fun_prop
    rw [integral_integral_swap (integrable_of_cont (hS.prod hS) hF)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ z, f x * g (x⁻¹ * z) * chi n z ∂hS = f x * ∫ y, g y * chi n (x * y) ∂hS
    rw [← integral_mul_left_eq_self (μ := hS) (fun z => f x * g (x⁻¹ * z) * chi n z) x,
      ← integral_const_mul]
    simp only [inv_mul_cancel_left, mul_assoc]
  rw [s1]
  simp only [int_chi_shift hg cg n]
  rw [mul_div_assoc, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem coef_conv {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) (cg : IsClass g) (n : ℕ) :
    coef (conv hS f g) n = coef f n * coef g n := by
  unfold coef
  rw [int_conv_chi hf hg cg, integral_conv hS hf hg]
  by_cases h1 : ∫ x, f x ∂hS = 0
  · simp [h1]
  by_cases h2 : ∫ x, g x ∂hS = 0
  · simp [h2]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem coef_convPow {g : S2 → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (cg : IsClass g)
    (n j : ℕ) : coef (convPow hS g j) n = coef g n ^ (j + 1) := by
  induction j with
  | zero => simp [convPow]
  | succ j ih => rw [convPow, coef_conv (convPow_cont_pos hS hg hg0 j).1 hg cg, ih, ← pow_succ]

theorem coef_div_const (f : S2 → ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    coef (fun x => f x / c) n = coef f n := by
  unfold coef
  have : ∀ x, f x / c * chi n x = f x * chi n x / c := fun x => by ring
  simp only [this, integral_div]
  field_simp

/-- **The recursion on coefficients**: `c_n(new) = (ĉ_n)^{b²}` with `ĉ = c(f^ζ)`. -/
theorem coef_mkStep {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : IsClass f)
    {b : ℕ} (hb : 1 ≤ b) (ζ n : ℕ) :
    coef (mkStep hS b ζ f) n = coef (fun x => f x ^ ζ) n ^ (b ^ 2) := by
  have hc : Continuous fun y => f y ^ ζ := by fun_prop
  have hp : ∀ x, 0 < f x ^ ζ := fun x => pow_pos (hf0 x) _
  have hb2 : b ^ 2 - 1 + 1 = b ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hb)
  unfold mkStep
  rw [coef_div_const _ (pow_pos (integral_pos_of_cont hS hc hp) _).ne',
    coef_convPow hc hp (fun g u => by simp only [cf g u]), hb2]

end YangMills.TrackF

#print axioms YangMills.TrackF.chi_product
#print axioms YangMills.TrackF.coef_mkStep
