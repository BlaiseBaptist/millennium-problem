import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Track PF: Cauchy-Schwarz for the Gaussian kernel

For finite measures and bounded `F`, `G`, the form `∬ F(a) G(b) exp(-(β/2)|p a - q b|²)` obeys the
Cauchy-Schwarz inequality. Shifts of `p` or `q` by constants drop out of the right side. This is
reflection positivity in the form needed for the infrared bound (Fröhlich, Simon, Spencer).
-/

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace YangMills.TrackPF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian weight `exp(-(β/2)|u|²)`. -/
def gk (β : ℝ) (u : E) : ℝ := Real.exp (-(β / 2) * ‖u‖ ^ 2)

theorem gk_pos (β : ℝ) (u : E) : 0 < gk β u := Real.exp_pos _

theorem gk_le_one {β : ℝ} (hβ : 0 ≤ β) (u : E) : gk β u ≤ 1 := by
  unfold gk
  rw [Real.exp_le_one_iff]
  have := sq_nonneg ‖u‖
  nlinarith

theorem gk_neg (β : ℝ) (u : E) : gk β (-u) = gk β u := by simp [gk]

theorem measurable_gk (β : ℝ) : Measurable (gk β : E → ℝ) := by
  unfold gk; fun_prop

/-- The Gaussian weight is an average of cosines. -/
theorem gk_eq_cos {β : ℝ} (hβ : 0 ≤ β) (u : E) :
    gk β u = ∫ ξ, Real.cos (⟪ξ, √β • u⟫_ℝ) ∂(stdGaussian E) := by
  have h := charFun_stdGaussian (E := E) (√β • u)
  rw [charFun_apply] at h
  have h2 := congrArg Complex.re h
  have hi : Integrable (fun ξ : E => Complex.exp (⟪ξ, √β • u⟫_ℝ * Complex.I)) (stdGaussian E) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← RCLike.re_eq_complex_re, ← integral_re hi] at h2
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h2
  have e : ‖√β • u‖ ^ 2 = β * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt hβ]
  have : (-(‖√β • u‖ : ℂ) ^ 2 / 2) = ((-(β / 2) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, e]; push_cast; ring
  rw [h2, this, ← Complex.ofReal_exp, Complex.ofReal_re]
  rfl

section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- `∬ F(a) G(b) exp(-(β/2)|p a - q b|²)`. -/
def gform (β : ℝ) (ρ : Measure A) (σ : Measure B) (p : A → E) (q : B → E) (F : A → ℝ)
    (G : B → ℝ) : ℝ := ∫ z, F z.1 * G z.2 * gk β (p z.1 - q z.2) ∂(ρ.prod σ)

def cosT (β : ℝ) (ρ : Measure A) (p : A → E) (F : A → ℝ) (ξ : E) : ℝ :=
  ∫ a, F a * Real.cos ⟪ξ, √β • p a⟫_ℝ ∂ρ
def sinT (β : ℝ) (ρ : Measure A) (p : A → E) (F : A → ℝ) (ξ : E) : ℝ :=
  ∫ a, F a * Real.sin ⟪ξ, √β • p a⟫_ℝ ∂ρ

variable {ρ : Measure A} {σ : Measure B} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
  {p : A → E} {q : B → E} {F : A → ℝ} {G : B → ℝ}

theorem intT (hp : Measurable p) (hF : Measurable F) {c : ℝ}
    (hc : ∀ a, |F a| ≤ c) {f : ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1) (β : ℝ) :
    Integrable (fun z : E × A => F z.2 * f ⟪z.1, √β • p z.2⟫_ℝ) ((stdGaussian E).prod ρ) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) c (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hc _) (hf1 _) (abs_nonneg _) ((abs_nonneg _).trans (hc z.2))).trans
    (mul_one c).le

theorem gform_eq {β : ℝ} (hβ : 0 ≤ β) (hp : Measurable p) (hq : Measurable q)
    (hF : Measurable F)
    (hG : Measurable G) {c d : ℝ} (hc : ∀ a, |F a| ≤ c) (hd : ∀ b, |G b| ≤ d) :
    gform β ρ σ p q F G = ∫ ξ, (cosT β ρ p F ξ * cosT β σ q G ξ + sinT β ρ p F ξ * sinT β σ q G ξ)
      ∂(stdGaussian E) := by
  have h1 : gform β ρ σ p q F G = ∫ z : A × B, ∫ ξ : E,
      F z.1 * G z.2 * Real.cos ⟪ξ, √β • (p z.1 - q z.2)⟫_ℝ ∂(stdGaussian E) ∂(ρ.prod σ) := by
    unfold gform
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only []
    rw [gk_eq_cos hβ, integral_const_mul]
  rw [h1, integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [cosT, sinT]
    rw [← integral_prod_mul, ← integral_prod_mul, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [smul_sub, inner_sub_right, Real.cos_sub]
      ring
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (c * d) (Filter.Eventually.of_forall fun z => ?_)
      have a1 := hc z.1; have a2 := hd z.2
      have b1 := Real.abs_cos_le_one ⟪ξ, √β • p z.1⟫_ℝ
      have b2 := Real.abs_cos_le_one ⟪ξ, √β • q z.2⟫_ℝ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have c1 : |F z.1| * |Real.cos ⟪ξ, √β • p z.1⟫_ℝ| ≤ c := by
        nlinarith [abs_nonneg (F z.1)]
      have c2 : |G z.2| * |Real.cos ⟪ξ, √β • q z.2⟫_ℝ| ≤ d := by
        nlinarith [abs_nonneg (G z.2)]
      exact mul_le_mul c1 c2 (by positivity) ((by positivity : (0:ℝ) ≤ _).trans c1)
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (c * d) (Filter.Eventually.of_forall fun z => ?_)
      have a1 := hc z.1; have a2 := hd z.2
      have b1 := Real.abs_sin_le_one ⟪ξ, √β • p z.1⟫_ℝ
      have b2 := Real.abs_sin_le_one ⟪ξ, √β • q z.2⟫_ℝ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have c1 : |F z.1| * |Real.sin ⟪ξ, √β • p z.1⟫_ℝ| ≤ c := by
        nlinarith [abs_nonneg (F z.1)]
      have c2 : |G z.2| * |Real.sin ⟪ξ, √β • q z.2⟫_ℝ| ≤ d := by
        nlinarith [abs_nonneg (G z.2)]
      exact mul_le_mul c1 c2 (by positivity) ((by positivity : (0:ℝ) ≤ _).trans c1)
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (c * d)
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    have a1 := hc z.1.1; have a2 := hd z.1.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have b := Real.abs_cos_le_one ⟪z.2, √β • (p z.1.1 - q z.1.2)⟫_ℝ
    have c1 : |F z.1.1| * |G z.1.2| ≤ c * d :=
      mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
    nlinarith [mul_nonneg (abs_nonneg (F z.1.1)) (abs_nonneg (G z.1.2))]

theorem measurable_T (hp : Measurable p) (hF : Measurable F) {f : ℝ → ℝ} (hf : Measurable f)
    (β : ℝ) : Measurable fun ξ : E => ∫ a, F a * f ⟪ξ, √β • p a⟫_ℝ ∂ρ := by
  have : StronglyMeasurable (Function.uncurry fun (ξ : E) (a : A) => F a * f ⟪ξ, √β • p a⟫_ℝ) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry; fun_prop
  exact this.integral_prod_right.measurable

theorem abs_T_le {c : ℝ} (hc : ∀ a, |F a| ≤ c) {f : ℝ → ℝ} (hf1 : ∀ t, |f t| ≤ 1)
    (β : ℝ) (ξ : E) : |∫ a, F a * f ⟪ξ, √β • p a⟫_ℝ ∂ρ| ≤ c * ρ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hc _) (hf1 _) (abs_nonneg _) ((abs_nonneg _).trans (hc a))).trans
    (mul_one c).le

/-- **Cauchy-Schwarz for the Gaussian kernel.** -/
theorem gform_sq_le {β : ℝ} (hβ : 0 ≤ β) (hp : Measurable p) (hq : Measurable q)
    (hF : Measurable F) (hG : Measurable G) {c d : ℝ} (hc : ∀ a, |F a| ≤ c)
    (hd : ∀ b, |G b| ≤ d) :
    gform β ρ σ p q F G ^ 2 ≤ gform β ρ ρ p p F F * gform β σ σ q q G G := by
  rw [gform_eq hβ hp hq hF hG hc hd, gform_eq hβ hp hp hF hF hc hc, gform_eq hβ hq hq hG hG hd hd]
  have mc1 := measurable_T (ρ := ρ) hp hF Real.measurable_cos β
  have ms1 := measurable_T (ρ := ρ) hp hF Real.measurable_sin β
  have mc2 := measurable_T (ρ := σ) hq hG Real.measurable_cos β
  have ms2 := measurable_T (ρ := σ) hq hG Real.measurable_sin β
  have bc1 := abs_T_le (ρ := ρ) (p := p) hc Real.abs_cos_le_one β
  have bs1 := abs_T_le (ρ := ρ) (p := p) hc Real.abs_sin_le_one β
  have bc2 := abs_T_le (ρ := σ) (p := q) hd Real.abs_cos_le_one β
  have bs2 := abs_T_le (ρ := σ) (p := q) hd Real.abs_sin_le_one β
  have key : ∀ {f g : E → ℝ} {x y : ℝ}, Measurable f → Measurable g → (∀ ξ, |f ξ| ≤ x) →
      (∀ ξ, |g ξ| ≤ y) → Integrable (fun ξ => f ξ * g ξ) (stdGaussian E) := by
    intro f g x y hf hg hx hy
    refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable (x * y)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hx _) (hy _) (abs_nonneg _) ((abs_nonneg _).trans (hx ξ))
  simp only [cosT, sinT]
  set C1 := fun ξ : E => ∫ a, F a * Real.cos ⟪ξ, √β • p a⟫_ℝ ∂ρ with hC1
  set S1 := fun ξ : E => ∫ a, F a * Real.sin ⟪ξ, √β • p a⟫_ℝ ∂ρ with hS1
  set C2 := fun ξ : E => ∫ a, G a * Real.cos ⟪ξ, √β • q a⟫_ℝ ∂σ with hC2
  set S2 := fun ξ : E => ∫ a, G a * Real.sin ⟪ξ, √β • q a⟫_ℝ ∂σ with hS2
  change (∫ ξ, (C1 ξ * C2 ξ + S1 ξ * S2 ξ) ∂_) ^ 2 ≤
    (∫ ξ, (C1 ξ * C1 ξ + S1 ξ * S1 ξ) ∂_) * ∫ ξ, (C2 ξ * C2 ξ + S2 ξ * S2 ξ) ∂_
  have i1 : Integrable (fun ξ => C1 ξ * C2 ξ + S1 ξ * S2 ξ) (stdGaussian E) :=
    (key mc1 mc2 bc1 bc2).add (key ms1 ms2 bs1 bs2)
  have i2 : Integrable (fun ξ => C1 ξ * C1 ξ + S1 ξ * S1 ξ) (stdGaussian E) :=
    (key mc1 mc1 bc1 bc1).add (key ms1 ms1 bs1 bs1)
  have i3 : Integrable (fun ξ => C2 ξ * C2 ξ + S2 ξ * S2 ξ) (stdGaussian E) :=
    (key mc2 mc2 bc2 bc2).add (key ms2 ms2 bs2 bs2)
  have h : ∀ t : ℝ, 0 ≤ (∫ ξ, (C1 ξ * C1 ξ + S1 ξ * S1 ξ) ∂(stdGaussian E)) * (t * t)
      + (2 * ∫ ξ, (C1 ξ * C2 ξ + S1 ξ * S2 ξ) ∂(stdGaussian E)) * t
      + ∫ ξ, (C2 ξ * C2 ξ + S2 ξ * S2 ξ) ∂(stdGaussian E) := by
    intro t
    have : 0 ≤ ∫ ξ, ((t * C1 ξ + C2 ξ) ^ 2 + (t * S1 ξ + S2 ξ) ^ 2) ∂(stdGaussian E) :=
      integral_nonneg fun ξ => by positivity
    refine this.trans (le_of_eq ?_)
    calc _ = ∫ ξ, (t * t * (C1 ξ * C1 ξ + S1 ξ * S1 ξ) + (2 * t) * (C1 ξ * C2 ξ + S1 ξ * S2 ξ)
          + (C2 ξ * C2 ξ + S2 ξ * S2 ξ)) ∂(stdGaussian E) := by
            congr 1; funext ξ; ring
      _ = _ := by
            have j2 := i2.const_mul (t * t)
            have j1 := i1.const_mul (2 * t)
            have j12 : Integrable (fun ξ => t * t * (C1 ξ * C1 ξ + S1 ξ * S1 ξ)
              + (2 * t) * (C1 ξ * C2 ξ + S1 ξ * S2 ξ)) (stdGaussian E) := j2.add j1
            rw [integral_add j12 i3, integral_add j2 j1, integral_const_mul, integral_const_mul]
            ring
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

end

end YangMills.TrackPF
