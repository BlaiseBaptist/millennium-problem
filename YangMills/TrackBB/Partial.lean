import DobGibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Track BB, tools: partial integration, sectors, and logarithms along a path

* `PI σ Λ f V`: integrate the coordinates in `Λ` of `f`, the others frozen at `V`.
* `sector`: complex values that pairwise differ by a factor `e^w`, `|w| ≤ δ ≤ 2`, have an average of
  modulus at least `cos (δ/2)` times the average modulus.
* `exp_path`: `|F'| ≤ δ |F|` along `[0,1]` gives `F 1 = e^w F 0` with `|w| ≤ δ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Function

namespace YangMills.TrackBB

/-! ## Sectors -/

theorem im_close {w w' v : ℂ} {δ : ℝ} (hδ : δ ≤ 2) (hw : ‖w‖ ≤ δ) (hw' : ‖w'‖ ≤ δ)
    (hv : ‖v‖ ≤ δ) (h : Complex.exp w = Complex.exp v * Complex.exp w') :
    w.im - w'.im ≤ δ := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him : w.im = v.im + w'.im + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h1 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm w').trans hw')
  have h3 := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
  have hpi := Real.pi_gt_three
  have hn1 : n < 1 := by
    by_contra hc
    have : (1 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hc
    nlinarith
  have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 (by simpa using hn1)
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem integrable_cont {E : Type*} [NormedAddCommGroup E] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have : IsCompact (Set.range f) := isCompact_range hf
  refine Integrable.of_bound (hf.stronglyMeasurable_of_hasCompactSupport ?_).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)
  exact HasCompactSupport.of_compactSpace f

/-- **Sector lemma.** -/
theorem sector (μ : Measure X) [IsProbabilityMeasure μ] {h : X → ℂ} (hc : Continuous h) {δ : ℝ}
    (hδ : δ ≤ 2) (hpair : ∀ x y, ∃ w : ℂ, ‖w‖ ≤ δ ∧ h x = Complex.exp w * h y) :
    Real.cos (δ / 2) * ∫ x, ‖h x‖ ∂μ ≤ ‖∫ x, h x ∂μ‖ := by
  haveI : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨y₀⟩ := ‹Nonempty X›
  choose w hw hwe using fun x => hpair x y₀
  by_cases hy : h y₀ = 0
  · have h0 : ∀ x, h x = 0 := fun x => by rw [hwe x, hy, mul_zero]
    simp [h0]
  have hdiff : ∀ x y, (w x).im - (w y).im ≤ δ := fun x y => by
    obtain ⟨v, hv, hve⟩ := hpair x y
    refine im_close hδ (hw x) (hw y) hv ?_
    apply mul_right_cancel₀ hy
    rw [← hwe x, hve, hwe y, mul_assoc]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hw y₀)
  have hba : BddAbove (Set.range fun x => (w x).im) :=
    ⟨(w y₀).im + δ, by rintro _ ⟨x, rfl⟩; have := hdiff x y₀; dsimp only; linarith⟩
  set M := sSup (Set.range fun x => (w x).im) with hM
  have hle : ∀ x, (w x).im ≤ M := fun x => le_csSup hba ⟨x, rfl⟩
  have hge : ∀ x, M - δ ≤ (w x).im := fun x => by
    have : M ≤ (w x).im + δ := csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨y, rfl⟩; have := hdiff y x; dsimp only; linarith)
    linarith
  set m := M - δ / 2 with hm
  -- rotate by the centre
  set q : ℂ := Complex.exp (-(m * Complex.I)) * (starRingEnd ℂ (h y₀) / ‖h y₀‖) with hq
  have hn0 : (‖h y₀‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hy
  have hqn : ‖q‖ = 1 := by
    rw [hq, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn0,
      mul_one, Complex.norm_exp]
    simp
  have hre : ∀ x, (q * h x).re = ‖h x‖ * Real.cos ((w x).im - m) := fun x => by
    have e1 : q * h x = (‖h y₀‖ : ℂ) * Complex.exp (w x - m * Complex.I) := by
      have hcc : starRingEnd ℂ (h y₀) * h y₀ = (‖h y₀‖ : ℂ) * ‖h y₀‖ := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hnc : (‖h y₀‖ : ℂ) ≠ 0 := by exact_mod_cast hn0
      rw [hq, hwe x, sub_eq_add_neg, Complex.exp_add]
      field_simp
      linear_combination hcc
    have e2 : ‖h x‖ = Real.exp (w x).re * ‖h y₀‖ := by
      rw [hwe x, norm_mul, Complex.norm_exp]
    rw [e1, Complex.re_ofReal_mul, Complex.exp_re, e2]
    simp
    ring
  have hcos : ∀ x, Real.cos (δ / 2) ≤ Real.cos ((w x).im - m) := fun x => by
    rw [← Real.cos_abs ((w x).im - m)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
    · have := Real.pi_gt_three; linarith
    · rw [abs_le]; constructor <;> [have := hge x; have := hle x] <;> linarith
  calc Real.cos (δ / 2) * ∫ x, ‖h x‖ ∂μ = ∫ x, Real.cos (δ / 2) * ‖h x‖ ∂μ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x, (q * h x).re ∂μ := by
        refine integral_mono ((integrable_cont μ hc.norm).const_mul _)
          (integrable_cont μ (Complex.continuous_re.comp (continuous_const.mul hc))) fun x => ?_
        dsimp only
        rw [hre x, mul_comm]
        exact mul_le_mul_of_nonneg_left (hcos x) (norm_nonneg _)
    _ = (q * ∫ x, h x ∂μ).re := by
        rw [← integral_const_mul]
        exact integral_re (integrable_cont μ (continuous_const.mul hc))
    _ ≤ ‖q * ∫ x, h x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x, h x ∂μ‖ := by rw [norm_mul, hqn, one_mul]

/-! ## Logarithm along a path -/

theorem exp_path {F F' : ℝ → ℂ} {δ : ℝ} (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    (h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, F s ≠ 0)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖F' s‖ ≤ δ * ‖F s‖) :
    ∃ w : ℂ, ‖w‖ ≤ δ ∧ F 1 = Complex.exp w * F 0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  -- clamp the parameter so that the quotient is continuous on the whole line
  let κ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hκ : Continuous κ := by fun_prop
  have hκm : ∀ s, κ s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hκe : ∀ s ∈ Set.Icc (0 : ℝ) 1, κ s = s := fun s hs => by
    simp only [κ]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let r : ℝ → ℂ := fun s => F' (κ s) / F (κ s)
  have hr : Continuous r := (hF'.comp hκ).div (hFc.comp hκ) fun s => h0 _ (hκm s)
  have hrb : ∀ s, ‖r s‖ ≤ δ := fun s => by
    have hp := norm_pos_iff.2 (h0 _ (hκm s))
    simp only [r]; rw [norm_div, div_le_iff₀ hp]; exact hb _ (hκm s)
  let g : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, r s
  have hg : ∀ t, HasDerivAt g (r t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t * Complex.exp (-g t) = F 0 * Complex.exp (-g 0) := by
    refine constant_of_has_deriv_right_zero (by
      exact (hFc.mul (Complex.continuous_exp.comp (continuous_iff_continuousAt.2
        fun s => (hg s).continuousAt).neg)).continuousOn) fun t ht => ?_
    have h1 := (hF t).mul (hg t).neg.cexp
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have e : F' t * Complex.exp (-g t) + F t * (Complex.exp (-g t) * -r t) = 0 := by
      have : r t = F' t / F t := by simp only [r]; rw [hκe t ht']
      rw [this]; field_simp [h0 t ht']; ring
    have h2 : HasDerivAt (fun t => F t * Complex.exp (-g t)) 0 t := by
      rw [← e]; exact h1
    exact h2.hasDerivWithinAt
  refine ⟨g 1, ?_, ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := δ)
      (f := r) fun s _ => hrb s
    simpa [g] using this
  · have h1 := hconst 1 ⟨zero_le_one, le_rfl⟩
    have h2 : g 0 = 0 := by simp [g]
    rw [h2, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at h1
    rw [← h1]; field_simp [Complex.exp_ne_zero]

/-! ## Differentiating `∫ g e^{a + z b}` -/

theorem hasDerivAt_expInt (μ : Measure X) [IsProbabilityMeasure μ] {g a b : X → ℂ}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ x, g x * Complex.exp (a x + z * b x) ∂μ)
      (∫ x, g x * b x * Complex.exp (a x + z₀ * b x) ∂μ) z₀ := by
  obtain ⟨Cg, hCg⟩ := (isCompact_range hg).isBounded.exists_norm_le
  obtain ⟨Ca, hCa⟩ := (isCompact_range ha).isBounded.exists_norm_le
  obtain ⟨Cb, hCb⟩ := (isCompact_range hb).isBounded.exists_norm_le
  have hg' : ∀ x, ‖g x‖ ≤ |Cg| := fun x => (hCg _ ⟨x, rfl⟩).trans (le_abs_self _)
  have ha' : ∀ x, ‖a x‖ ≤ |Ca| := fun x => (hCa _ ⟨x, rfl⟩).trans (le_abs_self _)
  have hb' : ∀ x, ‖b x‖ ≤ |Cb| := fun x => (hCb _ ⟨x, rfl⟩).trans (le_abs_self _)
  have hcont : ∀ z : ℂ, Continuous fun x => g x * Complex.exp (a x + z * b x) := fun z =>
    hg.mul (Complex.continuous_exp.comp (ha.add (continuous_const.mul hb)))
  have hcont' : ∀ z : ℂ, Continuous fun x => g x * b x * Complex.exp (a x + z * b x) := fun z =>
    (hg.mul hb).mul (Complex.continuous_exp.comp (ha.add (continuous_const.mul hb)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ)
    (s := Metric.ball z₀ 1) (x₀ := z₀)
    (F := fun z x => g x * Complex.exp (a x + z * b x))
    (F' := fun z x => g x * b x * Complex.exp (a x + z * b x))
    (bound := fun _ => |Cg| * |Cb| * Real.exp (|Ca| + (‖z₀‖ + 1) * |Cb|))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z => (integrable_cont μ (hcont z)).aestronglyMeasurable)
    (integrable_cont μ (hcont z₀)) (integrable_cont μ (hcont' z₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x z hz => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun x z _ => ?_)).2
  · have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by rwa [mem_ball_iff_norm] at hz
      have h2 := norm_le_norm_add_norm_sub' z z₀
      linarith
    rw [norm_mul, norm_mul, Complex.norm_exp]
    refine mul_le_mul (mul_le_mul (hg' x) (hb' x) (norm_nonneg _) (abs_nonneg _))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul]
    exact add_le_add (ha' x) (mul_le_mul hzn (hb' x) (norm_nonneg _) (by positivity))
  · have h := (((hasDerivAt_id z).mul_const (b x)).const_add (a x)).cexp.const_mul (g x)
    have e : g x * b x * Complex.exp (a x + z * b x)
        = g x * (Complex.exp (a x + id z * b x) * (1 * b x)) := by simp only [id]; ring
    rw [e]; exact h

/-! ## Partial integration -/

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate the coordinates in `Λ`; the others are frozen at `V`. -/
def PI (σ : Measure S) (Λ : Finset I) (f : (I → S) → E) (V : I → S) : E :=
  ∫ U, f (Λ.piecewise U V) ∂(Measure.pi fun _ : I => σ)

omit [Fintype I] [CompactSpace S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S]
  [BorelSpace S] in
theorem continuous_piecewise₂ (Λ : Finset I) :
    Continuous fun p : (I → S) × (I → S) => Λ.piecewise p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ Λ
  · simp only [Finset.piecewise_eq_of_mem _ _ _ h]; fun_prop
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]; fun_prop

variable (σ : Measure S) [IsProbabilityMeasure σ]

theorem continuous_PI (Λ : Finset I) {f : (I → S) → E} (hf : Continuous f) :
    Continuous (PI σ Λ f) := by
  have h2 : Continuous (Function.uncurry fun (V U : I → S) => f (Λ.piecewise U V)) :=
    hf.comp ((continuous_piecewise₂ Λ).comp continuous_swap)
  have h3 := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : I => σ) h2 isCompact_univ
  simp only [Measure.restrict_univ] at h3
  exact h3

theorem PI_empty (f : (I → S) → E) [CompleteSpace E] (V : I → S) : PI σ ∅ f V = f V := by
  simp [PI]

theorem PI_insert [CompleteSpace E] {Λ : Finset I} {j : I} (hj : j ∉ Λ) {f : (I → S) → E}
    (hf : Continuous f) (V : I → S) :
    PI σ (insert j Λ) f V = ∫ x, PI σ Λ f (update V j x) ∂σ := by
  have hmp := Dob.measurePreserving_update (I := I) σ j
  have hc1 : Continuous fun U : I → S => f ((insert j Λ).piecewise U V) :=
    hf.comp ((continuous_piecewise₂ _).comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous fun p : S × (I → S) => f (Λ.piecewise p.2 (update V j p.1)) :=
    hf.comp ((continuous_piecewise₂ _).comp (continuous_snd.prodMk
      (continuous_const.update j continuous_fst)))
  have e : ∀ (U : I → S) (s : S),
      (insert j Λ).piecewise (update U j s) V = Λ.piecewise U (update V j s) := fun U s => by
    funext i
    by_cases hi : i = j
    · subst hi; simp [Finset.piecewise, hj]
    · by_cases hiΛ : i ∈ Λ <;> simp [Finset.piecewise, hi, hiΛ]
  unfold PI
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable
    (integrable_cont _ hc1).aestronglyMeasurable, integral_prod_symm]
  · simp only [e]
  · simp only [e]
    exact integrable_cont _ (hc2.comp continuous_swap)

/-- `g` does not depend on the coordinates outside `A`. -/
def Dep {F : Type*} (A : Finset I) (g : (I → S) → F) : Prop :=
  ∀ U j s, j ∉ A → g (update U j s) = g U

omit [Fintype I] [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] in
theorem Dep.piecewise {F : Type*} {A : Finset I} {g : (I → S) → F} (hg : Dep A g) {Λ : Finset I}
    (h : Disjoint Λ A) (U V : I → S) : g (Λ.piecewise U V) = g V := by
  induction Λ using Finset.induction_on with
  | empty => simp
  | insert j Λ hj ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [Finset.piecewise_insert, hg _ _ _ h.1, ih h.2]

theorem PI_mul_of_dep {A : Finset I} {g : (I → S) → ℂ} (hg : Dep A g) {Λ : Finset I}
    (h : Disjoint Λ A) (f : (I → S) → ℂ) (V : I → S) :
    PI σ Λ (fun U => g U * f U) V = g V * PI σ Λ f V := by
  unfold PI
  simp only [hg.piecewise h]
  exact integral_const_mul _ _

theorem PI_union [CompleteSpace E] {Λ B : Finset I} (h : Disjoint B Λ) {f : (I → S) → E}
    (hf : Continuous f) (V : I → S) :
    PI σ (B ∪ Λ) f V = PI σ B (PI σ Λ f) V := by
  induction B using Finset.induction_on generalizing V with
  | empty => rw [Finset.empty_union, PI_empty]
  | insert j B hj ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [Finset.insert_union, PI_insert σ (by simp [hj, h.1]) hf, PI_insert σ hj (continuous_PI σ Λ hf)]
    simp only [ih h.2]

end YangMills.TrackBB
