import YangMills.TrackG.Disintegration

/-!
# Track BI, part 1: reflection positivity through lattice sites, abstractly

`ι` indexes independent variables with common law `μ`; `s i` is `0` on the reflection planes, `1`
on one side and `2` on the other. If `F₀` depends on the planes, `F₁` on the planes and side `1`,
`F₂` on the planes and side `2`, then, conditionally on the planes, `F₁` and `F₂` are independent.
A measure preserving `Θ` that fixes the planes and commutes with overwriting them then gives
`(∫ F₀ F₁ F₂)² ≤ (∫ F₀ F₁ (F₁ ∘ Θ)) (∫ F₀ F₂ (F₂ ∘ Θ))`   (`reflect_cs`).
No sign or positive-definiteness condition is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMills.TrackG

noncomputable section

namespace YangMills.TrackBI

variable {ι X : Type*} [Fintype ι] [Group X] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (s : ι → Fin 3)

/-- Overwrite the plane variables. -/
abbrev ow (V : {i // s i = 0} → X) (U : ι → X) : ι → X := owr Subtype.val V U

theorem ow_plane (V : {i // s i = 0} → X) (U : ι → X) {i : ι} (h : s i = 0) :
    ow s V U i = V ⟨i, h⟩ := by
  have hex : ∃ y : {i // s i = 0}, y.val = i := ⟨⟨i, h⟩, rfl⟩
  have e : hex.choose = ⟨i, h⟩ := Subtype.ext hex.choose_spec
  rw [ow, owr, dif_pos hex, e]

theorem ow_off (V : {i // s i = 0} → X) (U : ι → X) {i : ι} (h : s i ≠ 0) :
    ow s V U i = U i := by
  rw [ow, owr, dif_neg]
  rintro ⟨y, rfl⟩
  exact h y.2

theorem continuous_ow : Continuous fun p : ({i // s i = 0} → X) × (ι → X) => ow s p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : s i = 0
  · simp only [ow_plane s _ _ h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [ow_off s _ _ h]
    exact (continuous_apply _).comp continuous_snd

theorem intC {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_ow {F : (ι → X) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(Measure.pi fun _ : ι => μ) =
      ∫ V, ∫ U, F (ow s V U) ∂(Measure.pi fun _ : ι => μ) ∂(Measure.pi fun _ => μ) := by
  have h := owr_map μ (c := (Subtype.val : {i // s i = 0} → ι)) Subtype.val_injective
  conv_lhs => rw [← h, integral_map (measurable_owr _).aemeasurable hF.aestronglyMeasurable]
  exact integral_prod (fun p : ({i // s i = 0} → X) × (ι → X) => F (ow s p.1 p.2))
    (intC (hF.comp (continuous_ow s)))

/-- `F` depends only on the variables with `s i ≠ k`. -/
def Off (k : Fin 3) (F : (ι → X) → ℝ) : Prop :=
  ∀ U U' : ι → X, (∀ i, s i ≠ k → U i = U' i) → F U = F U'

theorem inner_indep {F₁ F₂ : (ι → X) → ℝ} (h1 : Continuous F₁) (h2 : Continuous F₂)
    (l1 : Off s 2 F₁) (l2 : Off s 1 F₂) (V : {i // s i = 0} → X) :
    ∫ U, F₁ (ow s V U) * F₂ (ow s V U) ∂(Measure.pi fun _ : ι => μ) =
      (∫ U, F₁ (ow s V U) ∂(Measure.pi fun _ : ι => μ)) *
        ∫ U, F₂ (ow s V U) ∂(Measure.pi fun _ : ι => μ) := by
  classical
  let S : Fin 3 → Finset ι := fun k => Finset.univ.filter fun i => s i = k
  have mS : ∀ {k i}, i ∈ S k ↔ s i = k := by intro k i; simp [S]
  let ext : ∀ k, (S k → X) → ι → X := fun k r i => if h : i ∈ S k then r ⟨i, h⟩ else 1
  have ce : ∀ k, Continuous (ext k) := fun k => continuous_pi fun i => by
    by_cases h : i ∈ S k
    · simp only [ext, dif_pos h]; exact continuous_apply _
    · simp only [ext, dif_neg h]; exact continuous_const
  have ci : iIndepFun (fun (i : ι) (U : ι → X) => U i) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hd : Disjoint (S 1) (S 2) := Finset.disjoint_left.2 fun i h h' => by
    rw [mS] at h h'; rw [h] at h'; exact absurd h' (by decide)
  have hi := ci.indepFun_finset (S 1) (S 2) hd fun i => measurable_pi_apply i
  have cV : Continuous fun U : ι → X => ow s V U :=
    (continuous_ow s).comp (Continuous.prodMk_right V)
  have m1 : Measurable fun r => F₁ (ow s V (ext 1 r)) :=
    (h1.comp (cV.comp (ce 1))).measurable
  have m2 : Measurable fun r => F₂ (ow s V (ext 2 r)) :=
    (h2.comp (cV.comp (ce 2))).measurable
  have hi' := hi.comp m1 m2
  have e1 : (fun U : ι → X => F₁ (ow s V U)) =
      (fun r => F₁ (ow s V (ext 1 r))) ∘ fun U (i : S 1) => U i := by
    funext U
    refine l1 _ _ fun i hi => ?_
    by_cases h0 : s i = 0
    · rw [ow_plane s _ _ h0, ow_plane s _ _ h0]
    · have : i ∈ S 1 := by rw [mS]; generalize s i = k at *; fin_cases k <;> simp_all
      rw [ow_off s _ _ h0, ow_off s _ _ h0]; simp only [ext, dif_pos this]
  have e2 : (fun U : ι → X => F₂ (ow s V U)) =
      (fun r => F₂ (ow s V (ext 2 r))) ∘ fun U (i : S 2) => U i := by
    funext U
    refine l2 _ _ fun i hi => ?_
    by_cases h0 : s i = 0
    · rw [ow_plane s _ _ h0, ow_plane s _ _ h0]
    · have : i ∈ S 2 := by rw [mS]; generalize s i = k at *; fin_cases k <;> simp_all
      rw [ow_off s _ _ h0, ow_off s _ _ h0]; simp only [ext, dif_pos this]
  rw [← e1, ← e2] at hi'
  exact hi'.integral_fun_mul_eq_mul_integral (h1.comp cV).aestronglyMeasurable
    (h2.comp cV).aestronglyMeasurable

/-- **Conditional independence given the planes.** -/
theorem integral_three {F₀ F₁ F₂ : (ι → X) → ℝ} (h0 : Continuous F₀) (h1 : Continuous F₁)
    (h2 : Continuous F₂) (l0 : ∀ U U' : ι → X, (∀ i, s i = 0 → U i = U' i) → F₀ U = F₀ U')
    (l1 : Off s 2 F₁) (l2 : Off s 1 F₂) :
    ∫ U, F₀ U * (F₁ U * F₂ U) ∂(Measure.pi fun _ : ι => μ) =
      ∫ V, F₀ (ow s V 1) * ((∫ U, F₁ (ow s V U) ∂(Measure.pi fun _ : ι => μ)) *
        ∫ U, F₂ (ow s V U) ∂(Measure.pi fun _ : ι => μ)) ∂(Measure.pi fun _ => μ) := by
  refine (integral_ow μ s (F := fun U => F₀ U * (F₁ U * F₂ U)) (h0.mul (h1.mul h2))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have e : ∀ U, F₀ (ow s V U) = F₀ (ow s V 1) := fun U =>
    l0 _ _ fun i hi => by rw [ow_plane s _ _ hi, ow_plane s _ _ hi]
  simp only [e]
  rw [integral_const_mul, inner_indep μ s h1 h2 l1 l2 V]

theorem cs_weight {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {w a b : Y → ℝ}
    (hw : Continuous w) (ha : Continuous a) (hb : Continuous b) (w0 : ∀ y, 0 ≤ w y)
    (hA : 0 < ∫ y, w y * (a y * a y) ∂ν) :
    (∫ y, w y * (a y * b y) ∂ν) ^ 2 ≤ (∫ y, w y * (a y * a y) ∂ν) * ∫ y, w y * (b y * b y) ∂ν := by
  set A := ∫ y, w y * (a y * a y) ∂ν
  set B := ∫ y, w y * (b y * b y) ∂ν
  set C := ∫ y, w y * (a y * b y) ∂ν
  have key : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
    have h : t ^ 2 * A - 2 * t * C + B = ∫ y, w y * (t * a y - b y) ^ 2 ∂ν := by
      have i1 : Integrable (fun y => t ^ 2 * (w y * (a y * a y))) ν :=
        (intC (hw.mul (ha.mul ha))).const_mul _
      have i2 : Integrable (fun y => 2 * t * (w y * (a y * b y))) ν :=
        (intC (hw.mul (ha.mul hb))).const_mul _
      have i3 : Integrable (fun y => w y * (b y * b y)) ν := intC (hw.mul (hb.mul hb))
      have j1 := integral_add (i1.sub i2) i3
      have j2 := integral_sub i1 i2
      simp only [Pi.sub_apply] at j1
      rw [j2, integral_const_mul, integral_const_mul] at j1
      rw [← j1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    rw [h]
    exact integral_nonneg fun y => mul_nonneg (w0 y) (sq_nonneg _)
  have h := key (C / A)
  have e : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by field_simp; ring
  rw [e, sub_nonneg, div_le_iff₀ hA] at h
  linarith

/-- **Reflection through lattice sites.** -/
theorem reflect_cs {F₀ F₁ F₂ : (ι → X) → ℝ} (h0 : Continuous F₀) (h1 : Continuous F₁)
    (h2 : Continuous F₂) (p0 : ∀ U, 0 < F₀ U) (p1 : ∀ U, 0 < F₁ U)
    (l0 : ∀ U U' : ι → X, (∀ i, s i = 0 → U i = U' i) → F₀ U = F₀ U')
    (l1 : Off s 2 F₁) (l2 : Off s 1 F₂) {Θ : (ι → X) → ι → X} (hc : Continuous Θ)
    (hΘ : MeasurePreserving Θ (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ))
    (hov : ∀ V U, Θ (ow s V U) = ow s V (Θ U))
    (l1' : Off s 1 (F₁ ∘ Θ)) (l2' : Off s 2 (F₂ ∘ Θ)) :
    (∫ U, F₀ U * (F₁ U * F₂ U) ∂(Measure.pi fun _ : ι => μ)) ^ 2 ≤
      (∫ U, F₀ U * (F₁ U * F₁ (Θ U)) ∂(Measure.pi fun _ : ι => μ)) *
        ∫ U, F₀ U * (F₂ (Θ U) * F₂ U) ∂(Measure.pi fun _ : ι => μ) := by
  have inv : ∀ {F : (ι → X) → ℝ}, Continuous F → ∀ V,
      ∫ U, F (Θ (ow s V U)) ∂(Measure.pi fun _ : ι => μ) =
        ∫ U, F (ow s V U) ∂(Measure.pi fun _ : ι => μ) := fun {F} hF V => by
    have hG : Continuous fun U : ι → X => F (ow s V U) :=
      hF.comp ((continuous_ow s).comp (Continuous.prodMk_right V))
    have := integral_map (φ := Θ) (μ := Measure.pi fun _ : ι => μ) hΘ.measurable.aemeasurable
      (f := fun U => F (ow s V U)) hG.aestronglyMeasurable
    rw [hΘ.map_eq] at this
    simp only [hov]
    exact this.symm
  have e1 := integral_three μ s h0 h1 (h1.comp hc) l0 l1 l1'
  have e2 := integral_three μ s h0 (h2.comp hc) h2 l0 l2' l2
  simp only [Function.comp_apply, inv h1, inv h2] at e1 e2
  have cc : ∀ {F : (ι → X) → ℝ}, Continuous F →
      Continuous fun V => ∫ U, F (ow s V U) ∂(Measure.pi fun _ : ι => μ) := fun {F} hF => by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hF).isBounded.exists_norm_le
    refine continuous_of_dominated (bound := fun _ => C)
      (fun V => (hF.comp ((continuous_ow s).comp (Continuous.prodMk_right V))).aestronglyMeasurable)
      (fun V => Filter.Eventually.of_forall fun U => hC _ ⟨_, trivial, rfl⟩) (integrable_const _)
      (Filter.Eventually.of_forall fun U => hF.comp ((continuous_ow s).comp
        (Continuous.prodMk_left U)))
  have c0 : Continuous fun V : {i // s i = 0} → X => F₀ (ow s V 1) :=
    h0.comp ((continuous_ow s).comp (Continuous.prodMk_left 1))
  rw [integral_three μ s h0 h1 h2 l0 l1 l2, e1, e2]
  refine cs_weight c0 (cc h1) (cc h2) (fun V => (p0 _).le) ?_
  rw [← e1]
  have cp : Continuous fun U => F₀ U * (F₁ U * F₁ (Θ U)) := h0.mul (h1.mul (h1.comp hc))
  have : ∀ U, 0 < F₀ U * (F₁ U * F₁ (Θ U)) := fun U =>
    mul_pos (p0 _) (mul_pos (p1 _) (p1 _))
  rw [integral_pos_iff_support_of_nonneg (fun U => (this U).le) (intC cp)]
  have hs : Function.support (fun U => F₀ U * (F₁ U * F₁ (Θ U))) = Set.univ := by
    ext U; exact iff_of_true (this U).ne' trivial
  rw [hs, measure_univ]
  exact one_pos

end YangMills.TrackBI
