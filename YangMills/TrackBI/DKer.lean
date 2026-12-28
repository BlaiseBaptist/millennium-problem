import YangMills.TrackG.Compare
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.WithDensity

/-!
# Track BI, part 12: Markov kernels with a continuous positive density

`dker ν K` is the kernel `x ↦ K x y dν(y)`. It blocks any continuous positive weight exactly, and
two such kernels compose to a third one, with density `∫ K₁ x y K₂ y z dν(y)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMills.TrackG

noncomputable section

namespace YangMills.TrackBI

variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]

/-- A continuous positive density, normalized in the second variable. -/
structure IsDens (ν : Measure Y) (K : X → Y → ℝ) : Prop where
  cont : Continuous (Function.uncurry K)
  pos : ∀ x y, 0 < K x y
  norm : ∀ x, ∫ y, K x y ∂ν = 1

/-- The kernel with density `K`. -/
def dker (ν : Measure Y) [IsProbabilityMeasure ν] (K : X → Y → ℝ) : Kernel X Y :=
  Kernel.withDensity (Kernel.const X ν) fun x y => ENNReal.ofReal (K x y)

theorem integrable_cont {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {ν : Measure Y} [IsProbabilityMeasure ν] {K : X → Y → ℝ}

theorem IsDens.meas (h : IsDens ν K) :
    Measurable (Function.uncurry fun x y => ENNReal.ofReal (K x y)) :=
  ENNReal.measurable_ofReal.comp h.cont.measurable

theorem IsDens.contx (h : IsDens ν K) (x : X) : Continuous fun y => K x y :=
  h.cont.comp (Continuous.prodMk_right x)

theorem IsDens.conty (h : IsDens ν K) (y : Y) : Continuous fun x => K x y :=
  h.cont.comp (Continuous.prodMk_left y)

theorem IsDens.measx (h : IsDens ν K) (x : X) : Measurable fun y => ENNReal.ofReal (K x y) :=
  ENNReal.measurable_ofReal.comp (h.contx x).measurable

theorem dker_apply (h : IsDens ν K) (x : X) :
    dker ν K x = ν.withDensity fun y => ENNReal.ofReal (K x y) := by
  rw [dker, Kernel.withDensity_apply _ h.meas, Kernel.const_apply]

theorem dker_markov (h : IsDens ν K) : IsMarkovKernel (dker ν K) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [dker_apply h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_cont (h.contx x))
      (Filter.Eventually.of_forall fun y => (h.pos x y).le), h.norm, ENNReal.ofReal_one]

/-- The density of the image of the weight `w`. -/
def push (μ : Measure X) (K : X → Y → ℝ) (w : X → ℝ) (y : Y) : ℝ := ∫ x, w x * K x y ∂μ

theorem continuous_push {μ : Measure X} [IsProbabilityMeasure μ] (h : IsDens ν K) {w : X → ℝ}
    (hw : Continuous w) : Continuous (push μ K w) := by
  have hc : Continuous (Function.uncurry fun (y : Y) (x : X) => w x * K x y) :=
    (hw.comp continuous_snd).mul (h.cont.comp continuous_swap)
  have := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this

theorem integral_pos_cont {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (integrable_cont hf)]
  rw [show Function.support f = Set.univ from
    Set.eq_univ_of_forall fun x => (hp x).ne', measure_univ]
  exact one_pos

/-- **Exact blocking** of a continuous positive weight by a density kernel. -/
theorem isBlocked_push {μ : Measure X} [IsProbabilityMeasure μ] (h : IsDens ν K) {w : X → ℝ}
    (hw : Continuous w) (hp : ∀ x, 0 < w x) : IsBlocked μ ν (dker ν K) w (push μ K w) where
  pos y := integral_pos_cont (hw.mul (h.conty y))
    fun x => mul_pos (hp x) (h.pos x y)
  integrable := integrable_cont (continuous_push h hw)
  push := by
    have hwm : Measurable fun x => ENNReal.ofReal (w x) :=
      ENNReal.measurable_ofReal.comp hw.measurable
    have hm : Measurable (Function.uncurry fun (x : X) (y : Y) => ENNReal.ofReal (w x * K x y)) :=
      ENNReal.measurable_ofReal.comp ((hw.comp continuous_fst).mul h.cont).measurable
    ext s hs
    rw [Measure.bind_apply hs (dker ν K).aemeasurable, withDensity_apply _ hs,
      lintegral_withDensity_eq_lintegral_mul _ hwm ((dker ν K).measurable_coe hs)]
    have e1 : ∀ x, ((fun x => ENNReal.ofReal (w x)) * fun x => dker ν K x s) x =
        ∫⁻ y in s, ENNReal.ofReal (w x * K x y) ∂ν := fun x => by
      rw [Pi.mul_apply, dker_apply h, withDensity_apply _ hs, ← lintegral_const_mul _
        (h.measx x)]
      exact lintegral_congr fun y => (ENNReal.ofReal_mul (hp x).le).symm
    have e2 : ∀ y, ENNReal.ofReal (push μ K w y) = ∫⁻ x, ENNReal.ofReal (w x * K x y) ∂μ :=
      fun y => ofReal_integral_eq_lintegral_ofReal
        (integrable_cont (hw.mul (h.conty y)))
        (Filter.Eventually.of_forall fun x => (mul_pos (hp x) (h.pos x y)).le)
    simp only [e1, e2]
    exact lintegral_lintegral_swap hm.aemeasurable

/-- **Exact blocking composes.** -/
theorem isBlocked_comp {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {μ : Measure Ω} {ν : Measure Ω'} {ξ : Measure Ω''} {κ : Kernel Ω Ω'}
    {κ' : Kernel Ω' Ω''} {w : Ω → ℝ} {ρ : Ω' → ℝ} {τ : Ω'' → ℝ} (h : IsBlocked μ ν κ w ρ)
    (h' : IsBlocked ν ξ κ' ρ τ) : IsBlocked μ ξ (κ' ∘ₖ κ) w τ where
  pos := h'.pos
  integrable := h'.integrable
  push := by
    rw [← h'.push, ← h.push, Measure.comp_assoc]

/-- The density of a composite. -/
def compD (ν : Measure Y) (K : X → Y → ℝ) (K' : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∫ y, K x y * K' y z ∂ν

/-- **Composition law.** The composite of two density kernels is the density kernel of `compD`. -/
theorem dker_comp {ξ : Measure Z} [IsProbabilityMeasure ξ] {K' : Y → Z → ℝ} (h : IsDens ν K)
    (h' : IsDens ξ K') : dker ξ K' ∘ₖ dker ν K = dker ξ (compD ν K K') ∧
      IsDens ξ (compD ν K K') := by
  have hc : ∀ x, Continuous (K x) := h.contx
  have hb := fun x => isBlocked_push (μ := ν) h' (hc x) (h.pos x)
  have hcont : Continuous (Function.uncurry (compD ν K K')) := by
    have hj : Continuous (Function.uncurry fun (p : X × Z) (y : Y) => K p.1 y * K' y p.2) :=
      (h.cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (h'.cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    have := continuous_parametric_integral_of_continuous (μ := ν) hj isCompact_univ
    simp only [Measure.restrict_univ] at this
    exact this
  have hd : IsDens ξ (compD ν K K') := by
    refine ⟨hcont, fun x z => (hb x).pos z, fun x => ?_⟩
    haveI := dker_markov h'
    exact ((hb x).integral_eq (integrable_cont (hc x)) fun y => (h.pos x y).le).trans (h.norm x)
  refine ⟨?_, hd⟩
  ext1 x
  rw [Kernel.comp_apply, dker_apply h, dker_apply hd]
  exact (hb x).push

/-- **Equivariance.** If `T` carries `ν` to `ν'` and `K' x' (T y) = K x y`, the kernel of `K'` at `x'`
is the image under `T` of the kernel of `K` at `x`. -/
theorem dker_map {X' Y' : Type*} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X'] [TopologicalSpace Y']
    [CompactSpace Y'] [T2Space Y'] [SecondCountableTopology Y'] [MeasurableSpace Y'] [BorelSpace Y']
    {ν' : Measure Y'} [IsProbabilityMeasure ν'] {K' : X' → Y' → ℝ} (h : IsDens ν K)
    (h' : IsDens ν' K') {T : Y → Y'} (hT : MeasurePreserving T ν ν') {x : X} {x' : X'}
    (hK : ∀ y, K' x' (T y) = K x y) : (dker ν K x).map T = dker ν' K' x' := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, dker_apply h, dker_apply h',
    withDensity_apply _ (hT.measurable hs), withDensity_apply _ hs,
    ← hT.setLIntegral_comp_preimage hs (h'.measx x')]
  simp only [hK]

end YangMills.TrackBI
