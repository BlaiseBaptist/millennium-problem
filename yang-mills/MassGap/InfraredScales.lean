import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-! # Near independence is passed from coarse to fine fields

**The mass gap is not proved.** `Indep₂ J η`: the two parts of a pair with law `J` are independent up to `η`, tested on functions of absolute
value at most `1`. Let the pair be a pair of far apart slabs of a coarse field, and let `κ` give the finer field in both slabs.

* `Indep₂.step`: if `κ` is close *on average* to a product `p × p'` of separate refinements, up to `ε`, then the finer pair is independent up
  to `η + 3 ε`;
* `near_of_typical`: it is enough that `κ V` is close to the product for coarse fields `V` in one event `G` of the whole torus. The
  complement costs twice its probability;
* `Indep₂.chain`: many steps. The errors add;
* `Indep₂.map`: near independence of the fine pair gives that of a coarse pair computed from it.

This replaces the one-step domination *for every coarse field* of `UltraFixed.md` section 2 by a bound for typical coarse fields. It
carries near independence down the scales. It does not produce it: the coarsest pair has to be nearly independent already, and that is the
infrared problem. Notes: `Infrared.md`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Infrared
open MeasureTheory ProbabilityTheory Finset

section
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Two laws are close, tested on functions of absolute value at most `1`. -/
def Near (μ ν : Measure Z) (η : ℝ) : Prop :=
  ∀ F : Z → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → |∫ z, F z ∂μ - ∫ z, F z ∂ν| ≤ η

theorem Near.symm {μ ν : Measure Z} {η : ℝ} (h : Near μ ν η) : Near ν μ η := fun F m b => by
  rw [abs_sub_comm]; exact h F m b

theorem Near.trans {μ ν ρ : Measure Z} {η ε : ℝ} (h : Near μ ν η) (h' : Near ν ρ ε) : Near μ ρ (η + ε) := fun F m b =>
  (abs_sub_le _ _ _).trans (add_le_add (h F m b) (h' F m b))

theorem Near.mono {μ ν : Measure Z} {η ε : ℝ} (h : Near μ ν η) (e : η ≤ ε) : Near μ ν ε := fun F m b => (h F m b).trans e

theorem Near.map {μ ν : Measure Z} {η : ℝ} (h : Near μ ν η) {f : Z → W} (mf : Measurable f) : Near (μ.map f) (ν.map f) η :=
  fun F m b => by
    rw [integral_map mf.aemeasurable m.aestronglyMeasurable, integral_map mf.aemeasurable m.aestronglyMeasurable]
    exact h _ (m.comp mf) fun z => b _

theorem integrable_of_le {μ : Measure Z} [IsFiniteMeasure μ] {F : Z → ℝ} {c : ℝ} (m : Measurable F) (b : ∀ z, |F z| ≤ c) :
    Integrable F μ :=
  Integrable.of_bound m.aestronglyMeasurable c (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact b z)

theorem abs_integral_le {μ : Measure Z} [IsProbabilityMeasure μ] {F : Z → ℝ} (b : ∀ z, |F z| ≤ 1) : |∫ z, F z ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := 1)
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact b z)
  simpa using this

theorem measurable_inner {κ : Kernel Z W} [IsMarkovKernel κ] {F : W → ℝ} (m : Measurable F) : Measurable fun z => ∫ w, F w ∂κ z :=
  (m.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem integral_bind {κ : Kernel Z W} [IsMarkovKernel κ] {μ : Measure Z} [IsProbabilityMeasure μ] {F : W → ℝ} (m : Measurable F)
    (b : ∀ w, |F w| ≤ 1) : ∫ w, F w ∂(κ ∘ₘ μ) = ∫ z, ∫ w, F w ∂κ z ∂μ := by
  have e : (κ ∘ₖ Kernel.const Unit μ) () = κ ∘ₘ μ := by rw [Kernel.comp_apply, Kernel.const_apply]
  have := Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) (f := F) (by rw [e]; exact integrable_of_le m b)
  rwa [e, Kernel.const_apply] at this

/-- Closeness is kept by any refinement. -/
theorem Near.comp {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {η : ℝ} (h : Near μ ν η) (κ : Kernel Z W)
    [IsMarkovKernel κ] : Near (κ ∘ₘ μ) (κ ∘ₘ ν) η := fun F m b => by
  rw [integral_bind m b, integral_bind m b]
  exact h _ (measurable_inner m) fun z => abs_integral_le b

/-- **Typical coarse fields are enough.** -/
theorem near_of_typical {μ : Measure Z} [IsProbabilityMeasure μ] {κ κ' : Kernel Z W} [IsMarkovKernel κ] [IsMarkovKernel κ'] {G : Set Z}
    (mG : MeasurableSet G) {ε q : ℝ} (hε : 0 ≤ ε) (h : ∀ z ∈ G, Near (κ z) (κ' z) ε) (hq : μ.real Gᶜ ≤ q) :
    Near (κ ∘ₘ μ) (κ' ∘ₘ μ) (ε + 2 * q) := fun F m b => by
  rw [integral_bind m b, integral_bind m b, ← integral_sub
    (integrable_of_le (measurable_inner m) fun z => abs_integral_le b) (integrable_of_le (measurable_inner m) fun z => abs_integral_le b)]
  have i : Integrable (fun z => ε + Gᶜ.indicator (fun _ => (2 : ℝ)) z) μ :=
    (integrable_const _).add ((integrable_const _).indicator mG.compl)
  have := norm_integral_le_of_norm_le (μ := μ) (f := fun z => (∫ w, F w ∂κ z) - ∫ w, F w ∂κ' z) i
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      by_cases hz : z ∈ G
      · rw [Set.indicator_of_notMem (by simpa using hz), add_zero]; exact h z hz F m b
      · rw [Set.indicator_of_mem (by simpa using hz)]
        have h1 := abs_sub (∫ w, F w ∂κ z) (∫ w, F w ∂κ' z)
        have h2 := abs_integral_le (μ := κ z) b
        have h3 := abs_integral_le (μ := κ' z) b
        linarith)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mG.compl), integral_indicator mG.compl, setIntegral_const,
    integral_const, probReal_univ, one_smul, smul_eq_mul, Real.norm_eq_abs] at this
  linarith

end

section Pair
variable {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y']

theorem Near.prod {μ μ' : Measure X} {ν ν' : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {η ε : ℝ} (h : Near μ μ' η) (h' : Near ν ν' ε) : Near (μ.prod ν) (μ'.prod ν') (η + ε) := by
  have a : Near (μ.prod ν) (μ'.prod ν) η := fun F m b => by
    rw [integral_prod _ (integrable_of_le m b), integral_prod _ (integrable_of_le m b)]
    exact h _ (m.stronglyMeasurable.integral_prod_right').measurable fun x => abs_integral_le fun y => b _
  have c : Near (μ'.prod ν) (μ'.prod ν') ε := fun F m b => by
    rw [integral_prod_symm _ (integrable_of_le m b), integral_prod_symm _ (integrable_of_le m b)]
    exact h' _ (m.stronglyMeasurable.integral_prod_left').measurable fun x => abs_integral_le fun y => b _
  exact a.trans c

/-- **The two parts are independent up to `η`.** -/
def Indep₂ (J : Measure (X × X')) (η : ℝ) : Prop := Near J (J.fst.prod J.snd) η

/-- **The way back.** Whatever is read off from the two parts separately is at least as independent. So a coarse field that is computed slab by
slab from the fine one satisfies the starting condition of `Indep₂.chain` whenever the fine slabs are nearly independent. -/
theorem Indep₂.map {J : Measure (X × X')} [IsProbabilityMeasure J] {η : ℝ} (h : Indep₂ J η) {f : X → Y} {f' : X' → Y'} (mf : Measurable f)
    (mf' : Measurable f') : Indep₂ (J.map (Prod.map f f')) η := by
  have e1 : (J.map (Prod.map f f')).fst = J.fst.map f := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (mf.prodMap mf'), Measure.map_map mf measurable_fst]; rfl
  have e2 : (J.map (Prod.map f f')).snd = J.snd.map f' := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (mf.prodMap mf'), Measure.map_map mf' measurable_snd]; rfl
  unfold Indep₂
  rw [e1, e2, Measure.map_prod_map _ _ mf mf']
  exact Near.map h (mf.prodMap mf')

/-- **One step down the scales.** -/
theorem Indep₂.step {J : Measure (X × X')} [IsProbabilityMeasure J] {η ε : ℝ} (h : Indep₂ J η) (κ : Kernel (X × X') (Y × Y'))
    [IsMarkovKernel κ] (p : Kernel X Y) [IsMarkovKernel p] (p' : Kernel X' Y') [IsMarkovKernel p']
    (split : Near (κ ∘ₘ J) ((p ∥ₖ p') ∘ₘ J) ε) : Indep₂ (κ ∘ₘ J) (η + 3 * ε) := by
  have key : Near ((p ∥ₖ p') ∘ₘ J) ((p ∘ₘ J.fst).prod (p' ∘ₘ J.snd)) η := by
    have e : (p ∘ₘ J.fst).prod (p' ∘ₘ J.snd) = (p ∥ₖ p') ∘ₘ (J.fst.prod J.snd) := by
      rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc, Kernel.id_parallelComp_comp_parallelComp_id]
    rw [e]
    exact h.comp (p ∥ₖ p')
  have f1 : ((p ∥ₖ p') ∘ₘ J).fst = p ∘ₘ J.fst := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.fst, lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
    refine lintegral_congr fun x => ?_
    rw [Kernel.parallelComp_apply, ← Measure.fst_apply hs, Measure.fst_prod]
  have f2 : ((p ∥ₖ p') ∘ₘ J).snd = p' ∘ₘ J.snd := by
    ext s hs
    rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.snd, lintegral_map (Kernel.measurable_coe _ hs) measurable_snd]
    refine lintegral_congr fun x => ?_
    rw [Kernel.parallelComp_apply, ← Measure.snd_apply hs, Measure.snd_prod]
  have m1 : Near (p ∘ₘ J.fst) (κ ∘ₘ J).fst ε := by rw [← f1]; exact (split.map measurable_fst).symm
  have m2 : Near (p' ∘ₘ J.snd) (κ ∘ₘ J).snd ε := by rw [← f2]; exact (split.map measurable_snd).symm
  exact ((split.trans key).trans (m1.prod m2)).mono (by linarith)

end Pair

/-- **Many steps. The errors add.** Level `0` is the coarsest. -/
theorem Indep₂.chain {X X' : ℕ → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (X' j)] (J : ∀ j, Measure (X j × X' j))
    [∀ j, IsProbabilityMeasure (J j)] (κ : ∀ j, Kernel (X j × X' j) (X (j + 1) × X' (j + 1))) [∀ j, IsMarkovKernel (κ j)]
    (p : ∀ j, Kernel (X j) (X (j + 1))) [∀ j, IsMarkovKernel (p j)] (p' : ∀ j, Kernel (X' j) (X' (j + 1))) [∀ j, IsMarkovKernel (p' j)]
    (law : ∀ j, J (j + 1) = κ j ∘ₘ J j) {η : ℝ} {ε : ℕ → ℝ} (start : Indep₂ (J 0) η)
    (split : ∀ j, Near (κ j ∘ₘ J j) ((p j ∥ₖ p' j) ∘ₘ J j) (ε j)) (n : ℕ) : Indep₂ (J n) (η + 3 * ∑ j ∈ range n, ε j) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [law n, sum_range_succ, mul_add, ← add_assoc]
    exact ih.step (κ n) (p n) (p' n) (split n)

end YangMills.Infrared

#print axioms YangMills.Infrared.near_of_typical
#print axioms YangMills.Infrared.Indep₂.chain
#print axioms YangMills.Infrared.Indep₂.map
