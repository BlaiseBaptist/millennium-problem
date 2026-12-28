import MassGap.FiniteGauge
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Changing the boundary step by step

Contraction is asked for two good boundaries `U` and `V`. A proof wants to go from `U` to `V` in small steps, and the fields on the way are
not typical. Here: couplings up to a symmetry can be put together along **any** path. The fields on the way need not lie in a good set,
and a step from `W` to `g · W` is free.

* `CoupledUpTo.refl_move`: a gauge transformation of the boundary costs nothing;
* `CoupledUpTo.trans`: two steps, the disagreements add;
* `CoupledUpTo.chain`: any number of steps;
* `contractsUpTo_of_paths`: contraction from paths. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Finset YangMills.LocalBox ProbabilityTheory

/-! ## Gluing two laws along a common marginal -/

theorem exists_glue {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {γ₁ γ₂ : Measure (Z × Z)} [IsProbabilityMeasure γ₁]
    [IsProbabilityMeasure γ₂] (h : γ₁.fst = γ₂.fst) : ∃ π : Measure (Z × (Z × Z)), IsProbabilityMeasure π ∧
      π.map (fun p => (p.1, p.2.1)) = γ₁ ∧ π.map (fun p => (p.1, p.2.2)) = γ₂ := by
  refine ⟨γ₁.fst ⊗ₘ (γ₁.condKernel ×ₖ γ₂.condKernel), inferInstance, ?_, ?_⟩
  · have e := Measure.compProd_map (μ := γ₁.fst) (κ := γ₁.condKernel ×ₖ γ₂.condKernel) (f := Prod.fst) measurable_fst
    rw [show (γ₁.condKernel ×ₖ γ₂.condKernel).map Prod.fst = γ₁.condKernel from by rw [← Kernel.fst_eq, Kernel.fst_prod],
      γ₁.disintegrate γ₁.condKernel] at e
    exact e.symm
  · have e := Measure.compProd_map (μ := γ₁.fst) (κ := γ₁.condKernel ×ₖ γ₂.condKernel) (f := Prod.snd) measurable_snd
    rw [show (γ₁.condKernel ×ₖ γ₂.condKernel).map Prod.snd = γ₂.condKernel from by rw [← Kernel.snd_eq, Kernel.snd_prod]] at e
    rw [show (γ₁.fst ⊗ₘ γ₂.condKernel) = γ₂ from by rw [h]; exact γ₂.disintegrate γ₂.condKernel] at e
    exact e.symm

variable {Γ T X Q : Type*} [Group Γ] [MeasurableSpace Γ] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] [MeasurableEq X]
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {v : (T → X) → ℝ} {D : Finset Q}

theorem dis_triangle (z : Q) (U W V : T → X) : dis cell z U V ≤ dis cell z U W + dis cell z W V := by
  by_cases h : ∃ e, cell e = z ∧ U e ≠ V e
  · obtain ⟨e, rfl, he⟩ := h
    by_cases h1 : U e = W e
    · have h2 : W e ≠ V e := h1 ▸ he
      rw [dis_eq_one he, dis_eq_one h2]; linarith [dis_nonneg (cell := cell) (z := cell e) (U := U) (V := W)]
    · rw [dis_eq_one he, dis_eq_one h1]; linarith [dis_nonneg (cell := cell) (z := cell e) (U := W) (V := V)]
  · push Not at h
    rw [dis_eq_zero h]; exact add_nonneg dis_nonneg dis_nonneg

namespace CoupledUpTo
variable {σ : Sym Γ ρ μ v} {U V W : T → X} {γ γ₁ γ₂ : Measure ((T → X) × (T → X))}

/-- Move both configurations by one random symmetry. The disagreement stays, and the marginals become true laws, not only on invariants. -/
theorem randomize (c : CoupledUpTo σ cell D U V γ) : ∃ γ' : Measure ((T → X) × (T → X)), CoupledUpTo σ cell D U V γ' ∧
    (∀ z, ∫ q, dis cell z q.1 q.2 ∂γ' = ∫ q, dis cell z q.1 q.2 ∂γ) ∧
    (∀ f ∈ bounded T X, ∫ q, f q.1 ∂γ' = heat μ cell v D (fun W => ∫ h, f (σ.move h W) ∂ρ) U) ∧
    ∀ f ∈ bounded T X, ∫ q, f q.2 ∂γ' = heat μ cell v D (fun W => ∫ h, f (σ.move h W) ∂ρ) V := by
  haveI := c.prob
  let Φ : ((T → X) × (T → X)) × Γ → (T → X) × (T → X) := fun p => (σ.move p.2 p.1.1, σ.move p.2 p.1.2)
  have mΦ : Measurable Φ := (σ.measurable_move.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (σ.measurable_move.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have mean : ∀ {k : (T → X) × (T → X) → ℂ}, Measurable k → (∃ C : ℝ, ∀ q, ‖k q‖ ≤ C) →
      ∫ q, k q ∂((γ.prod ρ).map Φ) = ∫ q, ∫ h, k (Φ (q, h)) ∂ρ ∂γ := fun {k} mk ⟨C, hC⟩ => by
    rw [integral_map mΦ.aemeasurable mk.aestronglyMeasurable]
    exact integral_prod (fun p => k (Φ p)) (Integrable.of_bound (mk.comp mΦ).aestronglyMeasurable C (.of_forall fun p => hC _))
  have avg : ∀ f ∈ bounded T X, (fun W => ∫ h, f (σ.move h W) ∂ρ) ∈ bounded T X ∧ σ.Inv fun W => ∫ h, f (σ.move h W) ∂ρ := fun f hf => by
    obtain ⟨mf, C, hC⟩ := hf
    refine ⟨⟨((mf.comp σ.measurable_move).stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable, C, fun W => ?_⟩, fun g W => ?_⟩
    · have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun h => f (σ.move h W)) (C := C) (.of_forall fun h => hC _)
      simpa using this
    · simp_rw [← σ.move_mul]
      exact integral_shift (σ.right g) (F := fun h => f (σ.move h W)) (mf.comp (σ.measurable_move.comp (measurable_id.prodMk measurable_const)))
  have l : ∀ f ∈ bounded T X, ∫ q, f q.1 ∂((γ.prod ρ).map Φ) = heat μ cell v D (fun W => ∫ h, f (σ.move h W) ∂ρ) U := fun f hf => by
    rw [mean (k := fun q => f q.1) (hf.1.comp measurable_fst) (hf.2.imp fun C hC q => hC _)]
    exact c.left _ (avg f hf).1 (avg f hf).2
  have r : ∀ f ∈ bounded T X, ∫ q, f q.2 ∂((γ.prod ρ).map Φ) = heat μ cell v D (fun W => ∫ h, f (σ.move h W) ∂ρ) V := fun f hf => by
    rw [mean (k := fun q => f q.2) (hf.1.comp measurable_snd) (hf.2.imp fun C hC q => hC _)]
    exact c.right _ (avg f hf).1 (avg f hf).2
  have same : ∀ f : (T → X) → ℂ, σ.Inv f → (fun W => ∫ h, f (σ.move h W) ∂ρ) = f := fun f hf => by
    funext W; simp_rw [hf _ W]; simp
  refine ⟨_, ⟨Measure.isProbabilityMeasure_map mΦ.aemeasurable, fun f hf hi => ?_, fun f hf hi => ?_⟩, fun z => ?_, l, r⟩
  · rw [l f hf, same f hi]
  · rw [r f hf, same f hi]
  · rw [integral_map mΦ.aemeasurable measurable_dis.aestronglyMeasurable]
    have e : ∀ p : ((T → X) × (T → X)) × Γ, dis cell z (Φ p).1 (Φ p).2 = dis cell z p.1.1 p.1.2 := fun p => σ.dis_move _ _ _ _
    simp_rw [e]
    have := integral_fun_fst (μ := γ) (ν := ρ) fun q : (T → X) × (T → X) => dis cell z q.1 q.2
    simpa using this

theorem symm (c : CoupledUpTo σ cell D U V γ) : CoupledUpTo σ cell D V U (γ.map Prod.swap) := by
  haveI := c.prob
  refine ⟨Measure.isProbabilityMeasure_map measurable_swap.aemeasurable, fun f hf hi => ?_, fun f hf hi => ?_⟩
  · exact (integral_map (f := fun q : (T → X) × (T → X) => f q.1) measurable_swap.aemeasurable (hf.1.comp measurable_fst).aestronglyMeasurable).trans
      (c.right f hf hi)
  · exact (integral_map (f := fun q : (T → X) × (T → X) => f q.2) measurable_swap.aemeasurable (hf.1.comp measurable_snd).aestronglyMeasurable).trans
      (c.left f hf hi)

/-- **Two steps.** Nothing is asked of the field `W` on the way. -/
theorem trans [StandardBorelSpace X] (c₁ : CoupledUpTo σ cell D U W γ₁) (c₂ : CoupledUpTo σ cell D W V γ₂) : ∃ γ,
    CoupledUpTo σ cell D U V γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ (∫ q, dis cell z q.1 q.2 ∂γ₁) + ∫ q, dis cell z q.1 q.2 ∂γ₂ := by
  obtain ⟨α, a, da, -, ra⟩ := c₁.randomize
  obtain ⟨β, b, db, lb, -⟩ := c₂.randomize
  haveI := a.prob
  haveI := b.prob
  haveI : Nonempty (T → X) := ⟨U⟩
  have ms : Measurable (Prod.swap : (T → X) × (T → X) → _) := measurable_swap
  haveI : IsProbabilityMeasure (α.map Prod.swap) := Measure.isProbabilityMeasure_map ms.aemeasurable
  -- the two laws of the field on the way agree
  have mid : (α.map Prod.swap).fst = β.fst := by
    ext S hS
    have hb : (S.indicator fun _ => (1 : ℂ)) ∈ bounded T X := ⟨measurable_const.indicator hS, 1, fun W => by
      by_cases h : W ∈ S <;> simp [h]⟩
    have key := (ra _ hb).trans (lb _ hb).symm
    have i1 : ∫ q, S.indicator (fun _ => (1 : ℂ)) q.2 ∂α = (α.real (Prod.snd ⁻¹' S) : ℂ) := by
      rw [show (fun q : (T → X) × (T → X) => S.indicator (fun _ => (1 : ℂ)) q.2) = (Prod.snd ⁻¹' S).indicator fun _ => (1 : ℂ) from rfl,
        integral_indicator_const _ (measurable_snd hS)]; simp
    have i2 : ∫ q, S.indicator (fun _ => (1 : ℂ)) q.1 ∂β = (β.real (Prod.fst ⁻¹' S) : ℂ) := by
      rw [show (fun q : (T → X) × (T → X) => S.indicator (fun _ => (1 : ℂ)) q.1) = (Prod.fst ⁻¹' S).indicator fun _ => (1 : ℂ) from rfl,
        integral_indicator_const _ (measurable_fst hS)]; simp
    rw [i1, i2] at key
    have k2 : α.real (Prod.snd ⁻¹' S) = β.real (Prod.fst ⁻¹' S) := by exact_mod_cast key
    rw [Measure.fst_apply hS, Measure.fst_apply hS, Measure.map_apply ms (measurable_fst hS)]
    exact (measureReal_eq_measureReal_iff).1 k2
  obtain ⟨π, pπ, h1, h2⟩ := exists_glue mid
  have m1 : Measurable fun p : (T → X) × ((T → X) × (T → X)) => (p.1, p.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m2 : Measurable fun p : (T → X) × ((T → X) × (T → X)) => (p.1, p.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  -- integrals over the glued law
  have I1 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : (T → X) × (T → X) → E}, StronglyMeasurable k →
      ∫ p, k (p.2.1, p.1) ∂π = ∫ q, k q ∂α := fun {E} _ _ {k} mk => by
    have e1 := integral_map (μ := π) m1.aemeasurable (f := fun q => k q.swap) (mk.comp_measurable ms).aestronglyMeasurable
    rw [h1, integral_map (f := fun q => k q.swap) ms.aemeasurable (mk.comp_measurable ms).aestronglyMeasurable] at e1
    exact e1.symm
  have I2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : (T → X) × (T → X) → E}, StronglyMeasurable k →
      ∫ p, k (p.1, p.2.2) ∂π = ∫ q, k q ∂β := fun {E} _ _ {k} mk => by
    have e1 := integral_map (μ := π) m2.aemeasurable (f := k) mk.aestronglyMeasurable
    rw [h2] at e1
    exact e1.symm
  refine ⟨π.map Prod.snd, ⟨Measure.isProbabilityMeasure_map measurable_snd.aemeasurable, fun f hf hi => ?_, fun f hf hi => ?_⟩, fun z => ?_⟩
  · rw [integral_map (f := fun q : (T → X) × (T → X) => f q.1) measurable_snd.aemeasurable (hf.1.comp measurable_fst).aestronglyMeasurable, ← a.left f hf hi]
    exact I1 (k := fun q => f q.1) (hf.1.comp measurable_fst).stronglyMeasurable
  · rw [integral_map (f := fun q : (T → X) × (T → X) => f q.2) measurable_snd.aemeasurable (hf.1.comp measurable_snd).aestronglyMeasurable, ← b.right f hf hi]
    exact I2 (k := fun q => f q.2) (hf.1.comp measurable_snd).stronglyMeasurable
  · have md : Measurable fun q : (T → X) × (T → X) => dis cell z q.1 q.2 := measurable_dis
    have bd : ∀ {k : (T → X) × ((T → X) × (T → X)) → (T → X) × (T → X)}, Measurable k → Integrable (fun p => dis cell z (k p).1 (k p).2) π :=
      fun {k} mk => Integrable.of_bound (md.comp mk).aestronglyMeasurable 1 (.of_forall fun q => by
        rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
    rw [integral_map measurable_snd.aemeasurable md.aestronglyMeasurable, ← da z, ← db z,
      ← I1 (k := fun q => dis cell z q.1 q.2) md.stronglyMeasurable, ← I2 (k := fun q => dis cell z q.1 q.2) md.stronglyMeasurable,
      ← integral_add (bd (k := fun p => (p.2.1, p.1)) ((measurable_fst.comp measurable_snd).prodMk measurable_fst)) (bd (k := fun p => (p.1, p.2.2)) m2)]
    exact integral_mono (bd (k := Prod.snd) measurable_snd) ((bd (k := fun p => (p.2.1, p.1)) ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).add
      (bd (k := fun p => (p.1, p.2.2)) m2)) fun p => dis_triangle z _ _ _

/-- **A gauge transformation of the boundary is free.** -/
theorem refl_move (mv : Measurable v) {D' : Finset Q} (s : Split cell v D D') (hv : ∀ U, 0 < v U) (hZ : ∀ U, 0 < s.Z μ U) (g : Γ) (U : T → X) :
    ∃ γ, CoupledUpTo σ cell D U (σ.move g U) γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ = 0 := by
  obtain ⟨γ, c, hγ⟩ := s.coupling_diag (hv U) (hv U) mv (hZ U) (hZ U) fun _ _ _ => rfl
  haveI := c.prob
  refine ⟨γ, ⟨c.prob, fun f hf _ => c.left f hf, fun f hf hi => (c.right f hf).trans (σ.heat_inv mv D hf.1 hi g U).symm⟩, fun z => ?_⟩
  have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
    filter_upwards [hγ, c.left_out, c.right_out] with q h1 h2 h3
    refine dis_eq_zero fun e _ => ?_
    by_cases he : cell e ∈ D
    · exact h1 e he
    · rw [h2 e he, h3 e he]
  rw [integral_congr_ae this]; simp

/-- **Any number of steps.** -/
theorem chain [StandardBorelSpace X] {n : ℕ} (W : ℕ → T → X) {c : ℕ → Q → ℝ}
    (h : ∀ j < n + 1, ∃ γ, CoupledUpTo σ cell D (W j) (W (j + 1)) γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ c j z) :
    ∃ γ, CoupledUpTo σ cell D (W 0) (W (n + 1)) γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ j ∈ range (n + 1), c j z := by
  induction n with
  | zero => obtain ⟨γ, a, b⟩ := h 0 (by omega); exact ⟨γ, a, fun z => by simpa using b z⟩
  | succ n ih =>
    obtain ⟨γ₁, a₁, b₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨γ₂, a₂, b₂⟩ := h (n + 1) (by omega)
    obtain ⟨γ, a, b⟩ := a₁.trans a₂
    exact ⟨γ, a, fun z => by rw [sum_range_succ]; linarith [b z, b₁ z, b₂ z]⟩

end CoupledUpTo

/-- **Contraction from paths.** For each good pair there is a path of arbitrary configurations. Each step has a coupling up to gauge, and the
costs of the steps add up to what the pair may cost. -/
theorem contractsUpTo_of_paths [StandardBorelSpace X] {ι : Type*} [Fintype ι] {σ : Sym Γ ρ μ v} {G : ι → Set (T → X)} {Λ : ι → Finset Q} {δ : ℝ}
    {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (paths : ∀ i U V, U ∈ G i → V ∈ G i → ∃ (n : ℕ) (W : ℕ → T → X) (c : ℕ → Q → ℝ), W 0 = U ∧ W (n + 1) = V ∧
      (∀ j < n + 1, ∃ γ, CoupledUpTo σ cell (Λ i) (W j) (W (j + 1)) γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ c j z) ∧
      ∀ z, ∑ j ∈ range (n + 1), c j z ≤ ∑ y, k i y z * dis cell y U V)
    (small : ∀ z, ∑ i, ∑ y, k i y z ≤ Fintype.card ι - δ * #{i | z ∈ Λ i}) : ContractsUpTo σ cell G Λ δ := by
  refine ⟨k, k0, fun i U V gU gV => ?_, small⟩
  obtain ⟨n, W, c, rfl, rfl, h, tot⟩ := paths i U V gU gV
  obtain ⟨γ, a, b⟩ := CoupledUpTo.chain W h
  exact ⟨γ, a, fun z => (b z).trans (tot z)⟩

/-- The links of a matrix group form a standard Borel space, so the path theorem applies to the Wilson weight. -/
instance {d : ℕ} (G : YangMillsMassGap.G5A.UGroup d) : StandardBorelSpace G.carrier :=
  haveI : PolishSpace (Matrix (Fin d) (Fin d) ℂ) := inferInstanceAs (PolishSpace (Fin d → Fin d → ℂ))
  haveI : PolishSpace G.carrier := G.isClosed'.polishSpace
  inferInstance

end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.CoupledUpTo.refl_move
#print axioms YangMills.FiniteGauge.contractsUpTo_of_paths
