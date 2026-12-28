import MassGap.FiniteGauge

/-! # Gauge transformations inside a block are free already

`ContractsUpTo` allows a gauge transformation after each update. Here: if it acts only on links **inside the block**, it buys nothing. An
ordinary coupling does as well. So the criterion up to gauge can differ from the first one only through gauge transformations that move
links of cells outside the block.

* `heat_move`: the heat bath is covariant;
* `coupling_of_moved`: from a coupling `(q₁, q₂)` and a symmetry `g (q₁, q₂)` inside the block, an ordinary coupling with exactly the
  disagreement of `(q₁, g q₂)`. It is the law of `(h q₁, h g q₂)` with `h` random. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Finset YangMills.LocalBox

variable {Γ T X Q : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {v : (T → X) → ℝ} {D : Finset Q}

/-- **The heat bath is covariant.** -/
theorem heat_move (σ : Sym Γ ρ μ v) (mv : Measurable v) (D : Finset Q) {f : (T → X) → ℂ} (mf : Measurable f) (g : Γ) (U : T → X) :
    heat μ cell v D f (σ.move g U) = heat μ cell v D (fun W => f (σ.move g W)) U := by
  have mg : ∀ W : T → X, Measurable (glue cell D W) := fun W => Split.meas_glue W
  have e1 : ∫ V, v (glue cell D (σ.move g U) V) ∂(Measure.pi fun _ : T => μ) = ∫ V, v (glue cell D U V) ∂(Measure.pi fun _ : T => μ) := by
    rw [← integral_shift (σ.preserving g) (F := fun V => v (glue cell D (σ.move g U) V)) (mv.comp (mg _))]
    congr 1; funext V
    show v (glue cell D (σ.move g U) (σ.move g V)) = _
    rw [σ.glue_move]; exact σ.weight g _
  have e2 : ∫ V, f (glue cell D (σ.move g U) V) * (v (glue cell D (σ.move g U) V) : ℂ) ∂(Measure.pi fun _ : T => μ) =
      ∫ V, f (σ.move g (glue cell D U V)) * (v (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ) := by
    rw [← integral_shift (σ.preserving g) (F := fun V => f (glue cell D (σ.move g U) V) * (v (glue cell D (σ.move g U) V) : ℂ))
      ((mf.comp (mg _)).mul (Complex.measurable_ofReal.comp (mv.comp (mg _))))]
    congr 1; funext V
    rw [σ.glue_move]
    congr 2; exact σ.weight g _
  unfold heat
  rw [e1, e2]

/-- **Gauge freedom inside the block costs nothing and buys nothing.** -/
theorem coupling_of_moved [MeasurableEq X] (σ : Sym Γ ρ μ v) (mv : Measurable v)
    (hZ : ∀ U : T → X, ∫ V, v (glue cell D U V) ∂(Measure.pi fun _ : T => μ) ≠ 0) (inside : ∀ g e x, cell e ∉ D → σ.act g e x = x)
    {U V : T → X} {γ : Measure ((T → X) × (T → X))} (c : Coupling μ cell v D U V γ) {g : (T → X) × (T → X) → Γ} (mg : Measurable g) :
    ∃ γ', Coupling μ cell v D U V γ' ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ' = ∫ q, dis cell z q.1 (σ.move (g q) q.2) ∂γ := by
  haveI := c.prob
  have fixed : ∀ (h : Γ) (W : T → X) e, cell e ∉ D → σ.move h W e = W e := fun h W e he => inside h e (W e) he
  -- the heat bath does not see a symmetry inside the block
  have same : ∀ (h : Γ) (W : T → X) {f : (T → X) → ℂ}, Measurable f → heat μ cell v D (fun W => f (σ.move h W)) W = heat μ cell v D f W :=
    fun h W f mf => by
      rw [← heat_move σ mv D mf h W]
      have e : ∀ V, glue cell D (σ.move h W) V = glue cell D W V := fun V => by
        funext e; by_cases he : cell e ∈ D <;> simp [glue, he, fixed h W e]
      unfold heat
      simp_rw [e]
      rw [if_neg (hZ W), if_neg (hZ W)]
  let Φ : Γ × ((T → X) × (T → X)) → (T → X) × (T → X) := fun p => (σ.move p.1 p.2.1, σ.move (p.1 * g p.2) p.2.2)
  have mΦ : Measurable Φ := (σ.measurable_move.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (σ.measurable_move.comp ((measurable_fst.mul (mg.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have mean : ∀ {k : (T → X) × (T → X) → ℂ}, Measurable k → (∃ C : ℝ, ∀ q, ‖k q‖ ≤ C) →
      ∫ q, k q ∂((ρ.prod γ).map Φ) = ∫ q, ∫ h, k (Φ (h, q)) ∂ρ ∂γ := fun {k} mk ⟨C, hC⟩ => by
    rw [integral_map mΦ.aemeasurable mk.aestronglyMeasurable]
    exact integral_prod_symm (fun p => k (Φ p)) (Integrable.of_bound (mk.comp mΦ).aestronglyMeasurable C (.of_forall fun p => hC _))
  have swap : ∀ {k : Γ → (T → X) × (T → X) → ℂ}, (Measurable fun p : Γ × ((T → X) × (T → X)) => k p.1 p.2) → (∃ C : ℝ, ∀ h q, ‖k h q‖ ≤ C) →
      ∫ q, ∫ h, k h q ∂ρ ∂γ = ∫ h, ∫ q, k h q ∂γ ∂ρ := fun {k} mk ⟨C, hC⟩ =>
    integral_integral_swap (f := fun q h => k h q) (Integrable.of_bound (mk.comp measurable_swap).aestronglyMeasurable C (.of_forall fun p => hC _ _))
  have ae : ∀ {p : (T → X) × (T → X) → Prop}, MeasurableSet {q | p q} → (∀ᵐ q ∂γ, ∀ h, p (Φ (h, q))) → ∀ᵐ q ∂((ρ.prod γ).map Φ), p q :=
    fun {p} mp hp => by
      rw [ae_map_iff mΦ.aemeasurable mp]
      have : ∀ᵐ x ∂(ρ.prod γ), ∀ h, p (Φ (h, x.2)) := Measure.quasiMeasurePreserving_snd.ae hp
      filter_upwards [this] with x hx using hx x.1
  have mout : ∀ U : T → X, MeasurableSet {W : T → X | ∀ e, cell e ∉ D → W e = U e} := fun U => by
    have : {W : T → X | ∀ e, cell e ∉ D → W e = U e} = ⋂ e, ⋂ (_ : cell e ∉ D), (fun W => W e) ⁻¹' {U e} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => measurable_pi_apply e (measurableSet_singleton _)
  have mpos : MeasurableSet {W : T → X | 0 < v W} := measurableSet_lt measurable_const mv
  refine ⟨(ρ.prod γ).map Φ, ⟨Measure.isProbabilityMeasure_map mΦ.aemeasurable, fun f hf => ?_, fun f hf => ?_, ?_, ?_, ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨C, hC⟩ := hf.2
    rw [mean (k := fun q => f q.1) (hf.1.comp measurable_fst) ⟨C, fun q => hC _⟩,
      swap (k := fun h q => f (σ.move h q.1)) (hf.1.comp (σ.measurable_move.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
        ⟨C, fun _ _ => hC _⟩]
    have : ∀ h, ∫ q, f (σ.move h q.1) ∂γ = heat μ cell v D f U := fun h => by
      rw [c.left (fun W => f (σ.move h W)) ⟨hf.1.comp (σ.measurable_move' h), C, fun _ => hC _⟩, same h U hf.1]
    simp_rw [this]; simp
  · obtain ⟨C, hC⟩ := hf.2
    rw [mean (k := fun q => f q.2) (hf.1.comp measurable_snd) ⟨C, fun q => hC _⟩]
    have r : ∀ q : (T → X) × (T → X), ∫ h, f (σ.move (h * g q) q.2) ∂ρ = ∫ h, f (σ.move h q.2) ∂ρ := fun q =>
      integral_shift (σ.right (g q)) (F := fun h => f (σ.move h q.2)) (hf.1.comp (σ.measurable_move.comp (measurable_id.prodMk measurable_const)))
    show ∫ q, ∫ h, f (σ.move (h * g q) q.2) ∂ρ ∂γ = _
    simp_rw [r]
    rw [swap (k := fun h q => f (σ.move h q.2)) (hf.1.comp (σ.measurable_move.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      ⟨C, fun _ _ => hC _⟩]
    have : ∀ h, ∫ q, f (σ.move h q.2) ∂γ = heat μ cell v D f V := fun h => by
      rw [c.right (fun W => f (σ.move h W)) ⟨hf.1.comp (σ.measurable_move' h), C, fun _ => hC _⟩, same h V hf.1]
    simp_rw [this]; simp
  · exact ae (measurable_fst (mout U)) (c.left_out.mono fun q hq h e he => (fixed _ _ e he).trans (hq e he))
  · exact ae (measurable_snd (mout V)) (c.right_out.mono fun q hq h e he => (fixed _ _ e he).trans (hq e he))
  · exact ae (measurable_fst mpos) (c.left_pos.mono fun q hq h => hq.trans_eq (σ.weight _ _).symm)
  · exact ae (measurable_snd mpos) (c.right_pos.mono fun q hq h => hq.trans_eq (σ.weight _ _).symm)
  · rw [integral_map mΦ.aemeasurable measurable_dis.aestronglyMeasurable]
    have e : ∀ p : Γ × ((T → X) × (T → X)), dis cell z (Φ p).1 (Φ p).2 = dis cell z p.2.1 (σ.move (g p.2) p.2.2) := fun p => by
      show dis cell z (σ.move p.1 p.2.1) (σ.move (p.1 * g p.2) p.2.2) = _
      rw [σ.move_mul, σ.dis_move]
    simp_rw [e]
    have := integral_fun_snd (μ := ρ) (ν := γ) fun q : (T → X) × (T → X) => dis cell z q.1 (σ.move (g q) q.2)
    simpa using this

end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.coupling_of_moved
