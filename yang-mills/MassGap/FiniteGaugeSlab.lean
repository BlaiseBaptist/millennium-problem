import MassGap.FiniteCriterion

/-! # Two slices: observables that are gauge invariant in each slice are enough

`BoxIndep` tests every bounded function of the links of two slices. The Wilson law of the torus does not change if the two slices are gauge
transformed **separately**: a gauge transformation of the torus may take any values on the two slices. So the average of a function over
both gauge groups has the same mean, in the joint law and in the product law.

* `sliceGauge`: gauge transformations of one slice;
* `SlabIndepInv`: near independence, tested only by functions with `F (h · x, k · y) = F (x, y)`;
* `slabIndep_of_inv`, `slabIndep_iff_inv`: it is **equivalent** to `SlabIndep`, with the same number;
* `defectAt_le_of_boxIndepInv`: so it gives the box test. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra YangMills.Finite

/-! ## Averaging over a group -/

section Average
variable {Γ Ω Z₁ Z₂ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableSpace Ω] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_shift' {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → α} (h : MeasurePreserving f ν ν) {H : α → ℝ}
    (mH : Measurable H) : ∫ x, H (f x) ∂ν = ∫ x, H x ∂ν := by
  rw [← integral_map (f := H) h.measurable.aemeasurable mH.aestronglyMeasurable, h.map_eq]

theorem integrable_test {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {H : α → ℝ} (mH : Measurable H)
    (bH : ∀ x, |H x| ≤ 1) : Integrable H ν := Integrable.of_bound mH.aestronglyMeasurable 1 (.of_forall bH)

/-- If a group moves the law `P` to itself, and moves the two readings `A` and `B`, then every test function can be replaced by one that is
invariant, with the same mean in the joint law and in the product law. -/
theorem exists_average (right : ∀ h : Γ, MeasurePreserving (fun g => g * h) ρ ρ) {τ : Γ → Ω → Ω} (hτ : ∀ g, MeasurePreserving (τ g) P P)
    {a : Γ → Z₁ → Z₁} {b : Γ → Z₂ → Z₂} (ma : Measurable fun p : Γ × Z₁ => a p.1 p.2) (mb : Measurable fun p : Γ × Z₂ => b p.1 p.2)
    (a_mul : ∀ g h x, a (g * h) x = a g (a h x)) (b_mul : ∀ g h x, b (g * h) x = b g (b h x)) {A : Ω → Z₁} {B : Ω → Z₂} (mA : Measurable A)
    (mB : Measurable B) (hA : ∀ g u, A (τ g u) = a g (A u)) (hB : ∀ g u, B (τ g u) = b g (B u)) {F : Z₁ × Z₂ → ℝ} (mF : Measurable F)
    (hF : ∀ q, |F q| ≤ 1) : ∃ F' : Z₁ × Z₂ → ℝ, Measurable F' ∧ (∀ q, |F' q| ≤ 1) ∧ (∀ k x y, F' (a k x, b k y) = F' (x, y)) ∧
      (∫ u, F' (A u, B u) ∂P = ∫ u, F (A u, B u) ∂P) ∧ ∫ u, ∫ v, F' (A u, B v) ∂P ∂P = ∫ u, ∫ v, F (A u, B v) ∂P ∂P := by
  have mact : Measurable fun p : Γ × (Z₁ × Z₂) => F (a p.1 p.2.1, b p.1 p.2.2) :=
    mF.comp ((ma.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (mb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  refine ⟨fun q => ∫ g, F (a g q.1, b g q.2) ∂ρ, (mact.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable, fun q => ?_, fun k x y => ?_,
    ?_, ?_⟩
  · have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun g => F (a g q.1, b g q.2)) (C := 1) (.of_forall fun g => hF _)
    simpa using this
  · dsimp only
    simp_rw [← a_mul, ← b_mul]
    exact integral_shift' (right k) (H := fun g => F (a g x, b g y)) (mact.comp (measurable_id.prodMk (measurable_const (a := (x, y)))))
  · have m : Measurable fun p : Ω × Γ => F (a p.2 (A p.1), b p.2 (B p.1)) :=
      mact.comp (measurable_snd.prodMk ((mA.comp measurable_fst).prodMk (mB.comp measurable_fst)))
    refine (integral_integral_swap (f := fun u g => F (a g (A u), b g (B u))) (integrable_test m fun _ => hF _)).trans ?_
    have e : ∀ g, ∫ u, F (a g (A u), b g (B u)) ∂P = ∫ u, F (A u, B u) ∂P := fun g => by
      simp_rw [← hA, ← hB]
      exact integral_shift' (hτ g) (H := fun u => F (A u, B u)) (mF.comp (mA.prodMk mB))
    simp_rw [e]; simp
  · have m : Measurable fun p : (Ω × Ω) × Γ => F (a p.2 (A p.1.1), b p.2 (B p.1.2)) :=
      mact.comp (measurable_snd.prodMk ((mA.comp (measurable_fst.comp measurable_fst)).prodMk (mB.comp (measurable_snd.comp measurable_fst))))
    have mAB : Measurable fun p : Ω × Ω => F (A p.1, B p.2) := mF.comp ((mA.comp measurable_fst).prodMk (mB.comp measurable_snd))
    have m' : Measurable fun p : Ω × Ω => ∫ g, F (a g (A p.1), b g (B p.2)) ∂ρ := (m.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
    have b' : ∀ p : Ω × Ω, |∫ g, F (a g (A p.1), b g (B p.2)) ∂ρ| ≤ 1 := fun p => by
      have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun g => F (a g (A p.1), b g (B p.2))) (C := 1) (.of_forall fun g => hF _)
      simpa using this
    have h1 : ∫ p, ∫ g, F (a g (A p.1), b g (B p.2)) ∂ρ ∂(P.prod P) = ∫ u, ∫ v, ∫ g, F (a g (A u), b g (B v)) ∂ρ ∂P ∂P :=
      integral_prod _ (integrable_test m' b')
    have h2 : ∫ p : Ω × Ω, F (A p.1, B p.2) ∂(P.prod P) = ∫ u, ∫ v, F (A u, B v) ∂P ∂P := integral_prod _ (integrable_test mAB fun _ => hF _)
    refine h1.symm.trans (Eq.trans ?_ h2)
    refine (integral_integral_swap (f := fun (p : Ω × Ω) g => F (a g (A p.1), b g (B p.2))) (integrable_test m fun _ => hF _)).trans ?_
    have e : ∀ g, ∫ p : Ω × Ω, F (a g (A p.1), b g (B p.2)) ∂(P.prod P) = ∫ p : Ω × Ω, F (A p.1, B p.2) ∂(P.prod P) := fun g => by
      simp_rw [← hA, ← hB]
      exact integral_shift' ((hτ g).prod (hτ g)) (H := fun p : Ω × Ω => F (A p.1, B p.2)) mAB
    simp_rw [e]; simp

end Average

/-! ## The gauge group with its invariant probability -/

section Group
variable {d : ℕ} (G : UGroup d) (Y : Type*) [Fintype Y]

/-- Haar measure on gauge transformations. -/
def gaugeHaar : Measure (Y → G.carrier) := Measure.pi fun _ => haarG G

instance : IsProbabilityMeasure (gaugeHaar G Y) := by unfold gaugeHaar; infer_instance

variable {G Y}

theorem gaugeHaar_right (h : Y → G.carrier) : MeasurePreserving (fun g => g * h) (gaugeHaar G Y) (gaugeHaar G Y) :=
  measurePreserving_pi _ _ fun y => ⟨(continuous_mul_const (h y)).measurable, haarSU2_map_mul_right (h y)⟩

end Group

/-! ## Gauge transformations of a slice -/

section Slab
variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {m : ℕ}

/-- A gauge transformation of one slice. -/
def sliceGauge (h : SSite S → G.carrier) (x : SConfigG G S) : SConfigG G S :=
  fun e => h e.1 * x e * (h (YangMillsMassGap.R5.sshift e.1 e.2))⁻¹

theorem sliceGauge_mul (h k : SSite S → G.carrier) (x : SConfigG G S) : sliceGauge (h * k) x = sliceGauge h (sliceGauge k x) := by
  funext e; simp only [sliceGauge, Pi.mul_apply]; group

theorem sliceV_gauge {n : ℕ} [NeZero n] (g : GaugeTransformation G (RTorus n S)) (U : GaugeConfig G (RTorus n S)) (t : ZMod n) :
    sliceV (gaugeAction g U) t = sliceGauge (fun y => g (site t y)) (sliceV U t) := rfl

theorem measurable_sliceGauge : Measurable fun p : (SSite S → G.carrier) × SConfigG G S => sliceGauge p.1 p.2 := by
  refine measurable_pi_lambda _ fun e => ?_
  have h1 : Measurable fun p : (SSite S → G.carrier) × SConfigG G S => p.1 e.1 := (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable fun p : (SSite S → G.carrier) × SConfigG G S => p.2 e := (measurable_pi_apply _).comp measurable_snd
  have h3 : Measurable fun p : (SSite S → G.carrier) × SConfigG G S => p.1 (YangMillsMassGap.R5.sshift e.1 e.2) :=
    (measurable_pi_apply _).comp measurable_fst
  exact (h1.mul h2).mul h3.inv

/-- A gauge transformation of the torus, restricted to one slice. -/
def gaugeAt {n : ℕ} (t : ZMod n) (g : RTorus n S → G.carrier) : SConfigG G S → SConfigG G S := sliceGauge fun y => g (site t y)

theorem measurable_at {n : ℕ} (t : ZMod n) : Measurable fun p : (RTorus n S → G.carrier) × SConfigG G S => gaugeAt t p.1 p.2 := by
  refine measurable_pi_lambda _ fun e => ?_
  have h1 : Measurable fun p : (RTorus n S → G.carrier) × SConfigG G S => p.1 (site t e.1) := (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable fun p : (RTorus n S → G.carrier) × SConfigG G S => p.2 e := (measurable_pi_apply _).comp measurable_snd
  have h3 : Measurable fun p : (RTorus n S → G.carrier) × SConfigG G S => p.1 (site t (YangMillsMassGap.R5.sshift e.1 e.2)) :=
    (measurable_pi_apply _).comp measurable_fst
  exact (h1.mul h2).mul h3.inv

theorem at_mul {n : ℕ} (t : ZMod n) (g h : RTorus n S → G.carrier) (x : SConfigG G S) : gaugeAt t (g * h) x = gaugeAt t g (gaugeAt t h x) :=
  sliceGauge_mul (fun y => g (site t y)) (fun y => h (site t y)) x

variable (G S) in
/-- **Two slices are independent up to `η` for observables that are gauge invariant in each slice separately.** -/
def SlabIndepInv (β : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  ∀ F : SConfigG G S × SConfigG G S → ℝ, Measurable F → (∀ q, |F q| ≤ 1) → (∀ h k x y, F (sliceGauge h x, sliceGauge k y) = F (x, y)) →
    |slabMean β (fun U : Conf G S m => F (sliceA U, sliceB U)) -
      slabMean β fun U : Conf G S m => slabMean β fun V : Conf G S m => F (sliceA U, sliceB V)| ≤ η

/-- The times of the two slices are different. -/
theorem times_ne (m : ℕ) : ((m : ℕ) : ZMod (m + (m + 2))) ≠ ((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) := fun h => by
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  omega

/-- `slabMean` is an integral over the Wilson law. -/
theorem slabMean_integral {β : ℝ} (hβ : 0 ≤ β) (f : Conf G S m → ℝ) :
    slabMean β f = ∫ U, f U ∂(ymMeasureG G (Site := RTorus (m + (m + 2)) S) β) := by
  unfold slabMean ymMeasureG
  have md : Measurable fun U : Conf G S m => ENNReal.ofReal (boltz β U) := ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul md (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZ := partition_pos (G := G) (Site := RTorus (m + (m + 2)) S) hβ
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  congr 1; funext U
  rw [smul_eq_mul, mul_comm, ENNReal.toReal_ofReal (show 0 ≤ boltz β U from (Real.exp_pos _).le)]

/-- **The crux.** Near independence for observables that are gauge invariant in each slice gives near independence for all observables, with the
same number. -/
theorem slabIndep_of_inv {β : ℝ} (hβ : 0 ≤ β) {η : ℝ} (h : SlabIndepInv G S β m η) : SlabIndep G S β m η := by
  classical
  intro F mF hF
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus (m + (m + 2)) S) hβ
  have mA : Measurable (sliceA : Conf G S m → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mB : Measurable (sliceB : Conf G S m → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  obtain ⟨F', mF', hF', inv, e1, e2⟩ := exists_average (ρ := gaugeHaar G (RTorus (m + (m + 2)) S))
    (P := ymMeasureG G (Site := RTorus (m + (m + 2)) S) β) gaugeHaar_right (τ := gaugeAction)
    (fun g => ⟨measurable_gaugeAction g, ymMeasure_gauge_invariant β g⟩) (measurable_at ((m : ℕ) : ZMod (m + (m + 2))))
    (measurable_at ((m + (m + 1) : ℕ) : ZMod (m + (m + 2)))) (at_mul _) (at_mul _) mA mB (fun _ _ => rfl) (fun _ _ => rfl) mF hF
  have key := h F' mF' hF' fun a b x y => by
    let k : RTorus (m + (m + 2)) S → G.carrier := fun z => if z.1 = ((m : ℕ) : ZMod (m + (m + 2))) then a z.2 else b z.2
    have kA : gaugeAt ((m : ℕ) : ZMod (m + (m + 2))) k = sliceGauge a := by
      unfold gaugeAt; congr 1; funext z; exact if_pos rfl
    have kB : gaugeAt ((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) k = sliceGauge b := by
      unfold gaugeAt; congr 1; funext z; exact if_neg (times_ne m).symm
    rw [← kA, ← kB]; exact inv k x y
  simp only [slabMean_integral hβ] at key ⊢
  rwa [e1, e2] at key

/-- The two forms are equivalent, with the same number. -/
theorem slabIndep_iff_inv {β : ℝ} (hβ : 0 ≤ β) {η : ℝ} : SlabIndep G S β m η ↔ SlabIndepInv G S β m η :=
  ⟨fun h F mF hF _ => h F mF hF, slabIndep_of_inv hβ⟩

end Slab

/-- The box of the test, for observables that are gauge invariant in each slice. -/
def BoxIndepInv (g : GaugeGroup) (β : ℝ) (q : ℕ+) (η : ℝ) : Prop := SlabIndepInv (toUGroup g) (Sl (2 * (2 * q))) β ((q : ℕ) - 1) η

theorem boxIndep_iff_inv {g : GaugeGroup} {β : ℝ} (hβ : 0 ≤ β) {q : ℕ+} {η : ℝ} : BoxIndep g β q η ↔ BoxIndepInv g β q η :=
  slabIndep_iff_inv hβ

/-- **Gauge invariant observables of the two slices give the box test.** -/
theorem defectAt_le_of_boxIndepInv {g : GaugeGroup} {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ}
    (hβ : 0 ≤ β) {q : ℕ+} {η : ℝ} (hη : η < 1) (ind : BoxIndepInv g β q η) :
    defectAt g haar β (2 * q) ≤ 4 * Real.log (1 / (1 - η)) := defectAt_le_of_boxIndep haar hβ hη ((boxIndep_iff_inv hβ).2 ind)

end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.slabIndep_iff_inv
#print axioms YangMills.FiniteGauge.defectAt_le_of_boxIndepInv
