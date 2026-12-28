import MassGap.InfraredScales
import MassGap.UltraSlabDom
import Mathlib.MeasureTheory.Measure.Tilted

/-! # What a certified coarse box has to deliver, and how much error it may have

**The mass gap is not proved.** No certificate exists. This file only says what one would give.

`Dom J B`: the pair law `J` is at most `B` times a product of two probability laws. `Infrared.Indep₂ J η`: independent up to `η`.

* `tilted_le`, `near_tilted`: change the action by a function within `ε` of a constant. Then the law is at most `e^(2ε)` times the old one, and
  within `ε` of it, tested on functions of absolute value at most `1`;
* `Dom.tilted`: so domination costs the **factor** `e^(2ε)`. `indep_tilted`: near independence costs the **summand** `3ε`;
* `Dom.step`, `Dom.chain`: refinements that are dominated by separate refinements multiply the constants;
* `DomUpTo.step`: the same with exceptional coarse fields, whose probability is added;
* `DomUpTo.indep`: the way from domination with a small additive error to near independence;
* `dominated_of_certificate`: a certified box for a model action on a coarse lattice, an error `r` for each of `n` sites, and a dominated
  refinement give the box test of the fine Wilson law if `a + 2 n r + b ≤ 0.058`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Certificate
open MeasureTheory ProbabilityTheory Finset YangMills.Infrared
open scoped ENNReal

/-! ## A changed action -/

section Tilt
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {c ε : ℝ}

theorem exp_bounds (b : ∀ x, |f x - c| ≤ ε) (x : Ω) : Real.exp (c - ε) ≤ Real.exp (f x) ∧ Real.exp (f x) ≤ Real.exp (c + ε) := by
  have := abs_le.1 (b x)
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

theorem integrable_exp (mf : Measurable f) (b : ∀ x, |f x - c| ≤ ε) : Integrable (fun x => Real.exp (f x)) μ :=
  Integrable.of_bound mf.exp.aestronglyMeasurable (Real.exp (c + ε)) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (exp_bounds b x).2)

theorem partition_bounds (mf : Measurable f) (b : ∀ x, |f x - c| ≤ ε) :
    Real.exp (c - ε) ≤ ∫ x, Real.exp (f x) ∂μ ∧ ∫ x, Real.exp (f x) ∂μ ≤ Real.exp (c + ε) := by
  have i := integrable_exp (μ := μ) mf b
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (Real.exp (c - ε))) i fun x => (exp_bounds b x).1
  · simpa using integral_mono (μ := μ) i (integrable_const (Real.exp (c + ε))) fun x => (exp_bounds b x).2

theorem isProb_tilted (mf : Measurable f) (b : ∀ x, |f x - c| ≤ ε) : IsProbabilityMeasure (μ.tilted f) :=
  isProbabilityMeasure_tilted (integrable_exp mf b)

/-- **A changed action, multiplicative form.** -/
theorem tilted_le (mf : Measurable f) (b : ∀ x, |f x - c| ≤ ε) : μ.tilted f ≤ ENNReal.ofReal (Real.exp (2 * ε)) • μ := by
  have Z := partition_bounds (μ := μ) mf b
  have Z0 : 0 < ∫ x, Real.exp (f x) ∂μ := (Real.exp_pos _).trans_le Z.1
  unfold Measure.tilted
  rw [← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ Z0]
  calc Real.exp (f x) ≤ Real.exp (c + ε) := (exp_bounds b x).2
    _ = Real.exp (2 * ε) * Real.exp (c - ε) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Z.1 (Real.exp_pos _).le

theorem two_mul_le {x : ℝ} (hx : 0 ≤ x) : 2 * (Real.exp x - 1) ≤ x * (Real.exp x + 1) := by
  have mono : MonotoneOn (fun y : ℝ => y * (Real.exp y + 1) - 2 * (Real.exp y - 1)) (Set.Ici 0) := by
    have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y * (Real.exp y + 1) - 2 * (Real.exp y - 1)) (y * Real.exp y + 1 - Real.exp y) y := fun y => by
      have h := ((hasDerivAt_id y).mul ((Real.hasDerivAt_exp y).add_const 1)).sub (((Real.hasDerivAt_exp y).sub_const 1).const_mul 2)
      refine h.congr_deriv ?_
      simp only [id]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(d y).deriv]
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.exp_zero] at this
  linarith

/-- The mean distance from `1` of a density with mean `1` and values in `[m, s² m]`. The bound is `2 tanh (ε / 2)` for `s = e^ε`. -/
theorem mean_dist {r : Ω → ℝ} (i : Integrable r μ) (one : ∫ x, r x ∂μ = 1) {m s : ℝ} (hs : 1 ≤ s) (lo : ∀ x, m ≤ r x)
    (hi : ∀ x, r x ≤ s ^ 2 * m) (m1 : m ≤ 1) (M1 : 1 ≤ s ^ 2 * m) : ∫ x, |r x - 1| ∂μ ≤ 2 * (s - 1) / (s + 1) := by
  set M := s ^ 2 * m with hM
  have ia : Integrable (fun x => |r x - 1|) μ := (i.sub (integrable_const 1)).abs
  rcases (m1.trans M1).eq_or_lt with e | lt
  · have z : ∀ x, |r x - 1| = 0 := fun x => by
      have := lo x; have := hi x
      rw [abs_eq_zero]; linarith
    simp only [z, integral_zero]
    exact div_nonneg (by linarith) (by linarith)
  have p : ∀ x, (M - m) * |r x - 1| ≤ (1 - m) * (M - r x) + (M - 1) * (r x - m) := fun x => by
    have h1 := lo x; have h2 := hi x
    rcases abs_cases (r x - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have i1 : Integrable (fun x => (1 - m) * (M - r x)) μ := ((integrable_const M).sub i).const_mul (1 - m)
  have i2 : Integrable (fun x => (M - 1) * (r x - m)) μ := (i.sub (integrable_const m)).const_mul (M - 1)
  have q := integral_mono (ia.const_mul (M - m)) (i1.add i2) p
  rw [integral_const_mul] at q
  have e : ∫ x, ((fun x => (1 - m) * (M - r x)) + fun x => (M - 1) * (r x - m)) x ∂μ = 2 * ((M - 1) * (1 - m)) := by
    rw [integral_add' i1 i2, integral_const_mul, integral_const_mul, integral_sub (integrable_const _) i,
      integral_sub i (integrable_const _), one]
    simp; ring
  have q' : (M - m) * ∫ x, |r x - 1| ∂μ ≤ 2 * ((M - 1) * (1 - m)) := q.trans e.le
  rw [le_div_iff₀ (by linarith)]
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 lt)
  have key : (M - 1) * (1 - m) ≤ (s - 1) ^ 2 * m := by rw [hM]; nlinarith [sq_nonneg (s * m - 1)]
  calc (M - m) * ((∫ x, |r x - 1| ∂μ) * (s + 1)) = ((M - m) * ∫ x, |r x - 1| ∂μ) * (s + 1) := by ring
    _ ≤ (2 * ((s - 1) ^ 2 * m)) * (s + 1) := mul_le_mul_of_nonneg_right (q'.trans (by linarith)) (by linarith)
    _ = (M - m) * (2 * (s - 1)) := by rw [hM]; ring

/-- **A changed action, additive form.** The constant `1` in front of `ε` is the best possible for small `ε`. -/
theorem near_tilted (mf : Measurable f) (hε : 0 ≤ ε) (b : ∀ x, |f x - c| ≤ ε) : Near μ (μ.tilted f) ε := fun F mF bF => by
  have Z := partition_bounds (μ := μ) mf b
  have ie := integrable_exp (μ := μ) mf b
  set Z' := ∫ x, Real.exp (f x) ∂μ with hZ
  have Z0 : 0 < Z' := (Real.exp_pos _).trans_le Z.1
  set r : Ω → ℝ := fun x => Real.exp (f x) / Z' with hr
  have ir : Integrable r μ := ie.div_const _
  have r0 : ∀ x, 0 ≤ r x := fun x => div_nonneg (Real.exp_pos _).le Z0.le
  have one : ∫ x, r x ∂μ = 1 := by simp only [hr]; rw [integral_div, ← hZ, div_self Z0.ne']
  have iF := integrable_of_le (μ := μ) mF bF
  have irF : Integrable (fun x => r x * F x) μ := by
    refine ir.mul_bdd (c := 1) mF.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact bF x
  have e : ∫ x, F x ∂(μ.tilted f) = ∫ x, r x * F x ∂μ := by rw [integral_tilted]; rfl
  have e2 : Real.exp (c + ε) = Real.exp ε ^ 2 * Real.exp (c - ε) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have d := mean_dist (μ := μ) ir one (m := Real.exp (c - ε) / Z') (s := Real.exp ε) (Real.one_le_exp hε)
    (fun x => div_le_div_of_nonneg_right (exp_bounds b x).1 Z0.le)
    (fun x => by rw [← mul_div_assoc, ← e2]; exact div_le_div_of_nonneg_right (exp_bounds b x).2 Z0.le)
    ((div_le_one Z0).2 Z.1) (by rw [← mul_div_assoc, ← e2]; exact (one_le_div Z0).2 Z.2)
  rw [e, ← integral_sub iF irF]
  have h1 := norm_integral_le_of_norm_le (μ := μ) (f := fun x => F x - r x * F x) (ir.sub (integrable_const 1)).abs
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, show F x - r x * F x = -(r x - 1) * F x by ring, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (bF x))
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (d.trans ?_)
  rw [div_le_iff₀ (by have := Real.exp_pos ε; linarith)]
  exact two_mul_le hε

end Tilt

/-! ## Domination -/

section Pair
variable {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y']

/-- **Domination by a product, with constant `B`.** -/
def Dom (J : Measure (X × X')) (B : ℝ) : Prop :=
  ∃ (p : Measure X) (p' : Measure X'), IsProbabilityMeasure p ∧ IsProbabilityMeasure p' ∧ J ≤ ENNReal.ofReal B • p.prod p'

theorem Dom.of_le {J J' : Measure (X × X')} {B a : ℝ} (ha : 0 ≤ a) (h : Dom J B) (l : J' ≤ ENNReal.ofReal a • J) : Dom J' (a * B) := by
  obtain ⟨p, p', ip, ip', d⟩ := h
  refine ⟨p, p', ip, ip', l.trans ?_⟩
  rw [ENNReal.ofReal_mul ha, mul_smul]
  exact Measure.le_iff.2 fun E mE => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (by simpa using Measure.le_iff.1 d E mE) _

/-- **Errors multiply.** The law of a pair read off from a field with a changed action. -/
theorem Dom.tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → X × X'} (ms : Measurable s) {B : ℝ}
    (h : Dom (μ.map s) B) {f : Ω → ℝ} {c ε : ℝ} (mf : Measurable f) (b : ∀ x, |f x - c| ≤ ε) :
    Dom ((μ.tilted f).map s) (Real.exp (2 * ε) * B) := by
  refine h.of_le (Real.exp_pos _).le ?_
  rw [← Measure.map_smul]
  exact Measure.map_mono (tilted_le mf b) ms

theorem indep_of_near {J J' : Measure (X × X')} [IsProbabilityMeasure J] [IsProbabilityMeasure J'] {η ε : ℝ} (h : Indep₂ J η)
    (n : Near J J' ε) : Indep₂ J' (η + 3 * ε) := by
  haveI : IsProbabilityMeasure (J.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (J.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure (J'.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (J'.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  exact ((n.symm.trans h).trans ((n.map measurable_fst).prod (n.map measurable_snd))).mono (by linarith)

/-- **Errors add.** -/
theorem indep_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → X × X'} (ms : Measurable s) {η : ℝ}
    (h : Indep₂ (μ.map s) η) {f : Ω → ℝ} {c ε : ℝ} (mf : Measurable f) (hε : 0 ≤ ε) (b : ∀ x, |f x - c| ≤ ε) :
    Indep₂ ((μ.tilted f).map s) (η + 3 * ε) := by
  haveI := isProb_tilted (μ := μ) mf b
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ms.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ.tilted f) ms.aemeasurable
  exact indep_of_near h ((near_tilted mf hε b).map ms)

/-- Domination up to an additive error `δ`, tested on functions with values in `[0, 1]`. -/
def DomUpTo (J : Measure (X × X')) (B δ : ℝ) : Prop :=
  ∃ (p : Measure X) (p' : Measure X'), IsProbabilityMeasure p ∧ IsProbabilityMeasure p' ∧
    ∀ φ : X × X' → ℝ≥0∞, Measurable φ → (∀ z, φ z ≤ 1) → ∫⁻ z, φ z ∂J ≤ ENNReal.ofReal B * ∫⁻ z, φ z ∂(p.prod p') + ENNReal.ofReal δ

theorem Dom.upTo {J : Measure (X × X')} {B : ℝ} (h : Dom J B) : DomUpTo J B 0 := by
  obtain ⟨p, p', ip, ip', d⟩ := h
  refine ⟨p, p', ip, ip', fun φ _ _ => ?_⟩
  have := lintegral_mono' d (le_refl φ)
  rw [lintegral_smul_measure] at this
  simpa using this

/-- **One step down the scales.** The refinement is dominated by separate refinements for coarse fields in `G`; the others cost their probability. -/
theorem DomUpTo.step {J : Measure (X × X')} {B δ a q : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hq : 0 ≤ q) (h : DomUpTo J B δ)
    (κ : Kernel (X × X') (Y × Y')) [IsMarkovKernel κ] (k : Kernel X Y) [IsMarkovKernel k] (k' : Kernel X' Y') [IsMarkovKernel k']
    {G : Set (X × X')} (mG : MeasurableSet G) (d : ∀ z ∈ G, κ z ≤ ENNReal.ofReal a • (k ∥ₖ k') z) (rare : J Gᶜ ≤ ENNReal.ofReal q) :
    DomUpTo (κ ∘ₘ J) (a * B) (a * δ + q) := by
  obtain ⟨p, p', ip, ip', h⟩ := h
  refine ⟨k ∘ₘ p, k' ∘ₘ p', inferInstance, inferInstance, fun φ mφ bφ => ?_⟩
  have e : (k ∘ₘ p).prod (k' ∘ₘ p') = (k ∥ₖ k') ∘ₘ (p.prod p') := by
    rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc, Kernel.id_parallelComp_comp_parallelComp_id]
  have mψ : Measurable fun z => ∫⁻ y, φ y ∂(k ∥ₖ k') z := mφ.lintegral_kernel
  have bψ : ∀ z, ∫⁻ y, φ y ∂(k ∥ₖ k') z ≤ 1 := fun z => (lintegral_mono bφ).trans (by simp)
  have bκ : ∀ z, ∫⁻ y, φ y ∂κ z ≤ 1 := fun z => (lintegral_mono bφ).trans (by simp)
  rw [e, Measure.lintegral_bind (Kernel.aemeasurable _) mφ.aemeasurable, Measure.lintegral_bind (Kernel.aemeasurable _) mφ.aemeasurable]
  have pt : ∀ z, ∫⁻ y, φ y ∂κ z ≤ ENNReal.ofReal a * (∫⁻ y, φ y ∂(k ∥ₖ k') z) + Gᶜ.indicator (fun _ => 1) z := fun z => by
    by_cases hz : z ∈ G
    · have := lintegral_mono' (d z hz) (le_refl φ)
      rw [lintegral_smul_measure] at this
      exact this.trans le_self_add
    · rw [Set.indicator_of_mem (by simpa using hz)]
      exact (bκ z).trans le_add_self
  calc ∫⁻ z, ∫⁻ y, φ y ∂κ z ∂J
      ≤ ∫⁻ z, ENNReal.ofReal a * (∫⁻ y, φ y ∂(k ∥ₖ k') z) + Gᶜ.indicator (fun _ => 1) z ∂J := lintegral_mono pt
    _ = ENNReal.ofReal a * ∫⁻ z, ∫⁻ y, φ y ∂(k ∥ₖ k') z ∂J + J Gᶜ := by
        rw [lintegral_add_left (mψ.const_mul _), lintegral_const_mul _ mψ, lintegral_indicator_const mG.compl, one_mul]
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal B * ∫⁻ z, ∫⁻ y, φ y ∂(k ∥ₖ k') z ∂(p.prod p') + ENNReal.ofReal δ) + ENNReal.ofReal q := by
        gcongr
        exact h _ mψ bψ
    _ = _ := by rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add (mul_nonneg ha hδ) hq, ENNReal.ofReal_mul ha]; ring

/-- **One step down the scales, every coarse field.** The constants multiply. -/
theorem Dom.step {J : Measure (X × X')} {B a : ℝ} (ha : 0 ≤ a) (h : Dom J B) (κ : Kernel (X × X') (Y × Y')) (k : Kernel X Y)
    [IsMarkovKernel k] (k' : Kernel X' Y') [IsMarkovKernel k'] (d : ∀ z, κ z ≤ ENNReal.ofReal a • (k ∥ₖ k') z) : Dom (κ ∘ₘ J) (a * B) := by
  obtain ⟨p, p', ip, ip', h⟩ := h
  refine ⟨k ∘ₘ p, k' ∘ₘ p', inferInstance, inferInstance, Measure.le_iff.2 fun E mE => ?_⟩
  have e : (k ∘ₘ p).prod (k' ∘ₘ p') = (k ∥ₖ k') ∘ₘ (p.prod p') := by
    rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc, Kernel.id_parallelComp_comp_parallelComp_id]
  rw [e, Measure.smul_apply, smul_eq_mul, Measure.bind_apply mE (Kernel.aemeasurable _), Measure.bind_apply mE (Kernel.aemeasurable _)]
  calc ∫⁻ z, κ z E ∂J ≤ ∫⁻ z, ENNReal.ofReal a * (k ∥ₖ k') z E ∂J := lintegral_mono fun z => by simpa using Measure.le_iff.1 (d z) E mE
    _ = ENNReal.ofReal a * ∫⁻ z, (k ∥ₖ k') z E ∂J := lintegral_const_mul _ (Kernel.measurable_coe _ mE)
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal B * ∫⁻ z, (k ∥ₖ k') z E ∂(p.prod p')) := by
        refine mul_le_mul_right ?_ _
        have := lintegral_mono' h (le_refl fun z => (k ∥ₖ k') z E)
        rwa [lintegral_smul_measure] at this
    _ = _ := by rw [ENNReal.ofReal_mul ha, mul_assoc]

/-- **From domination to near independence.** -/
theorem DomUpTo.indep {J : Measure (X × X')} [IsProbabilityMeasure J] {B δ : ℝ} (B1 : 1 ≤ B) (hδ : 0 ≤ δ) (h : DomUpTo J B δ) :
    Indep₂ J (6 * (B - 1 + δ)) := by
  have hB : 0 ≤ B := by linarith
  obtain ⟨p, p', ip, ip', h⟩ := h
  have half : ∀ F : X × X' → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → ∫ z, F z ∂J - ∫ z, F z ∂(p.prod p') ≤ 2 * (B - 1 + δ) := fun F mF bF => by
    have g0 : ∀ z, 0 ≤ (1 + F z) / 2 := fun z => by have := (abs_le.1 (bF z)).1; linarith
    have g1 : ∀ z, (1 + F z) / 2 ≤ 1 := fun z => by have := (abs_le.1 (bF z)).2; linarith
    have mg : Measurable fun z => (1 + F z) / 2 := (mF.const_add 1).div_const 2
    have ig : ∀ ν : Measure (X × X'), IsProbabilityMeasure ν → Integrable (fun z => (1 + F z) / 2) ν := fun ν _ =>
      integrable_of_le (c := 1) mg fun z => by rw [abs_of_nonneg (g0 z)]; exact g1 z
    have val : ∀ ν : Measure (X × X'), IsProbabilityMeasure ν → ∫ z, (1 + F z) / 2 ∂ν = (1 + ∫ z, F z ∂ν) / 2 := fun ν _ => by
      rw [integral_div, integral_add (integrable_const _) (integrable_of_le mF bF)]; simp
    have l := h (fun z => ENNReal.ofReal ((1 + F z) / 2)) mg.ennreal_ofReal fun z => ENNReal.ofReal_le_one.2 (g1 z)
    have a0 : 0 ≤ ∫ z, (1 + F z) / 2 ∂(p.prod p') := integral_nonneg g0
    rw [← ofReal_integral_eq_lintegral_ofReal (ig J inferInstance) (Filter.Eventually.of_forall g0),
      ← ofReal_integral_eq_lintegral_ofReal (ig _ inferInstance) (Filter.Eventually.of_forall g0), ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_add (mul_nonneg hB a0) hδ, ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hB a0) hδ)] at l
    have a1 : ∫ z, (1 + F z) / 2 ∂(p.prod p') ≤ 1 := by
      simpa using integral_mono (ig (p.prod p') inferInstance) (integrable_const (1 : ℝ)) g1
    rw [val J inferInstance] at l
    have e := val (p.prod p') inferInstance
    set A := ∫ z, (1 + F z) / 2 ∂(p.prod p')
    nlinarith [mul_nonneg (sub_nonneg.2 B1) (sub_nonneg.2 a1)]
  have n : Near J (p.prod p') (2 * (B - 1 + δ)) := fun F mF bF => abs_le.2 ⟨by
    have := half (fun z => -F z) mF.neg fun z => by rw [abs_neg]; exact bF z
    rw [integral_neg, integral_neg] at this
    linarith, half F mF bF⟩
  have n1 := n.map measurable_fst
  have n2 := n.map measurable_snd
  have e1 : (p.prod p').map Prod.fst = p := by simp [Measure.map_fst_prod]
  have e2 : (p.prod p').map Prod.snd = p' := by simp [Measure.map_snd_prod]
  rw [e1] at n1; rw [e2] at n2
  haveI : IsProbabilityMeasure (J.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (J.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  exact (n.trans (n1.symm.prod n2.symm)).mono (by linarith)

end Pair

/-- **Many steps. The constants multiply.** Level `0` is the coarsest. -/
theorem Dom.chain {X X' : ℕ → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (X' j)] (J : ∀ j, Measure (X j × X' j))
    (κ : ∀ j, Kernel (X j × X' j) (X (j + 1) × X' (j + 1))) (k : ∀ j, Kernel (X j) (X (j + 1))) [∀ j, IsMarkovKernel (k j)]
    (k' : ∀ j, Kernel (X' j) (X' (j + 1))) [∀ j, IsMarkovKernel (k' j)] (law : ∀ j, J (j + 1) = κ j ∘ₘ J j) {B : ℝ} {ε : ℕ → ℝ}
    (start : Dom (J 0) B) (d : ∀ j z, κ j z ≤ ENNReal.ofReal (Real.exp (ε j)) • (k j ∥ₖ k' j) z) (n : ℕ) :
    Dom (J n) (Real.exp (∑ j ∈ range n, ε j) * B) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have st := ih.step (Real.exp_pos _).le (κ n) (k n) (k' n) (d n)
    rwa [← law n, ← mul_assoc, ← Real.exp_add, add_comm (ε n), ← sum_range_succ] at st

/-! ## The Wilson law -/

section Wilson
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer YangMills.Transfer.Slab YangMills.UltraSlab BoxBridge
variable {g : GaugeGroup}

/-- **What a certificate has to deliver.** `μ` is the law of a model action on a coarse lattice with sites `Λ`, `s` reads off the coarse fields
in the two slabs. The true coarse law has the action of the model plus `∑ u x`, and each `u x` is within `r` of a constant. Given the coarse field,
the two fine slices are dominated by separate refinements with constant `e^b`. The certified box is `Dom (μ.map s) (e^a)`.
Then the box test holds for the fine Wilson law if `a + 2 |Λ| r + b ≤ 0.058`. All of this is **open**. -/
theorem dominated_of_certificate {haar : Measure g.image} {β : ℝ} {h : ℕ+} {Ω Λ X X' : Type*} [MeasurableSpace Ω] [Fintype Λ]
    [MeasurableSpace X] [MeasurableSpace X'] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → X × X'} (ms : Measurable s) {a b r : ℝ}
    (box : Dom (μ.map s) (Real.exp a)) {u : Λ → Ω → ℝ} (mu : ∀ x, Measurable (u x)) {c : Λ → ℝ} (hu : ∀ x V, |u x V - c x| ≤ r)
    (κ : Kernel (X × X') (SConfigG (toUGroup g) (Sl (2 * h)) × SConfigG (toUGroup g) (Sl (2 * h))))
    (k : Kernel X (SConfigG (toUGroup g) (Sl (2 * h)))) [IsMarkovKernel k]
    (k' : Kernel X' (SConfigG (toUGroup g) (Sl (2 * h)))) [IsMarkovKernel k']
    (law : pairLaw g haar β h = κ ∘ₘ (μ.tilted fun V => ∑ x, u x V).map s)
    (fine : ∀ z, κ z ≤ ENNReal.ofReal (Real.exp b) • (k ∥ₖ k') z) (budget : a + 2 * (Fintype.card Λ * r) + b ≤ 0.058) :
    Dominated g haar β h (Real.exp 0.058) := by
  have t := box.tilted ms (f := fun V => ∑ x, u x V) (c := ∑ x, c x) (ε := Fintype.card Λ * r)
    (Finset.measurable_sum _ fun x _ => mu x) fun V => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hu x V).trans ?_)
      simp
  obtain ⟨p, p', ip, ip', d⟩ := t.step (Real.exp_pos b).le κ k k' fine
  refine ⟨p, p', ip, ip', ?_⟩
  rw [law]
  refine d.trans (Measure.le_iff.2 fun E _ => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The error allowed for each site of a coarse torus with `8⁴` sites, if the certified box and the refinement cost nothing: about `7 · 10⁻⁶`. -/
theorem budget_eight {r : ℝ} (h : 0 + 2 * (((8 ^ 4 : ℕ) : ℝ) * r) + 0 ≤ 0.058) : r ≤ 7.1e-6 := by
  norm_num at h ⊢; linarith

end Wilson
end YangMills.Certificate

#print axioms YangMills.Certificate.Dom.tilted
#print axioms YangMills.Certificate.indep_tilted
#print axioms YangMills.Certificate.DomUpTo.step
#print axioms YangMills.Certificate.DomUpTo.indep
#print axioms YangMills.Certificate.Dom.chain
#print axioms YangMills.Certificate.dominated_of_certificate
