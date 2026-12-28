import YangMillsMassGap.G5B_Wilson

/-!
# Track G, part 1: disintegration of product Haar measure along block links

`ι` indexes the fine links, `C` the block links. Each block link `y` owns one fine link `c y`
(the last link of its path), and `P U y` is the inverse of the holonomy of the rest of the path.
`fill` puts the prescribed block holonomy `V y` on the path of `y` by solving for the link `c y`.
`fill_map`: if `V` and `U` are independent Haar, then `fill V U` is Haar.
No gauge theory is used here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory

noncomputable section

namespace YangMills.TrackG

variable {ι C X : Type*} [Fintype ι] [Fintype C] [Group X] [MeasurableSpace X]

open scoped Classical in
/-- Replace the coordinates `c y` by `P U y * V y`. -/
def fill (c : C → ι) (P : (ι → X) → C → X) (V : C → X) (U : ι → X) : ι → X := fun i =>
  if h : ∃ y, c y = i then P U h.choose * V h.choose else U i

theorem fill_apply {c : C → ι} (hc : Function.Injective c) (P : (ι → X) → C → X) (V : C → X)
    (U : ι → X) (y : C) : fill c P V U (c y) = P U y * V y := by
  have h : ∃ z, c z = c y := ⟨y, rfl⟩
  have e : h.choose = y := hc h.choose_spec
  rw [fill, dif_pos h, e]

theorem fill_of_notMem {c : C → ι} (P : (ι → X) → C → X) (V : C → X) (U : ι → X) {i : ι}
    (h : ∀ y, c y ≠ i) : fill c P V U i = U i := by
  rw [fill, dif_neg (by push Not; exact h)]

open scoped Classical in
/-- Overwrite the coordinates in the range of `c`. -/
def owr (c : C → ι) (V : C → X) (U : ι → X) : ι → X := fun i =>
  if h : ∃ y, c y = i then V h.choose else U i

theorem measurable_owr (c : C → ι) :
    Measurable fun p : (C → X) × (ι → X) => owr c p.1 p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold owr
  split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem owr_map {c : C → ι} (hc : Function.Injective c) :
    ((Measure.pi fun _ : C => μ).prod (Measure.pi fun _ : ι => μ)).map
      (fun p => owr c p.1 p.2) = Measure.pi fun _ : ι => μ := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_owr c) (MeasurableSet.univ_pi hs)]
  have hset : (fun p : (C → X) × (ι → X) => owr c p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun y => s (c y)) ×ˢ
        (Set.univ.pi fun i => if ∃ y, c y = i then Set.univ else s i) := by
    ext ⟨V, U⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun y => ?_, fun i => ?_⟩
      · have hy := h (c y)
        have hex : ∃ z, c z = c y := ⟨y, rfl⟩
        have e : hex.choose = y := hc hex.choose_spec
        rwa [owr, dif_pos hex, e] at hy
      · split_ifs with hi
        · exact Set.mem_univ _
        · have := h i
          rwa [owr, dif_neg hi] at this
    · rintro ⟨hV, hU⟩ i
      unfold owr
      split_ifs with hi
      · have := hV hi.choose
        rwa [hi.choose_spec] at this
      · have := hU i
        rwa [if_neg hi] at this
  rw [hset, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have h1 : ∏ y, μ (s (c y)) = ∏ i, if ∃ y, c y = i then μ (s i) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_bij (fun y _ => c y) (fun y _ => by simp) (fun a _ b _ h => hc h)
      (fun i hi => ?_) (fun _ _ => rfl)
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨y, Finset.mem_univ _, hy⟩
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable [MeasurableMul₂ X] [μ.IsMulLeftInvariant]

theorem measurable_fill (c : C → ι) {P : (ι → X) → C → X} (hP : Measurable P) :
    Measurable fun p : (C → X) × (ι → X) => fill c P p.1 p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold fill
  split_ifs with h
  · exact ((measurable_pi_apply _).comp (hP.comp measurable_snd)).mul
      ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply _).comp measurable_snd

/-- **Disintegration of Haar measure at fixed block links.** -/
theorem fill_map {c : C → ι} (hc : Function.Injective c) {P : (ι → X) → C → X}
    (hP : Measurable P) :
    ((Measure.pi fun _ : C => μ).prod (Measure.pi fun _ : ι => μ)).map
      (fun p => fill c P p.1 p.2) = Measure.pi fun _ : ι => μ := by
  have hsk : MeasurePreserving (fun q : (ι → X) × (C → X) => (q.1, fun y => P q.1 y * q.2 y))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : C => μ))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : C => μ)) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun (U : ι → X) (V : C → X) y => P U y * V y) ?_ (Filter.Eventually.of_forall fun U => ?_)
    · exact measurable_pi_lambda _ fun y =>
        ((measurable_pi_apply y).comp (hP.comp measurable_fst)).mul
          ((measurable_pi_apply y).comp measurable_snd)
    · have := Measure.pi_map_pi (μ := fun _ : C => μ) (f := fun y (v : X) => P U y * v)
        (fun y => (measurable_const_mul _).aemeasurable)
      rw [this]
      congr 1
      funext y
      exact map_mul_left_eq_self μ (P U y)
  have hsw := Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : C => μ) (ν := Measure.pi fun _ : ι => μ)
  have hsw' := Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : ι => μ) (ν := Measure.pi fun _ : C => μ)
  have hov : MeasurePreserving (fun p : (C → X) × (ι → X) => owr c p.1 p.2)
      ((Measure.pi fun _ : C => μ).prod (Measure.pi fun _ : ι => μ))
      (Measure.pi fun _ : ι => μ) := ⟨measurable_owr c, owr_map μ hc⟩
  exact (hov.comp (hsw'.comp (hsk.comp hsw))).map_eq

/-- Fubini form: integrate out the fine links at fixed block links. -/
theorem lintegral_fill {c : C → ι} (hc : Function.Injective c) {P : (ι → X) → C → X}
    (hP : Measurable P) {f : (ι → X) → ENNReal} (hf : Measurable f) :
    ∫⁻ V, ∫⁻ U, f (fill c P V U) ∂(Measure.pi fun _ : ι => μ) ∂(Measure.pi fun _ : C => μ) =
      ∫⁻ U, f U ∂(Measure.pi fun _ : ι => μ) := by
  have hm := measurable_fill c hP
  conv_rhs => rw [← fill_map μ hc hP, lintegral_map hf hm]
  exact (lintegral_prod (fun p => f (fill c P p.1 p.2)) (hf.comp hm).aemeasurable).symm

end YangMills.TrackG
