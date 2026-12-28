import YangMillsMassGap.G5B_Wilson
import YangMillsMassGap.R5_Wilson

/-! # Chessboard estimates for the Wilson measure, for any gauge group

Our own code (same author), from the project `millennium-problem`, branch `yang-mills-lean`, commit
`3663ca1bd7472ccb44c57256458fc50f1487356b`: the files named below, joined. The namespaces `YangMills.TrackBI` and
`YangMills.TrackG` are renamed to `YangMills.FluxChess`, and the end of `LargeField.lean`, which is about `SU(2)` only,
is left out. Used here: `large_field_general`. SHA-256 of the sources:

- `TrackG/Disintegration.lean`: `6202f09390ab3978623538e930f79636da4ab5831a56255336f3b1d2bd7487e1`
- `TrackBI/CS.lean`: `00451bdac162c621411285a4eeaf31a24f5c0584005daf2e2735999c108b9cec`
- `TrackBI/Halves.lean`: `1a3b5c07b2d87300dc70a099900e7b37c5445d2e9193f21e737530bf4b6443fb`
- `TrackBI/Chess.lean`: `e4e7196c2abe18a63c765cc783435c320af90a93569506ecb8264065fa12d6e0`
- `TrackBI/Growth.lean`: `b595212e5332f1e3cb74547ccf31b5d4d725be492bf58b867ff6a83f4a7ab77c`
- `TrackBI/LargeField.lean`: `5e12ba88ba66569dfa290b105e85fb4cc5d7398cd2440541e9b11ed541e60778` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- From `YangMills/TrackG/Disintegration.lean`.

/-! ## Track G, part 1: disintegration of product Haar measure along block links

`ι` indexes the fine links, `C` the block links. Each block link `y` owns one fine link `c y`
(the last link of its path), and `P U y` is the inverse of the holonomy of the rest of the path.
`fill` puts the prescribed block holonomy `V y` on the path of `y` by solving for the link `c y`.
`fill_map`: if `V` and `U` are independent Haar, then `fill V U` is Haar.
No gauge theory is used here.
-/

open MeasureTheory

noncomputable section Disintegration

namespace YangMills.FluxChess.Disint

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

end YangMills.FluxChess.Disint

end Disintegration

-- From `YangMills/TrackBI/CS.lean`.

/-! ## Track BI, part 1: reflection positivity through lattice sites, abstractly

`ι` indexes independent variables with common law `μ`; `s i` is `0` on the reflection planes, `1`
on one side and `2` on the other. If `F₀` depends on the planes, `F₁` on the planes and side `1`,
`F₂` on the planes and side `2`, then, conditionally on the planes, `F₁` and `F₂` are independent.
A measure preserving `Θ` that fixes the planes and commutes with overwriting them then gives
`(∫ F₀ F₁ F₂)² ≤ (∫ F₀ F₁ (F₁ ∘ Θ)) (∫ F₀ F₂ (F₂ ∘ Θ))`   (`reflect_cs`).
No sign or positive-definiteness condition is needed.
-/

open MeasureTheory ProbabilityTheory YangMills.FluxChess.Disint

noncomputable section CS

namespace YangMills.FluxChess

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

end YangMills.FluxChess

end CS

-- From `YangMills/TrackBI/Halves.lean`.

/-! ## Track BI, part 2: reflections of a rectangular torus through its sites

Direction `μ` has even side `2h`. The planes are `x_μ = m` and `x_μ = m + h`. `rs`, `rl`, `rp` reflect
sites, links and plaquettes; `Th` reflects configurations. `sL`, `sP` give the side of a link or
plaquette: `0` on a plane, `1` or `2` in the two open halves.
-/

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMillsMassGap.G5C YangMillsMassGap.LSymm

noncomputable section Halves

namespace YangMills.FluxChess

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Reflection of sites; `e` says that the object extends in direction `μ`. -/
def rs (μ : Fin 4) (m : ZMod (N μ)) (e : Prop) [Decidable e] (x : QTorus N) : QTorus N :=
  Function.update x μ (2 * m - (if e then 1 else 0) - x μ)

def rl (μ : Fin 4) (m : ZMod (N μ)) (ℓ : Link (QTorus N)) : Link (QTorus N) :=
  ⟨rs μ m (ℓ.dir = μ) ℓ.site, ℓ.dir⟩

def rp (μ : Fin 4) (m : ZMod (N μ)) (p : Plaquette (QTorus N)) : Plaquette (QTorus N) :=
  ⟨rs μ m (p.dir1 = μ ∨ p.dir2 = μ) p.site, p.dir1, p.dir2, p.h_lt⟩

/-- Reflected configuration. -/
def Th (μ : Fin 4) (m : ZMod (N μ)) (U : GaugeConfig G (QTorus N)) : GaugeConfig G (QTorus N) :=
  fun ℓ => if ℓ.dir = μ then (U (rl μ m ℓ))⁻¹ else U (rl μ m ℓ)

variable (μ : Fin 4) (m : ZMod (N μ))

theorem rs_rs (e : Prop) [Decidable e] (x : QTorus N) : rs μ m e (rs μ m e x) = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [rs]
  · simp [rs, h]

/-- Reflection of objects that extend in direction `μ`. -/
def rT (x : QTorus N) : QTorus N := Function.update x μ (2 * m - 1 - x μ)

/-- Reflection of objects that do not extend in direction `μ`. -/
def rF (x : QTorus N) : QTorus N := Function.update x μ (2 * m - 0 - x μ)

theorem rs_pos {e : Prop} [Decidable e] (h : e) (x : QTorus N) : rs μ m e x = rT μ m x := by
  unfold rs rT; simp only [h, if_true]

theorem rs_neg {e : Prop} [Decidable e] (h : ¬e) (x : QTorus N) : rs μ m e x = rF μ m x := by
  unfold rs rF; simp only [h, if_false]

theorem rl_rl (ℓ : Link (QTorus N)) : rl μ m (rl μ m ℓ) = ℓ := by
  exact congrArg (fun y => (⟨y, ℓ.dir⟩ : Link (QTorus N))) (rs_rs μ m _ ℓ.site)

theorem rp_rp (p : Plaquette (QTorus N)) : rp μ m (rp μ m p) = p := by
  exact congrArg (fun y => (⟨y, p.dir1, p.dir2, p.h_lt⟩ : Plaquette (QTorus N)))
    (rs_rs μ m _ p.site)

theorem rT_shift (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    rT μ m (Lattice4D.shift x ν) = Lattice4D.shift (rT μ m x) ν := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rT, shift_qtorus, qshift, h.symm]
  · simp [rT, shift_qtorus, qshift, hk]

theorem rF_shift (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    rF μ m (Lattice4D.shift x ν) = Lattice4D.shift (rF μ m x) ν := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, shift_qtorus, qshift, h.symm]
  · simp [rF, shift_qtorus, qshift, hk]

theorem rF_shift_self (x : QTorus N) : rF μ m (Lattice4D.shift x μ) = rT μ m x := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, rT, shift_qtorus, qshift]; ring
  · simp [rF, rT, shift_qtorus, qshift, hk]

theorem shift_rT_self (x : QTorus N) : Lattice4D.shift (rT μ m x) μ = rF μ m x := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, rT, shift_qtorus, qshift]; ring
  · simp [rF, rT, shift_qtorus, qshift, hk]

theorem Th_self (U : GaugeConfig G (QTorus N)) (x : QTorus N) :
    Th μ m U ⟨x, μ⟩ = (U ⟨rT μ m x, μ⟩)⁻¹ := by
  simp only [Th, rl, rs_pos μ m rfl, if_true]

theorem Th_ne (U : GaugeConfig G (QTorus N)) (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    Th μ m U ⟨x, ν⟩ = U ⟨rF μ m x, ν⟩ := by
  simp only [Th, rl, rs_neg μ m h, if_neg h]

theorem pterm_Th_self (U : GaugeConfig G (QTorus N)) (x : QTorus N) {b : Fin 4} (hb : b ≠ μ) :
    pterm (Th μ m U) x μ b = pterm U (rT μ m x) μ b := by
  have e : Th μ m U ⟨x, μ⟩ * Th μ m U ⟨Lattice4D.shift x μ, b⟩ *
      (Th μ m U ⟨Lattice4D.shift x b, μ⟩)⁻¹ * (Th μ m U ⟨x, b⟩)⁻¹ =
      (U ⟨rT μ m x, μ⟩)⁻¹ * (U ⟨rT μ m x, μ⟩ * U ⟨Lattice4D.shift (rT μ m x) μ, b⟩ *
      (U ⟨Lattice4D.shift (rT μ m x) b, μ⟩)⁻¹ * (U ⟨rT μ m x, b⟩)⁻¹)⁻¹ *
      U ⟨rT μ m x, μ⟩ := by
    rw [Th_self, Th_self, Th_ne μ m U _ hb, Th_ne μ m U _ hb, rF_shift_self, shift_rT_self,
      rT_shift μ m x hb]
    group
  unfold pterm
  rw [e, trace_conj, re_trace_inv]

theorem plaqTerm_Th (U : GaugeConfig G (QTorus N)) (p : Plaquette (QTorus N)) :
    plaqTerm (Th μ m U) p = plaqTerm U (rp μ m p) := by
  obtain ⟨x, a, b, hab⟩ := p
  rw [plaqTerm_eq_pterm, plaqTerm_eq_pterm]
  simp only [rp]
  by_cases ha : a = μ
  · subst ha
    rw [pterm_Th_self a m U x hab.ne', rs_pos a m (Or.inl rfl)]
  by_cases hb : b = μ
  · subst hb
    rw [pterm_symm, pterm_Th_self b m U x hab.ne, pterm_symm, rs_pos b m (Or.inr rfl)]
  · rw [rs_neg μ m (not_or.2 ⟨ha, hb⟩)]
    unfold pterm
    rw [Th_ne μ m U _ ha, Th_ne μ m U _ ha, Th_ne μ m U _ hb, Th_ne μ m U _ hb,
      rF_shift μ m x ha, rF_shift μ m x hb]

theorem continuous_Th : Continuous (Th μ m : GaugeConfig G (QTorus N) → _) := by
  refine continuous_pi fun ℓ => ?_
  unfold Th
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

def rlE : Link (QTorus N) ≃ Link (QTorus N) := ⟨rl μ m, rl μ m, rl_rl μ m, rl_rl μ m⟩

theorem measurePreserving_Th :
    MeasurePreserving (Th μ m) (haarConfigG G (Site := QTorus N)) (haarConfigG G) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Link (QTorus N) => haarG G) (rlE μ m)
  have h2 : MeasurePreserving (fun (U : GaugeConfig G (QTorus N)) ℓ =>
      if ℓ.dir = μ then (U ℓ)⁻¹ else U ℓ) (Measure.pi fun _ => haarG G)
      (Measure.pi fun _ => haarG G) := by
    refine measurePreserving_pi (fun _ => haarG G) (fun _ => haarG G)
      (f := fun (ℓ : Link (QTorus N)) (u : G.carrier) => if ℓ.dir = μ then u⁻¹ else u) fun ℓ => ?_
    split_ifs
    · exact Measure.measurePreserving_inv _
    · exact MeasurePreserving.id _
  have h := h2.comp h1
  suffices hh : Th μ m = (fun (U : GaugeConfig G (QTorus N)) ℓ =>
      if ℓ.dir = μ then (U ℓ)⁻¹ else U ℓ) ∘
        MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (rlE μ m) by rw [hh]; exact h
  funext U ℓ
  have e : MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (rlE μ m) U ℓ = U (rl μ m ℓ) := by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (rlE μ m) U (rl μ m ℓ)
    have e2 : rlE μ m (rl μ m ℓ) = ℓ := rl_rl μ m ℓ
    rwa [e2] at this
  simp only [Function.comp_apply, e, Th]

/-! ## Sides -/

/-- The side of an object at distance `v` from the first plane. -/
def side (h : ℕ) (e : Prop) [Decidable e] (v : ℕ) : Fin 3 :=
  if e then (if v < h then 1 else 2) else if v = 0 ∨ v = h then 0 else if v < h then 1 else 2

def dist (x : QTorus N) : ℕ := (x μ - m).val

def sL (h : ℕ) (ℓ : Link (QTorus N)) : Fin 3 := side h (ℓ.dir = μ) (dist μ m ℓ.site)
def sP (h : ℕ) (p : Plaquette (QTorus N)) : Fin 3 :=
  side h (p.dir1 = μ ∨ p.dir2 = μ) (dist μ m p.site)

/-- Exchange of the two sides. -/
def sw (k : Fin 3) : Fin 3 := if k = 0 then 0 else if k = 1 then 2 else 1

variable {h : ℕ}

theorem dist_lt (hN : N μ = 2 * h) (x : QTorus N) : dist μ m x < 2 * h := by
  rw [← hN]; exact ZMod.val_lt _

theorem dist_rs (hN : N μ = 2 * h) (e : Prop) [Decidable e] (x : QTorus N) :
    dist μ m (rs μ m e x) = if e then 2 * h - 1 - dist μ m x else
      if dist μ m x = 0 then 0 else 2 * h - dist μ m x := by
  have hlt := dist_lt μ m hN x
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have hv : (rs μ m e x) μ - m = -(x μ - m) - if e then 1 else 0 := by
    simp only [rs, Function.update_self]; ring
  by_cases he : e
  · simp only [if_pos he] at hv ⊢
    have : (rs μ m e x) μ - m = ((2 * h - 1 - dist μ m x : ℕ) : ZMod (N μ)) := by
      rw [hv, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hz, hc]; push_cast; ring
    rw [dist, this, ZMod.val_natCast_of_lt (by omega)]
  · simp only [if_neg he] at hv ⊢
    split_ifs with h0
    · have : (rs μ m e x) μ - m = 0 := by rw [hv, ← hc, h0]; simp
      rw [dist, this, ZMod.val_zero]
    · have : (rs μ m e x) μ - m = ((2 * h - dist μ m x : ℕ) : ZMod (N μ)) := by
        rw [hv, Nat.cast_sub (by omega), hz, hc]; ring
      rw [dist, this, ZMod.val_natCast_of_lt (by omega)]

theorem side_rs (hN : N μ = 2 * h) (e : Prop) [Decidable e] (x : QTorus N) :
    side h e (dist μ m (rs μ m e x)) = sw (side h e (dist μ m x)) := by
  have hlt := dist_lt μ m hN x
  rw [dist_rs μ m hN]
  unfold side sw
  by_cases he : e
  · simp only [he, if_true]
    split_ifs <;> first | rfl | omega
  · simp only [he, if_false]
    split_ifs <;> first | rfl | omega

theorem sL_rl (hN : N μ = 2 * h) (ℓ : Link (QTorus N)) :
    sL μ m h (rl μ m ℓ) = sw (sL μ m h ℓ) := side_rs μ m hN _ _

theorem sP_rp (hN : N μ = 2 * h) (p : Plaquette (QTorus N)) :
    sP μ m h (rp μ m p) = sw (sP μ m h p) := side_rs μ m hN _ _

/-- Links on a plane are fixed. -/
theorem rl_plane (hN : N μ = 2 * h) {ℓ : Link (QTorus N)} (h0 : sL μ m h ℓ = 0) :
    ℓ.dir ≠ μ ∧ rl μ m ℓ = ℓ := by
  obtain ⟨x, ν⟩ := ℓ
  have hd : ν ≠ μ := fun e => by
    simp only [sL, side, e, if_true] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
  refine ⟨hd, ?_⟩
  simp only [sL, side, hd, if_false] at h0
  have hv : dist μ m x = 0 ∨ dist μ m x = h := by
    by_contra hc; simp only [hc, if_false] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have h2 : 2 * (x μ - m) = 0 := by
    rw [← hc]; rcases hv with h | h <;> rw [h]
    · simp
    · rw [← hz]; push_cast; ring
  have : rF μ m x = x := by
    funext κ
    by_cases hk : κ = μ
    · subst hk
      simp only [rF, Function.update_self]
      linear_combination -h2
    · simp [rF, hk]
  simp only [rl]
  rw [rs_neg μ m hd, this]

theorem dist_shift_self (hN : N μ = 2 * h) (x : QTorus N) :
    dist μ m (Lattice4D.shift x μ) = if dist μ m x + 1 < 2 * h then dist μ m x + 1 else 0 := by
  have hlt := dist_lt μ m hN x
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have e : (Lattice4D.shift x μ) μ - m = ((dist μ m x + 1 : ℕ) : ZMod (N μ)) := by
    push_cast; rw [hc, shift_qtorus]; simp [qshift]; ring
  split_ifs with h1
  · rw [dist, e, ZMod.val_natCast_of_lt (by omega)]
  · have : dist μ m x + 1 = 2 * h := by omega
    rw [dist, e, this, hz, ZMod.val_zero]

theorem dist_shift_ne (x : QTorus N) {ν : Fin 4} (hν : ν ≠ μ) :
    dist μ m (Lattice4D.shift x ν) = dist μ m x := by
  simp [dist, shift_qtorus, qshift, hν.symm]

/-- The links of `p` lie on the closed side of `p`. -/
theorem link_side (hN : N μ = 2 * h) (p : Plaquette (QTorus N)) {ℓ : Link (QTorus N)}
    (hℓ : ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
      ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩) :
    sL μ m h ℓ = 0 ∨ sL μ m h ℓ = sP μ m h p := by
  obtain ⟨x, a, b, hab⟩ := p
  have hlt := dist_lt μ m hN x
  have hab' : a ≠ b := hab.ne
  by_cases ha : a = μ
  · subst ha
    have hb : b ≠ a := hab'.symm
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, side, true_or, if_true, hb, if_false,
        dist_shift_self a m hN, dist_shift_ne a m x hb] <;>
      split_ifs <;> first | omega | simp
  by_cases hb : b = μ
  · subst hb
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, side, or_true, if_true, ha, if_false,
        dist_shift_self b m hN, dist_shift_ne b m x ha] <;>
      split_ifs <;> omega
  · rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, ha, hb, or_self, dist_shift_ne μ m x ha, dist_shift_ne μ m x hb] <;> simp

theorem plaqTerm_congr {U U' : GaugeConfig G (QTorus N)} (p : Plaquette (QTorus N))
    (hU : ∀ ℓ : Link (QTorus N), (ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
      ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩) → U ℓ = U' ℓ) :
    plaqTerm U p = plaqTerm U' p := by
  unfold plaqTerm plaquetteHolonomy
  simp only [hU _ (Or.inl rfl), hU _ (Or.inr (Or.inl rfl)), hU _ (Or.inr (Or.inr (Or.inl rfl))),
    hU _ (Or.inr (Or.inr (Or.inr rfl)))]

end YangMills.FluxChess

end Halves

-- From `YangMills/TrackBI/Chess.lean`.

/-! ## Track BI, part 3: the chessboard inequality for lowered plaquettes

`ZA β s A` is the partition function with the coupling on the plaquettes of `A` lowered to
`(1 - s) β`; for `s = 1` these plaquettes are removed.
Reflecting through sites gives `ZA(A)² ≤ ZA(A₁) ZA(A₂)` (`ZA_cs`), where `A₁`, `A₂` are the two
symmetrizations of `A`, and `|A₁| + |A₂| = 2 |A|` (`card_sym`).
-/

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section Chess

namespace YangMills.FluxChess

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Weighted sum of `plaqTerm`. -/
def pS (c : Plaquette (QTorus N) → ℝ) (U : GaugeConfig G (QTorus N)) : ℝ :=
  ∑ p, c p * plaqTerm U p

theorem continuous_pS (c : Plaquette (QTorus N) → ℝ) : Continuous (pS (G := G) c) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaqTerm p)

theorem pS_nonneg {c : Plaquette (QTorus N) → ℝ} (hc : ∀ p, 0 ≤ c p)
    (U : GaugeConfig G (QTorus N)) : 0 ≤ pS c U :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (plaqTerm_nonneg U p)

/-- Weight `1 - s` on `A`, weight `1` elsewhere. -/
def cA (s : ℝ) (A : Finset (Plaquette (QTorus N))) (p : Plaquette (QTorus N)) : ℝ :=
  if p ∈ A then 1 - s else 1

variable (G) in
/-- Partition function with the coupling of the plaquettes in `A` lowered from `β` to `(1-s) β`. -/
def ZA (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : ℝ :=
  ∫ U, Real.exp (-β * pS (cA s A) U) ∂haarConfigG G (Site := QTorus N)

theorem continuous_eS (β : ℝ) (c : Plaquette (QTorus N) → ℝ) :
    Continuous fun U : GaugeConfig G (QTorus N) => Real.exp (-β * pS c U) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_pS c))

theorem ZA_empty (β s : ℝ) : ZA G (N := N) β s ∅ = partitionG G (Site := QTorus N) β := by
  unfold ZA partitionG boltz wilsonAction pS cA
  simp

theorem ZA_pos (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : 0 < ZA G β s A := by
  unfold ZA
  rw [integral_pos_iff_support_of_nonneg (fun U => (Real.exp_pos _).le)
    (intC (continuous_eS β _))]
  have hs : Function.support (fun U : GaugeConfig G (QTorus N) =>
      Real.exp (-β * pS (cA s A) U)) = Set.univ := by
    ext U; exact iff_of_true (Real.exp_pos _).ne' trivial
  rw [hs, measure_univ]
  exact one_pos

theorem ZA_le {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (A : Finset (Plaquette (QTorus N))) :
    ZA G β s A ≤ partitionG G (Site := QTorus N) ((1 - s) * β) := by
  refine integral_mono (intC (continuous_eS β _)) (intC (continuous_boltz _)) fun U => ?_
  refine Real.exp_le_exp.2 ?_
  have : (1 - s) * ∑ p, plaqTerm U p ≤ pS (cA s A) U := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (plaqTerm_nonneg U p)
    unfold cA; split_ifs <;> linarith
  unfold wilsonAction
  nlinarith

/-- Symmetrization of `A`: keep side `k` and the planes, and copy side `k` to side `sw k`. -/
def sym (μ : Fin 4) (m : ZMod (N μ)) (h : ℕ) (k : Fin 3) (A : Finset (Plaquette (QTorus N))) :
    Finset (Plaquette (QTorus N)) :=
  Finset.univ.filter fun p => if sP μ m h p = sw k then rp μ m p ∈ A else p ∈ A

theorem mem_sym {μ : Fin 4} {m : ZMod (N μ)} {h : ℕ} {k : Fin 3}
    {A : Finset (Plaquette (QTorus N))} {p : Plaquette (QTorus N)} :
    p ∈ sym μ m h k A ↔ if sP μ m h p = sw k then rp μ m p ∈ A else p ∈ A := by
  simp [sym]

variable (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ}

def rpE : Plaquette (QTorus N) ≃ Plaquette (QTorus N) := ⟨rp μ m, rp μ m, rp_rp μ m, rp_rp μ m⟩

theorem sw_sw (k : Fin 3) : sw (sw k) = k := by fin_cases k <;> rfl

theorem sw_inj {k l : Fin 3} : sw k = l ↔ k = sw l := by
  constructor
  · rintro rfl; rw [sw_sw]
  · rintro rfl; rw [sw_sw]

theorem pS_Th (c : Plaquette (QTorus N) → ℝ) (U : GaugeConfig G (QTorus N)) :
    pS c (Th μ m U) = pS (fun p => c (rp μ m p)) U := by
  unfold pS
  rw [← (rpE μ m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : rpE μ m p = rp μ m p := rfl
  simp only [e, plaqTerm_Th, rp_rp]

theorem off_pS (hN : N μ = 2 * h) (c : Plaquette (QTorus N) → ℝ)
    {k l : Fin 3} (hl : l ≠ 0) (hkl : k ≠ l) (hc : ∀ p, sP μ m h p ≠ k → c p = 0) (β : ℝ) :
    Off (sL μ m h) l fun U : GaugeConfig G (QTorus N) => Real.exp (-β * pS c U) := by
  intro U U' hU
  have : pS c U = pS c U' := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : sP μ m h p = k
    · congr 1
      refine plaqTerm_congr p fun ℓ hℓ => hU ℓ ?_
      rcases link_side μ m hN p hℓ with h0 | h0
      · rw [h0]; exact hl.symm
      · rw [h0, hp]; exact hkl
    · rw [hc p hp, zero_mul, zero_mul]
  simp only [this]

theorem Th_ow (hN : N μ = 2 * h) (V : {ℓ // sL μ m h ℓ = 0} → G.carrier)
    (U : GaugeConfig G (QTorus N)) : Th μ m (ow (sL μ m h) V U) = ow (sL μ m h) V (Th μ m U) := by
  funext ℓ
  by_cases h0 : sL μ m h ℓ = 0
  · obtain ⟨h1, h2⟩ := rl_plane μ m hN h0
    rw [ow_plane _ _ _ h0, Th, if_neg h1, h2, ow_plane _ _ _ h0]
  · have h1 : sL μ m h (rl μ m ℓ) ≠ 0 := by
      rw [sL_rl μ m hN]; intro e; rw [sw_inj] at e; exact h0 e
    rw [ow_off _ _ _ h0]
    unfold Th
    rw [ow_off _ _ _ h1]

/-- **Reflection inequality for lowered couplings.** -/
theorem ZA_cs (hN : N μ = 2 * h) (β s : ℝ) (A : Finset (Plaquette (QTorus N))) :
    ZA G β s A ^ 2 ≤ ZA G β s (sym μ m h 1 A) * ZA G β s (sym μ m h 2 A) := by
  let c : Fin 3 → Plaquette (QTorus N) → ℝ := fun k p => if sP μ m h p = k then cA s A p else 0
  let F : Fin 3 → GaugeConfig G (QTorus N) → ℝ := fun k U => Real.exp (-β * pS (c k) U)
  have hF : ∀ k, Continuous (F k) := fun k => continuous_eS β _
  have hc : ∀ k p, sP μ m h p ≠ k → c k p = 0 := fun k p hp => if_neg hp
  have hc' : ∀ k p, sP μ m h p ≠ sw k → c k (rp μ m p) = 0 := fun k p hp => if_neg (by
    rw [sP_rp μ m hN, sw_inj]; exact hp)
  have hFT : ∀ k U, F k (Th μ m U) = Real.exp (-β * pS (fun p => c k (rp μ m p)) U) :=
    fun k U => by simp only [F]; rw [pS_Th]
  have l0 : ∀ U U' : GaugeConfig G (QTorus N), (∀ ℓ, sL μ m h ℓ = 0 → U ℓ = U' ℓ) →
      F 0 U = F 0 U' := by
    intro U U' hU
    have : pS (c 0) U = pS (c 0) U' := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : sP μ m h p = 0
      · congr 1
        refine plaqTerm_congr p fun ℓ hℓ => hU ℓ ?_
        rcases link_side μ m hN p hℓ with h0 | h0
        · exact h0
        · rw [h0]; exact hp
      · rw [hc 0 p hp, zero_mul, zero_mul]
    simp only [F, this]
  have key := reflect_cs (haarG G) (sL μ m h) (hF 0) (hF 1) (hF 2)
    (fun U => Real.exp_pos _) (fun U => Real.exp_pos _) l0
    (off_pS μ m hN (c 1) (by decide) (by decide) (hc 1) β)
    (off_pS μ m hN (c 2) (by decide) (by decide) (hc 2) β)
    (continuous_Th μ m) (measurePreserving_Th μ m) (Th_ow μ m hN)
    (by
      have := off_pS (G := G) μ m hN (fun p => c 1 (rp μ m p)) (k := 2) (l := 1)
        (by decide) (by decide) (hc' 1) β
      intro U U' hU
      simp only [Function.comp_apply, hFT]
      exact this U U' hU)
    (by
      have := off_pS (G := G) μ m hN (fun p => c 2 (rp μ m p)) (k := 1) (l := 2)
        (by decide) (by decide) (hc' 2) β
      intro U U' hU
      simp only [Function.comp_apply, hFT]
      exact this U U' hU)
  have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have s0 : sw 0 = 0 := rfl
  have s01 : sw 1 = 2 := rfl
  have s02 : sw 2 = 1 := rfl
  have join : ∀ (a b c' e : Plaquette (QTorus N) → ℝ), (∀ p, a p + (b p + c' p) = e p) →
      ∀ U : GaugeConfig G (QTorus N), Real.exp (-β * pS a U) * (Real.exp (-β * pS b U) *
        Real.exp (-β * pS c' U)) = Real.exp (-β * pS e U) := fun a b c' e he U => by
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    congr 2
    unfold pS
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← he p]; ring
  have e0 : ∀ U, F 0 U * (F 1 U * F 2 U) = Real.exp (-β * pS (cA s A) U) :=
    join _ _ _ _ fun p => by
      rcases three (sP μ m h p) with e | e | e <;> simp [c, e]
  have e1 : ∀ U, F 0 U * (F 1 U * F 1 (Th μ m U)) =
      Real.exp (-β * pS (cA s (sym μ m h 1 A)) U) := fun U => by
    rw [hFT]
    refine join _ _ _ _ (fun p => ?_) U
    rcases three (sP μ m h p) with e | e | e <;>
      simp [c, e, cA, mem_sym, sP_rp μ m hN, s0, s01, s02]
  have e2 : ∀ U, F 0 U * (F 2 (Th μ m U) * F 2 U) =
      Real.exp (-β * pS (cA s (sym μ m h 2 A)) U) := fun U => by
    rw [hFT]
    refine join _ _ _ _ (fun p => ?_) U
    rcases three (sP μ m h p) with e | e | e <;>
      simp [c, e, cA, mem_sym, sP_rp μ m hN, s0, s01, s02]
  have key' := key
  simp only [e0, e1, e2] at key'
  exact key'

theorem card_sym (hN : N μ = 2 * h) (A : Finset (Plaquette (QTorus N))) :
    (sym μ m h 1 A).card + (sym μ m h 2 A).card = 2 * A.card := by
  have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have s01 : sw 1 = 2 := rfl
  have s02 : sw 2 = 1 := rfl
  have c : ∀ B : Finset (Plaquette (QTorus N)), B.card = ∑ p, if p ∈ B then 1 else 0 := fun B => by
    simp
  have r : ∀ k : Fin 3, (∑ p, if sP μ m h p = sw k ∧ rp μ m p ∈ A then 1 else 0) =
      ∑ p, if sP μ m h p = k ∧ p ∈ A then 1 else 0 := fun k => by
    rw [← (rpE μ m).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : rpE μ m p = rp μ m p := rfl
    simp only [e, rp_rp, sP_rp μ m hN, sw_inj, sw_sw]
  have e1 : (sym μ m h 1 A).card = (∑ p, if sP μ m h p ≠ 2 ∧ p ∈ A then 1 else 0) +
      ∑ p, if sP μ m h p = sw 1 ∧ rp μ m p ∈ A then 1 else 0 := by
    rw [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hA : p ∈ A <;> by_cases hB : rp μ m p ∈ A <;>
      rcases three (sP μ m h p) with e | e | e <;> simp [hA, hB, e, mem_sym, s01]
  have e2 : (sym μ m h 2 A).card = (∑ p, if sP μ m h p ≠ 1 ∧ p ∈ A then 1 else 0) +
      ∑ p, if sP μ m h p = sw 2 ∧ rp μ m p ∈ A then 1 else 0 := by
    rw [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hA : p ∈ A <;> by_cases hB : rp μ m p ∈ A <;>
      rcases three (sP μ m h p) with e | e | e <;> simp [hA, hB, e, mem_sym, s02]
  rw [e1, e2, r, r, c A, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p ∈ A <;> rcases three (sP μ m h p) with e | e | e <;> simp [hA, e]

end YangMills.FluxChess

end Chess

-- From `YangMills/TrackBI/Growth.lean`.

/-! ## Track BI, part 4: a maximal set of plaquettes has positive density

`g A = log (ZA A / Z)`. Let `lam` be the largest value of `g A / |A|`. The reflection inequality shows
that both symmetrizations of a maximizer are maximizers. Repeated reflection produces a maximizer that
contains all translates of one plaquette by even steps in the two directions orthogonal to it and by
all steps in its own two directions, hence at least a quarter of `#sites` plaquettes.
Result (`ZA_chess`): `ZA(A) / Z ≤ (Z((1-s)β) / Z(β)) ^ (4 |A| / #sites)` for every set `A`.
-/

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section Growth

namespace YangMills.FluxChess

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (G) in
/-- `log (ZA A / Z)`. -/
def gA (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : ℝ :=
  Real.log (ZA G β s A) - Real.log (ZA G (N := N) β s ∅)

theorem gA_cs (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ} (hN : N μ = 2 * h) (β s : ℝ)
    (A : Finset (Plaquette (QTorus N))) :
    2 * gA G β s A ≤ gA G β s (sym μ m h 1 A) + gA G β s (sym μ m h 2 A) := by
  have h1 := Real.log_le_log (pow_pos (ZA_pos (G := G) β s A) 2) (ZA_cs (G := G) μ m hN β s A)
  rw [Real.log_pow, Real.log_mul (ZA_pos _ _ _).ne' (ZA_pos _ _ _).ne'] at h1
  unfold gA
  push_cast at h1
  linarith

variable (G) in
/-- `A` attains the maximal rate `lam`. -/
def Tight (β s lam : ℝ) (A : Finset (Plaquette (QTorus N))) : Prop := gA G β s A = lam * A.card

theorem exists_rate (β s : ℝ) (p₀ : Plaquette (QTorus N)) : ∃ lam : ℝ,
    (∀ A : Finset (Plaquette (QTorus N)), gA G β s A ≤ lam * A.card) ∧
      ∃ p, ∃ A : Finset (Plaquette (QTorus N)), p ∈ A ∧ Tight G β s lam A := by
  classical
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Plaquette (QTorus N)))).filter fun A => A.Nonempty)
    (fun A => gA G β s A / A.card) ⟨{p₀}, by simp⟩
  have hne : A.Nonempty := (Finset.mem_filter.1 hA).2
  refine ⟨gA G β s A / A.card, fun B => ?_, ?_⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [gA]
    · have := hmax B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
      rwa [div_le_iff₀ (Nat.cast_pos.2 hB.card_pos)] at this
  · obtain ⟨p, hp⟩ := hne
    refine ⟨p, A, hp, ?_⟩
    have : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p, hp⟩).ne'
    unfold Tight; field_simp

theorem Tight.sym2 {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) {A : Finset (Plaquette (QTorus N))} (hA : Tight G β s lam A)
    (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ} (hN : N μ = 2 * h) :
    Tight G β s lam (sym μ m h 2 A) := by
  have h1 := gA_cs (G := G) μ m hN β s A
  have h2 := hlam (sym μ m h 1 A)
  have h3 := hlam (sym μ m h 2 A)
  have h4 : ((sym μ m h 1 A).card : ℝ) + (sym μ m h 2 A).card = 2 * A.card := by
    exact_mod_cast card_sym μ m hN A
  unfold Tight at hA ⊢
  rw [hA] at h1
  have h5 : lam * ((sym μ m h 1 A).card : ℝ) + lam * (sym μ m h 2 A).card = 2 * (lam * A.card) := by
    rw [← mul_add, h4]; ring
  linarith

/-! ## Growing a box -/

/-- Step length in direction `ν`: `1` in the plane of the plaquette, `2` across it. -/
def stp (a b ν : Fin 4) : ℕ := if a = ν ∨ b = ν then 1 else 2

/-- The point `y + stp · k`. -/
def bx (a b : Fin 4) (y : QTorus N) (k : Fin 4 → ℕ) : QTorus N :=
  fun ν => y ν + ((stp a b ν * k ν : ℕ) : ZMod (N ν))

/-- `A` contains the box with `r ν` points in direction `ν`. -/
def Has (a b : Fin 4) (hab : a < b) (y : QTorus N) (r : Fin 4 → ℕ)
    (A : Finset (Plaquette (QTorus N))) : Prop :=
  ∀ k : Fin 4 → ℕ, (∀ ν, k ν < r ν) → (⟨bx a b y k, a, b, hab⟩ : Plaquette (QTorus N)) ∈ A

theorem bx_update (a b : Fin 4) (y : QTorus N) (k : Fin 4 → ℕ) (μ : Fin 4) (j : ℕ) :
    bx a b y (Function.update k μ j) =
      Function.update (bx a b y k) μ (y μ + ((stp a b μ * j : ℕ) : ZMod (N μ))) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [bx]
  · simp [bx, h]

theorem Has.grow {a b : Fin 4} {hab : a < b} {y : QTorus N} {r : Fin 4 → ℕ}
    {A : Finset (Plaquette (QTorus N))} (hA : Has a b hab y r A) (μ : Fin 4) {h : ℕ}
    (hN : N μ = 2 * h) (hr : 1 ≤ r μ) (hr2 : stp a b μ * r μ ≤ 2 * h) :
    Has a b hab y (Function.update r μ (min (2 * r μ) (2 * h / stp a b μ)))
      (sym μ (y μ + ((stp a b μ * (r μ - 1) + 1 : ℕ) : ZMod (N μ))) h 2 A) := by
  set m : ZMod (N μ) := y μ + ((stp a b μ * (r μ - 1) + 1 : ℕ) : ZMod (N μ)) with hm
  intro k hk
  have hkμ : k μ < min (2 * r μ) (2 * h / stp a b μ) := by simpa using hk μ
  have hko : ∀ ν, ν ≠ μ → k ν < r ν := fun ν hν => by simpa [hν] using hk ν
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have hx : (bx a b y k) μ = y μ + ((stp a b μ * k μ : ℕ) : ZMod (N μ)) := rfl
  -- membership of a point of the box with `μ`-label `j < r μ`
  have hin : ∀ j, j < r μ → (⟨Function.update (bx a b y k) μ
      (y μ + ((stp a b μ * j : ℕ) : ZMod (N μ))), a, b, hab⟩ : Plaquette (QTorus N)) ∈ A := by
    intro j hj
    rw [← bx_update]
    refine hA _ fun ν => ?_
    by_cases h : ν = μ
    · subst h; simpa using hj
    · simpa [h] using hko ν h
  have hself : Function.update (bx a b y k) μ (y μ + ((stp a b μ * k μ : ℕ) : ZMod (N μ))) =
      bx a b y k := by rw [← hx]; exact Function.update_eq_self _ _
  have hdv : ∀ v : ℕ, v < 2 * h → (bx a b y k) μ - m = (v : ZMod (N μ)) →
      dist μ m (bx a b y k) = v := fun v hv he => by
    rw [dist, he, ZMod.val_natCast_of_lt (by omega)]
  have hsw : sw 2 = 1 := rfl
  rw [mem_sym, hsw]
  by_cases hs : a = μ ∨ b = μ
  · have hst : stp a b μ = 1 := if_pos hs
    simp only [hst, one_mul, Nat.div_one] at *
    have hrp : ∀ j : ℕ, j < r μ → (2 * m - 1 - bx a b y k μ : ZMod (N μ)) = y μ + (j : ZMod (N μ)) →
        rp μ m ⟨bx a b y k, a, b, hab⟩ ∈ A := fun j hj he => by
      have := hin j hj
      rw [← he] at this
      simp only [rp, rs_pos μ m hs]
      exact this
    have hs1 : sP μ m h ⟨bx a b y k, a, b, hab⟩ =
        if dist μ m (bx a b y k) < h then 1 else 2 := by
      simp only [sP, side]; rw [if_pos hs]
    rw [hs1]
    by_cases hkr : k μ < r μ
    · have hv := hdv (2 * h + k μ - (r μ - 1 + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_add (2 * h), hz]; ring)
      rw [hv]
      split_ifs with h1 h2 h2
      · refine hrp (2 * r μ - 1 - k μ - 2 * h) (by omega) ?_
        rw [hx, hm, Nat.cast_sub (by omega), hz, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_sub hr]
        push_cast; ring
      · exact absurd rfl h2
      · exact absurd h2 (by decide)
      · have := hin (k μ) hkr; rwa [hself] at this
    · have hv := hdv (k μ - (r μ - 1 + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega)]; ring)
      rw [hv, if_pos (by omega : k μ - (r μ - 1 + 1) < h), if_pos rfl]
      refine hrp (2 * r μ - 1 - k μ) (by omega) ?_
      rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hr]
      push_cast; ring
  · have hst : stp a b μ = 2 := if_neg hs
    simp only [hst] at *
    have hrp : ∀ j : ℕ, j < r μ → (2 * m - 0 - bx a b y k μ : ZMod (N μ)) =
        y μ + ((2 * j : ℕ) : ZMod (N μ)) → rp μ m ⟨bx a b y k, a, b, hab⟩ ∈ A := fun j hj he => by
      have := hin j hj
      rw [← he] at this
      simp only [rp, rs_neg μ m hs]
      exact this
    have hs1 : sP μ m h ⟨bx a b y k, a, b, hab⟩ =
        if dist μ m (bx a b y k) = 0 ∨ dist μ m (bx a b y k) = h then 0 else
          if dist μ m (bx a b y k) < h then 1 else 2 := by
      simp only [sP, side]; rw [if_neg hs]
    rw [hs1]
    by_cases hkr : k μ < r μ
    · have hv := hdv (2 * h + 2 * k μ - (2 * (r μ - 1) + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_add (2 * h), hz]; ring)
      rw [hv]
      have hmem : (⟨bx a b y k, a, b, hab⟩ : Plaquette (QTorus N)) ∈ A := by
        have := hin (k μ) hkr; rwa [hself] at this
      split_ifs with h0 h1 h1 h2 h2
      · exact absurd h1 (by decide)
      · exact hmem
      · refine hrp (2 * r μ - 1 - k μ - h) (by omega) ?_
        rw [hx, hm, show 2 * (2 * r μ - 1 - k μ - h) = 2 * (2 * r μ - 1 - k μ) - 2 * h by omega,
          Nat.cast_sub (by omega), hz, show 2 * (2 * r μ - 1 - k μ) =
          2 * (2 * (r μ - 1) + 1) - 2 * k μ by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      · exact absurd rfl h2
      · exact absurd h2 (by decide)
      · exact hmem
    · have hv := hdv (2 * k μ - (2 * (r μ - 1) + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega)]; ring)
      rw [hv, if_neg (by omega : ¬(2 * k μ - (2 * (r μ - 1) + 1) = 0 ∨
        2 * k μ - (2 * (r μ - 1) + 1) = h)), if_pos (by omega : 2 * k μ - (2 * (r μ - 1) + 1) < h), if_pos rfl]
      refine hrp (2 * r μ - 1 - k μ) (by omega) ?_
      rw [hx, hm, show 2 * (2 * r μ - 1 - k μ) = 2 * (2 * (r μ - 1) + 1) - 2 * k μ by omega,
        Nat.cast_sub (by omega)]
      push_cast; ring

/-- Number of steps that fit in direction `ν`. -/
def cnt (N : Fin 4 → ℕ) (a b ν : Fin 4) : ℕ := N ν / stp a b ν

theorem grow_dir {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) (he : ∀ μ, Even (N μ)) {a b : Fin 4} {hab : a < b} {y : QTorus N}
    (μ : Fin 4) {r : Fin 4 → ℕ} (hr : r μ = 1)
    (hA : ∃ A, Tight G β s lam A ∧ Has a b hab y r A) (j : ℕ) :
    ∃ A, Tight G β s lam A ∧ Has a b hab y (Function.update r μ (min (2 ^ j) (cnt N a b μ))) A := by
  obtain ⟨h, hh⟩ := he μ
  have hN : N μ = 2 * h := by omega
  have hNp : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hst : stp a b μ = 1 ∨ stp a b μ = 2 := by unfold stp; split_ifs <;> simp
  have hc : 1 ≤ cnt N a b μ := by
    unfold cnt; rcases hst with e | e <;> rw [e] <;> omega
  induction j with
  | zero =>
    obtain ⟨A, h1, h2⟩ := hA
    refine ⟨A, h1, ?_⟩
    have : Function.update r μ (min (2 ^ 0) (cnt N a b μ)) = r := by
      rw [pow_zero, min_eq_left hc, ← hr, Function.update_eq_self]
    rwa [this]
  | succ j ih =>
    obtain ⟨A, h1, h2⟩ := ih
    have h3 := h2.grow μ hN (by
      have := Nat.one_le_two_pow (n := j)
      simp only [Function.update_self]; omega) (by
      simp only [Function.update_self]
      have : min (2 ^ j) (cnt N a b μ) ≤ cnt N a b μ := min_le_right _ _
      refine (Nat.mul_le_mul_left _ this).trans ?_
      rw [← hN]; exact Nat.mul_div_le _ _)
    simp only [Function.update_self, Function.update_idem] at h3
    have e : min (2 * min (2 ^ j) (cnt N a b μ)) (2 * h / stp a b μ) =
        min (2 ^ (j + 1)) (cnt N a b μ) := by
      have : cnt N a b μ = 2 * h / stp a b μ := by rw [cnt, hN]
      rw [← this, pow_succ]; omega
    rw [e] at h3
    exact ⟨_, h1.sym2 hlam μ _ hN, h3⟩

theorem grow_all {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) (he : ∀ μ, Even (N μ)) {p : Plaquette (QTorus N)}
    {A : Finset (Plaquette (QTorus N))} (hp : p ∈ A) (hA : Tight G β s lam A) :
    ∃ B, Tight G β s lam B ∧ Has p.dir1 p.dir2 p.h_lt p.site (cnt N p.dir1 p.dir2) B := by
  classical
  have key : ∀ S : Finset (Fin 4), ∃ B, Tight G β s lam B ∧ Has p.dir1 p.dir2 p.h_lt p.site
      (fun ν => if ν ∈ S then cnt N p.dir1 p.dir2 ν else 1) B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨A, hA, fun k hk => ?_⟩
      have : bx p.dir1 p.dir2 p.site k = p.site := by
        funext ν
        have := hk ν
        simp only [Finset.notMem_empty, if_false, Nat.lt_one_iff] at this
        simp [bx, this]
      rw [this]; exact hp
    | insert μ S hμ ih =>
      obtain ⟨B, h1, h2⟩ := grow_dir hlam he μ (by simp [hμ]) ih (cnt N p.dir1 p.dir2 μ)
      refine ⟨B, h1, ?_⟩
      convert h2 using 1
      funext ν
      by_cases h : ν = μ
      · subst h
        rw [Function.update_self, min_eq_right Nat.lt_two_pow_self.le]; simp
      · simp [h]
  obtain ⟨B, h1, h2⟩ := key Finset.univ
  exact ⟨B, h1, by simpa using h2⟩

theorem Has.card {a b : Fin 4} {hab : a < b} {y : QTorus N}
    {A : Finset (Plaquette (QTorus N))} (hA : Has a b hab y (cnt N a b) A)
    (he : ∀ μ, Even (N μ)) : Fintype.card (QTorus N) ≤ 4 * A.card := by
  classical
  have h1 : Fintype.card ((ν : Fin 4) → Fin (cnt N a b ν)) ≤ A.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun k => (⟨bx a b y fun ν => k ν, a, b, hab⟩ : Plaquette (QTorus N)))
      (fun k _ => hA _ fun ν => (k ν).2) fun k _ k' _ h => ?_
    funext ν
    have h2 := congrFun (congrArg Plaquette.site h) ν
    simp only [bx] at h2
    have h3 := congrArg ZMod.val (add_left_cancel h2)
    have hle : stp a b ν * cnt N a b ν ≤ N ν := Nat.mul_div_le _ _
    have hsp : 0 < stp a b ν := by unfold stp; split_ifs <;> norm_num
    have b1 := (Nat.mul_lt_mul_left hsp).2 (k ν).2
    have b2 := (Nat.mul_lt_mul_left hsp).2 (k' ν).2
    rw [ZMod.val_natCast_of_lt (b1.trans_le hle), ZMod.val_natCast_of_lt (b2.trans_le hle)] at h3
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hsp h3)
  have h2 : Fintype.card (QTorus N) = ∏ ν, N ν := by
    rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun ν _ => ZMod.card _
  have h3 : ∏ ν, N ν = (∏ ν, stp a b ν) * ∏ ν, cnt N a b ν := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => (Nat.mul_div_cancel' ?_).symm
    unfold stp; split_ifs
    · exact one_dvd _
    · exact (he ν).two_dvd
  have h4 : ∏ ν, stp a b ν = 4 := by
    have : ∀ a b : Fin 4, a < b → ∏ ν, stp a b ν = 4 := by decide
    exact this a b hab
  rw [Fintype.card_pi] at h1
  simp only [Fintype.card_fin] at h1
  rw [h2, h3, h4]
  omega

/-- **Chessboard estimate.** Lowering the coupling on any set `A` of plaquettes raises the partition
function by at most the power `4 |A| / #sites` of the effect of lowering it everywhere. -/
theorem ZA_chess (he : ∀ μ, Even (N μ)) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (A : Finset (Plaquette (QTorus N))) :
    Real.log (ZA G β s A) - Real.log (partitionG G (Site := QTorus N) β) ≤
      4 * A.card / Fintype.card (QTorus N) *
        (Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β)) := by
  obtain ⟨lam, hlam, p, B, hp, hB⟩ := exists_rate (G := G) (N := N) β s ⟨0, 0, 1, by decide⟩
  obtain ⟨B', hB', hHas⟩ := grow_all hlam he hp hB
  have hc : (Fintype.card (QTorus N) : ℝ) ≤ 4 * B'.card := by exact_mod_cast hHas.card he
  have hV : (0 : ℝ) < Fintype.card (QTorus N) := Nat.cast_pos.2 Fintype.card_pos
  set D := Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β) with hD
  have h1 : lam * B'.card ≤ D := by
    rw [← hB', gA, ZA_empty]
    exact sub_le_sub_right (Real.log_le_log (ZA_pos _ _ _) (ZA_le hβ hs B')) _
  have h2 := hlam A
  rw [gA, ZA_empty] at h2
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := by
    rw [hD, sub_nonneg]
    refine Real.log_le_log (partition_pos hβ) (integral_mono (integrable_boltz hβ)
      (integrable_boltz (mul_nonneg (by linarith) hβ)) fun U => Real.exp_le_exp.2 ?_)
    unfold wilsonAction
    have : 0 ≤ ∑ p, plaqTerm U p := Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p
    nlinarith [mul_nonneg hs hβ, mul_nonneg (mul_nonneg hs hβ) this]
  have h3 : lam ≤ 4 * D / Fintype.card (QTorus N) := by
    rw [le_div_iff₀ hV]
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith
    · nlinarith
  refine h2.trans ((mul_le_mul_of_nonneg_right h3 hA0).trans (le_of_eq ?_))
  ring

end YangMills.FluxChess

end Growth

-- From `YangMills/TrackBI/LargeField.lean`.

/-! ## Track BI, part 5: the large-field estimate for the Wilson measure

`large_field_su2`: there is `C` such that for `β ≥ 1`, every torus with even sides, every finite set `S`
of plaquettes and every `t`,
`P_β (∀ p ∈ S, plaqTerm U p ≥ t) ≤ (C β^24 e^{-β t}) ^ |S|`.
The constant does not depend on the torus, on `S` or on `t`.
-/

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped ENNReal

noncomputable section LargeField

namespace YangMills.FluxChess

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (G) in
/-- Exponential Chebyshev bound at the plaquettes of `S`. -/
theorem prob_le {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (S : Finset (Plaquette (QTorus N))) (t : ℝ) :
    (ymMeasureG G (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
      Real.exp (-(s * β * t * S.card)) * (ZA G β s S / partitionG G (Site := QTorus N) β) := by
  set E : Set (GaugeConfig G (QTorus N)) := {U | ∀ p ∈ S, t ≤ plaqTerm U p}
  have hE : MeasurableSet E := by
    have : E = ⋂ p ∈ S, {U | t ≤ plaqTerm U p} := by ext U; simp [E]
    rw [this]
    exact (isClosed_biInter fun p _ =>
      isClosed_le continuous_const (continuous_plaqTerm p)).measurableSet
  have hZ := partition_pos (G := G) (Site := QTorus N) hβ
  have h1 : (ymMeasureG G (Site := QTorus N) β).real E =
      (partitionG G (Site := QTorus N) β)⁻¹ * ∫ U in E, boltz β U ∂haarConfigG G := by
    rw [Measure.real, ymMeasureG, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le,
      integral_eq_lintegral_of_nonneg_ae (f := boltz β)
        (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le) (continuous_boltz β).aestronglyMeasurable]
  have h2 : ∫ U in E, boltz β U ∂haarConfigG G (Site := QTorus N) ≤
      Real.exp (-(s * β * t * S.card)) * ZA G β s S := by
    unfold ZA
    rw [← integral_const_mul]
    have hi : Integrable (fun U : GaugeConfig G (QTorus N) => Real.exp (-(s * β * t * S.card)) *
        Real.exp (-β * pS (cA s S) U)) (haarConfigG G) := (intC (continuous_eS β _)).const_mul _
    refine (setIntegral_mono_on (integrable_boltz hβ).integrableOn hi.integrableOn hE
      fun U hU => ?_).trans (setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun U => by positivity))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : pS (cA s S) U = ∑ p, plaqTerm U p - s * ∑ p ∈ S, plaqTerm U p := by
      unfold pS cA
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ S)
        (fun p => plaqTerm U p), ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p => p ∈ S) (fun p => (if p ∈ S then 1 - s else 1) * plaqTerm U p)]
      have f1 : Finset.univ.filter (fun p => p ∈ S) = S := by ext; simp
      rw [f1, Finset.sum_congr rfl fun p hp => by rw [if_pos hp],
        Finset.sum_congr (s₁ := Finset.univ.filter fun p => p ∉ S) rfl fun p hp => by
          rw [if_neg (Finset.mem_filter.1 hp).2, one_mul], ← Finset.mul_sum]
      ring
    have h3 : t * S.card ≤ ∑ p ∈ S, plaqTerm U p := by
      have := Finset.sum_le_sum fun p hp => hU p hp
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hβ)
    unfold wilsonAction
    rw [e]
    linarith
  rw [h1, ← mul_div_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hZ.le)

variable (G) in
/-- **Large-field estimate, general gauge group.** For `0 ≤ s ≤ 1`, with `V` the number of sites,
`P(∀ p ∈ S, plaqTerm ≥ t) ≤ e^{-sβt|S|} (Z((1-s)β)/Z(β))^{4|S|/V}`. -/
theorem large_field_general (he : ∀ μ, Even (N μ)) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (S : Finset (Plaquette (QTorus N))) (t : ℝ) :
    (ymMeasureG G (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
      Real.exp (-(s * β * t * S.card) + 4 * S.card / Fintype.card (QTorus N) *
        (Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β))) := by
  refine (prob_le G hβ hs S t).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := ZA_chess (G := G) he hβ hs hs1 S
  rw [← Real.log_div (ZA_pos _ _ _).ne' (partition_pos hβ).ne'] at h
  exact (Real.log_le_iff_le_exp (div_pos (ZA_pos _ _ _) (partition_pos hβ))).1 h

end YangMills.FluxChess

end LargeField

#print axioms YangMills.FluxChess.large_field_general
