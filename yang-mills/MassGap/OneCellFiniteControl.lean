import MassGap.OneCell

/-! # A positive control for the path clause, and what the clause cannot see

**The mass gap is not proved.** The clause `PathCore` built on `StepsDown` and `Joins` is false for the Wilson family (`OneCellReferee.md`). This file is about the
abstract clauses only.

The model: independent spins `U e` with law `μ`, and a set `F` of links that carry a class label. A configuration is allowed if all links of `F` lie in `S`, or
all lie in `Sᶜ`. The first class has weight `lam`, the second has weight `1`. No cell contains all of `F`, so one-cell changes keep the class.

* `steps_class`: `StepsDown` holds with `M = 1`, `τ = 0` and every boundary condition typical. `δ` is the number of boxes that cover a cell;
* `joins_class`: `Joins` holds off `F`, with `τ = 0`. The path has one step for each cell;
* `share_class`, `any_share`: the first class can have any probability strictly between `0` and `1`, while all constants above stay the same.

So the two clauses do not control the relative weight of the classes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell.Control
open MeasureTheory Filter Finset
open YangMills.LocalBox

variable {ι T Q X : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]

/-- All label links lie in `S`. -/
def inClass (F : Finset T) (S : Set X) : Set (T → X) := {U | ∀ e ∈ F, U e ∈ S}

/-- The weight: `lam` on the first class, `1` on the second, `0` elsewhere. -/
def classW (F : Finset T) (S : Set X) (lam : ℝ) (U : T → X) : ℝ :=
  open Classical in if U ∈ inClass F S then lam else if U ∈ inClass F Sᶜ then 1 else 0

/-- `1` if something changes. -/
def ind (U V : T → X) : ℝ := open Classical in if U = V then 0 else 1

section Basic
variable {F : Finset T} {S : Set X} {lam : ℝ} {U V : T → X}

theorem measurable_inClass (hS : MeasurableSet S) : MeasurableSet (inClass F S : Set (T → X)) := by
  have : (inClass F S : Set (T → X)) = ⋂ e, ⋂ (_ : e ∈ F), (fun U : T → X => U e) ⁻¹' S := by ext; simp [inClass]
  rw [this]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => measurable_pi_apply e hS

theorem measurable_classW (hS : MeasurableSet S) : Measurable (classW F S lam : (T → X) → ℝ) := by
  classical
  unfold classW
  exact Measurable.ite (measurable_inClass hS) measurable_const
    (Measurable.ite (measurable_inClass hS.compl) measurable_const measurable_const)

theorem classW_nonneg (h : 0 < lam) (U : T → X) : 0 ≤ classW F S lam U := by
  unfold classW; split_ifs <;> linarith

theorem classW_le (h : 0 < lam) (U : T → X) : classW F S lam U ≤ lam + 1 := by
  unfold classW; split_ifs <;> linarith

/-- The weight sees only on which side the label links are. -/
theorem classW_congr (h : ∀ e ∈ F, (U e ∈ S ↔ V e ∈ S)) : classW F S lam U = classW F S lam V := by
  have h1 : U ∈ inClass F S ↔ V ∈ inClass F S := forall₂_congr h
  have h2 : U ∈ inClass F Sᶜ ↔ V ∈ inClass F Sᶜ := forall₂_congr fun e he => not_congr (h e he)
  unfold classW
  by_cases a : U ∈ inClass F S
  · rw [if_pos a, if_pos (h1.1 a)]
  rw [if_neg a, if_neg fun h => a (h1.2 h)]
  by_cases b : U ∈ inClass F Sᶜ
  · rw [if_pos b, if_pos (h2.1 b)]
  · rw [if_neg b, if_neg fun h => b (h2.2 h)]

theorem allowed (h : 0 < classW F S lam U) : U ∈ inClass F S ∨ U ∈ inClass F Sᶜ := by
  by_contra hn
  rw [not_or] at hn
  simp [classW, hn.1, hn.2] at h

/-- **A change that spares one label link keeps the class.** -/
theorem same_side (hU : 0 < classW F S lam U) (hV : 0 < classW F S lam V) {d : T} (hd : d ∈ F) (eq : U d = V d) :
    ∀ e ∈ F, (U e ∈ S ↔ V e ∈ S) := by
  intro e he
  rcases allowed hU with u | u <;> rcases allowed hV with v | v
  · exact ⟨fun _ => v e he, fun _ => u e he⟩
  · exact absurd (eq ▸ u d hd) (v d hd)
  · exact absurd (eq ▸ v d hd) (u d hd)
  · exact ⟨fun h => absurd h (u e he), fun h => absurd h (v e he)⟩

/-- Every change off the label links is allowed. So the classes are not frozen inside. -/
theorem moves (hU : 0 < classW F S lam U) (h : ∀ e ∈ F, U e = V e) : 0 < classW F S lam V := by
  rwa [← classW_congr (U := U) fun e he => by rw [h e he]]

end Basic

theorem charge_ind [MeasurableEq X] : Charge (ind : (T → X) → (T → X) → ℝ) := by
  classical
  refine ⟨?_, fun U V => ?_, fun U V h => ?_, 1, fun U V => ?_⟩
  · have : MeasurableSet {q : (T → X) × (T → X) | q.1 = q.2} := by
      have : {q : (T → X) × (T → X) | q.1 = q.2} = ⋂ e, {q | q.1 e = q.2 e} := by ext; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun e => measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_fst) ((measurable_pi_apply e).comp measurable_snd)
    exact Measurable.ite this measurable_const measurable_const
  · unfold ind; split_ifs <;> norm_num
  · simp [ind, h]
  · unfold ind; split_ifs <;> norm_num

theorem measurable_ind [MeasurableEq X] {Y : Type*} [MeasurableSpace Y] {f g : Y → T → X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => ind (f y) (g y) := charge_ind.meas.comp (hf.prodMk hg)

theorem measurable_near [MeasurableEq X] {cell : T → Q} {w : (T → X) → ℝ} (hw : Measurable w) :
    MeasurableSet {q : (T → X) × (T → X) | Near cell w q.1 q.2} := by
  have : {q : (T → X) × (T → X) | Near cell w q.1 q.2} =
      {q | 0 < w q.1} ∩ ({q | 0 < w q.2} ∩ ⋃ y, ⋂ e, ⋂ (_ : cell e ≠ y), {q | q.1 e = q.2 e}) := by
    ext; simp [Near]
  rw [this]
  exact (measurableSet_lt measurable_const (hw.comp measurable_fst)).inter ((measurableSet_lt measurable_const (hw.comp measurable_snd)).inter
    (MeasurableSet.iUnion fun y => MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_fst) ((measurable_pi_apply e).comp measurable_snd)))

section Model
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : Finset T} {S : Set X} {lam : ℝ}

/-- A function that is at least `m > 0` on a box of positive measure has a positive integral. -/
theorem pos_of_box {f : (T → X) → ℝ} (hf : Measurable f) (h0 : ∀ U, 0 ≤ f U) (hb : ∃ M : ℝ, ∀ U, f U ≤ M) {A : T → Set X}
    (mA : ∀ e, MeasurableSet (A e)) (pA : ∀ e, μ (A e) ≠ 0) {m : ℝ} (hm : 0 < m) (h : ∀ W : T → X, (∀ e, W e ∈ A e) → m ≤ f W) :
    0 < ∫ W, f W ∂(Measure.pi fun _ : T => μ) := by
  obtain ⟨M, hM⟩ := hb
  have mB : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi mA
  have p : 0 < (Measure.pi fun _ : T => μ).real (Set.univ.pi A) := ENNReal.toReal_pos (by
    rw [Measure.pi_pi]; exact prod_ne_zero_iff.2 fun e _ => pA e) (measure_ne_top _ _)
  have e : ∫ W, (Set.univ.pi A).indicator (fun _ => m) W ∂(Measure.pi fun _ : T => μ) = (Measure.pi fun _ : T => μ).real (Set.univ.pi A) * m := by
    rw [integral_indicator mB, setIntegral_const, smul_eq_mul]
  refine (mul_pos p hm).trans_le (e ▸ integral_mono ((integrable_const m).indicator mB)
    (Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun U => by rw [Real.norm_of_nonneg (h0 U)]; exact hM U)) fun W => ?_)
  by_cases hW : W ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem hW]; exact h W fun e => hW e trivial
  · rw [Set.indicator_of_notMem hW]; exact h0 W

/-- With an allowed boundary condition the weight in a box is not zero. -/
theorem glue_pos {cell : T → Q} (hS : MeasurableSet S) (h1 : μ S ≠ 0) (h2 : μ Sᶜ ≠ 0) (hl : 0 < lam) (D : Finset Q) {U : T → X}
    (hU : 0 < classW F S lam U) : 0 < ∫ W, classW F S lam (glue cell D U W) ∂(Measure.pi fun _ : T => μ) := by
  classical
  have key : ∀ S' : Set X, MeasurableSet S' → μ S' ≠ 0 → U ∈ inClass F S' → (S' = S ∨ S' = Sᶜ) →
      0 < ∫ W, classW F S lam (glue cell D U W) ∂(Measure.pi fun _ : T => μ) := fun S' mS' p hU' hc => by
    refine pos_of_box ((measurable_classW hS).comp (Split.meas_glue U)) (fun W => classW_nonneg hl _) ⟨lam + 1, fun W => classW_le hl _⟩
      (A := fun _ => S') (fun _ => mS') (fun _ => p) hU fun W hW => le_of_eq (classW_congr fun e he => ?_)
    have a : glue cell D U W e ∈ S' := by
      by_cases hd : cell e ∈ D
      · simpa [glue, hd] using hW e
      · simpa [glue, hd] using hU' e he
    rcases hc with rfl | rfl
    · exact ⟨fun _ => a, fun _ => hU' e he⟩
    · exact ⟨fun h => absurd h (hU' e he), fun h => absurd h a⟩
  rcases allowed hU with u | u
  · exact key S hS h1 u (Or.inl rfl)
  · exact key Sᶜ hS.compl h2 u (Or.inr rfl)

variable (μ F) in
/-- The model as a weight. -/
def classWeight (hS : MeasurableSet S) (h1 : μ S ≠ 0) (hl : 0 < lam) : Weight T μ where
  toFun := classW F S lam
  meas := measurable_classW hS
  nonneg := classW_nonneg hl
  bdd := ⟨lam + 1, classW_le hl⟩
  pos := pos_of_box (measurable_classW hS) (classW_nonneg hl) ⟨lam + 1, classW_le hl⟩ (A := fun _ => S) (fun _ => hS) (fun _ => h1) hl
    fun _ hW => le_of_eq (if_pos fun e _ => hW e).symm

/-- The weight of the model reads only the label links. -/
def classSplit (cell : T → Q) (hS : MeasurableSet S) (hl : 0 < lam) (D : Finset Q) :
    Split cell (classW F S lam) D (D ∪ F.image cell) where
  inner := classW F S lam
  outer := fun _ => 1
  inner_meas := measurable_classW hS
  outer_meas := measurable_const
  inner_nonneg := classW_nonneg hl
  outer_nonneg := fun _ => zero_le_one
  inner_bdd := ⟨lam + 1, classW_le hl⟩
  outer_bdd := ⟨1, fun _ => le_rfl⟩
  eq := fun _ => (mul_one _).symm
  inner_local := fun U V h => classW_congr fun e he => by rw [h e (mem_union_right _ (mem_image_of_mem cell he))]
  outer_local := fun _ _ _ => rfl

/-- **`StepsDown` holds in the model**, with constants that do not depend on `lam`. -/
theorem steps_class [MeasurableEq X] {cell : T → Q} (hS : MeasurableSet S) (h1 : μ S ≠ 0) (h2 : μ Sᶜ ≠ 0) (hl : 0 < lam)
    (free : ∀ y, ∃ e ∈ F, cell e ≠ y) {Λ : ι → Finset Q} {δ : ℝ} (cov : ∀ y, δ ≤ #{i | y ∈ Λ i}) :
    StepsDown μ cell (classW F S lam) Λ Set.univ ind δ 1 0 := by
  classical
  intro U V _ _ ne near
  obtain ⟨hU, hV, y, hy⟩ := near
  obtain ⟨d, hd, hdy⟩ := free y
  have side := same_side hU hV hd (hy d hdy)
  have c1 : ind U V = 1 := by simp [ind, ne]
  refine ⟨fun i => if y ∈ Λ i then 0 else 1, ?_, fun i => ?_⟩
  · have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => y ∈ Λ i)
    have h' : (#{i | y ∈ Λ i} : ℝ) + #{i | ¬ y ∈ Λ i} = Fintype.card ι := by exact_mod_cast h
    have e : ∑ i, (if y ∈ Λ i then (0 : ℝ) else 1) = #{i | ¬ y ∈ Λ i} := by
      rw [← sum_filter_not_add_sum_filter _ (fun i => y ∈ Λ i), sum_congr rfl fun i hi => if_neg (mem_filter.1 hi).2,
        sum_congr (rfl : filter (fun i => y ∈ Λ i) univ = _) fun i hi => if_pos (mem_filter.1 hi).2]
      simp
    rw [e, c1]; linarith [cov y]
  -- one box
  have s := classSplit (F := F) cell hS hl (Λ i)
  have glueW : ∀ W, classW F S lam (glue cell (Λ i) U W) = classW F S lam (glue cell (Λ i) V W) := fun W => classW_congr fun e he => by
    by_cases h : cell e ∈ Λ i
    · simp [glue, h]
    · simpa [glue, h] using side e he
  have ZU : 0 < s.Z μ U := s.Z_pos (glue_pos hS h1 h2 hl _ hU)
  have ZV : 0 < s.Z μ V := s.Z_pos (glue_pos hS h1 h2 hl _ hV)
  have inn : ∀ W, s.inner (glue cell (Λ i) U W) * s.outer U = s.inner (glue cell (Λ i) V W) * s.outer V := fun W => by
    have := glueW W
    rwa [s.eq, s.eq, s.outer_glue, s.outer_glue] at this
  have base : s.base μ U = s.base μ V := by
    have oU := s.outer_pos hU
    have oV := s.outer_pos hV
    have eZ : s.Z μ U * s.outer U = s.Z μ V * s.outer V := by
      unfold Split.Z
      rw [← integral_mul_const, ← integral_mul_const]
      simp_rw [inn]
    unfold Split.base
    congr 1; funext W
    congr 1
    rw [div_eq_div_iff ZU.ne' ZV.ne']
    have h1 := inn W
    have : (s.inner (glue cell (Λ i) U W) * s.Z μ V) * (s.outer U * s.outer V) =
        (s.inner (glue cell (Λ i) V W) * s.Z μ U) * (s.outer U * s.outer V) := by linear_combination (s.Z μ V * s.outer V) * h1 - (s.inner (glue cell (Λ i) V W) * s.outer V) * eZ
    exact mul_right_cancel₀ (mul_pos oU oV).ne' this
  haveI := s.prob_base (μ := μ) ZU
  let Φ : (T → X) → ℕ → T → X := fun W j => if j = 0 then glue cell (Λ i) U W else glue cell (Λ i) V W
  have mj : ∀ j, Measurable fun W => Φ W j := fun j => by
    by_cases h : j = 0
    · simp only [Φ, h, if_true]; exact Split.meas_glue U
    · simp only [Φ, h, if_false]; exact Split.meas_glue V
  have mΦ : Measurable Φ := measurable_pi_lambda _ mj
  have law : ∀ (j : ℕ) (f : (T → X) → ℂ), f ∈ bounded T X → ∫ p, f (p j) ∂((s.base μ U).map Φ) = ∫ W, f (Φ W j) ∂(s.base μ U) := fun j f hf =>
    integral_map mΦ.aemeasurable (hf.1.comp (measurable_pi_apply j)).aestronglyMeasurable
  have lawR : ∀ (j : ℕ) (r : (T → X) → ℝ), Rough r → ∫ p, r (p j) ∂((s.base μ U).map Φ) = ∫ W, r (Φ W j) ∂(s.base μ U) := fun j r hr =>
    integral_map mΦ.aemeasurable (hr.meas.comp (measurable_pi_apply j)).aestronglyMeasurable
  have lU : ∀ f : (T → X) → ℂ, ∫ W, f (glue cell (Λ i) U W) ∂(s.base μ U) = heat μ cell (classW F S lam) (Λ i) f U := s.integral_base hU ZU
  have lV : ∀ f : (T → X) → ℂ, ∫ W, f (glue cell (Λ i) V W) ∂(s.base μ U) = heat μ cell (classW F S lam) (Λ i) f V := fun f => by
    rw [base]; exact s.integral_base hV ZV f
  have re : ∀ (r : (T → X) → ℝ) (g : (T → X) → T → X), ∫ W, r (g W) ∂(s.base μ U) = (∫ W, (r (g W) : ℂ) ∂(s.base μ U)).re := fun r g => by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  refine ⟨(s.base μ U).map Φ, 1, ∅, ⟨Measure.isProbabilityMeasure_map mΦ.aemeasurable, fun j => measurable_pi_apply j, MeasurableSet.empty, by simp,
    ?_, ?_, ?_⟩, fun f hf => ?_, fun f hf => ?_⟩
  · have mN := (measurable_near (cell := cell) (measurable_classW (F := F) (lam := lam) hS)).preimage
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1) : Measurable fun p : ℕ → T → X => (p 0, p 1))
    have h : ∀ᵐ p ∂((s.base μ U).map Φ), Near cell (classW F S lam) (p 0) (p 1) := by
      refine (ae_map_iff mΦ.aemeasurable mN).2 ?_
      filter_upwards [s.base_pos (μ := μ) hU] with W hW
      refine ⟨hW, show 0 < classW F S lam (glue cell (Λ i) V W) from glueW W ▸ hW, y, fun e he => ?_⟩
      show glue cell (Λ i) U W e = glue cell (Λ i) V W e
      by_cases h : cell e ∈ Λ i
      · simp [glue, h]
      · simpa [glue, h] using hy e he
    filter_upwards [h] with p hp _ j hj
    obtain rfl : j = 0 := by omega
    exact hp
  · have mc : Measurable fun p : ℕ → T → X => ∑ j ∈ range 1, ind (p j) (p (j + 1)) := Finset.measurable_sum _ fun j _ =>
      measurable_ind (measurable_pi_apply j) (measurable_pi_apply (j + 1))
    rw [integral_map mΦ.aemeasurable mc.aestronglyMeasurable]
    simp only [range_one, sum_singleton]
    show ∫ W, ind (glue cell (Λ i) U W) (glue cell (Λ i) V W) ∂(s.base μ U) ≤ _
    by_cases h : y ∈ Λ i
    · have : ∀ W, ind (glue cell (Λ i) U W) (glue cell (Λ i) V W) = 0 := fun W => if_pos (funext fun e => by
        by_cases he : cell e ∈ Λ i
        · simp [glue, he]
        · simpa [glue, he] using hy e fun h' => he (h' ▸ h))
      simp [this, h]
    · rw [if_neg h]
      have i1 : Integrable (fun W => ind (glue cell (Λ i) U W) (glue cell (Λ i) V W)) (s.base μ U) :=
        Integrable.of_bound (measurable_ind (Split.meas_glue U) (Split.meas_glue V)).aestronglyMeasurable 1 (Eventually.of_forall fun W => by
          rw [Real.norm_of_nonneg (charge_ind.nonneg _ _)]; unfold ind; split_ifs <;> norm_num)
      refine (integral_mono i1 (integrable_const (1 : ℝ)) fun W => ?_).trans (by simp)
      show ind _ _ ≤ (1 : ℝ)
      unfold ind; split_ifs <;> norm_num
  · intro r hr
    obtain ⟨H, hH⟩ := hr.bdd
    have ij : ∀ j, Integrable (fun p : ℕ → T → X => r (p j)) ((s.base μ U).map Φ) := fun j => by
      haveI := Measure.isProbabilityMeasure_map (μ := s.base μ U) mΦ.aemeasurable
      exact Integrable.of_bound (hr.meas.comp (measurable_pi_apply j)).aestronglyMeasurable H (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hr.nonneg _)]; exact hH _)
    rw [integral_finsetSum _ fun j _ => ij j, sum_range_succ, sum_range_one, lawR 0 r hr, lawR 1 r hr, one_mul]
    show ∫ W, r (glue cell (Λ i) U W) ∂(s.base μ U) + ∫ W, r (glue cell (Λ i) V W) ∂(s.base μ U) ≤ _
    rw [re, re, lU fun W => (r W : ℂ), lV fun W => (r W : ℂ)]
    exact le_rfl
  · rw [law 0 f hf]; exact lU f
  · rw [law 1 f hf]; exact lV f

end Model

/-! ## Joining two independent configurations -/

section Join
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Take the links of `A` from the second configuration. -/
def mix (A : Set T) (q : (T → X) × (T → X)) : T → X := fun e => open Classical in if e ∈ A then q.2 e else q.1 e

theorem measurable_mix (A : Set T) : Measurable (mix A : (T → X) × (T → X) → T → X) := by
  classical
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e ∈ A
  · simp only [mix, h, if_true]; exact (measurable_pi_apply e).comp measurable_snd
  · simp only [mix, h, if_false]; exact (measurable_pi_apply e).comp measurable_fst

/-- Exchanging the links of `A` between two independent configurations changes nothing. -/
theorem exchange (A : Set T) : MeasurePreserving (fun q : (T → X) × (T → X) => (mix A q, mix A q.swap))
    ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => μ)) ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => μ)) := by
  classical
  have E := measurePreserving_arrowProdEquivProdArrow X X T (fun _ => μ) (fun _ => μ)
  let f : T → X × X → X × X := fun e => if e ∈ A then Prod.swap else id
  have hf : ∀ e, MeasurePreserving (f e) (μ.prod μ) (μ.prod μ) := fun e => by
    by_cases h : e ∈ A
    · simp only [f, h, if_true]; exact Measure.measurePreserving_swap
    · simp only [f, h, if_false]; exact MeasurePreserving.id _
  have P := measurePreserving_pi (fun _ : T => μ.prod μ) (fun _ : T => μ.prod μ) hf
  have := (E.comp P).comp E.symm
  convert this using 1
  funext q
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> by_cases h : e ∈ A <;>
    simp [mix, f, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

variable (w : Weight T μ)

/-- The normalized weight as a measure. -/
def wlaw : Measure (T → X) :=
  (Measure.pi fun _ : T => μ).withDensity fun U => ENNReal.ofReal (w.toFun U / ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ))

theorem dens_meas : Measurable fun U => ENNReal.ofReal (w.toFun U / ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ)) :=
  ENNReal.measurable_ofReal.comp (w.meas.div_const _)

theorem integral_wlaw (f : (T → X) → ℂ) : ∫ U, f U ∂(wlaw w) = w.mean f := by
  unfold wlaw Weight.mean
  rw [integral_withDensity_eq_integral_toReal_smul (dens_meas w) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), div_eq_mul_inv,
    ← integral_mul_const]
  congr 1; funext U
  rw [ENNReal.toReal_ofReal (div_nonneg (w.nonneg U) w.pos.le), Complex.real_smul]
  push_cast; ring

theorem prob_wlaw : IsProbabilityMeasure (wlaw w) := by
  constructor
  unfold wlaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (w.integrable_self.div_const _)
    (Eventually.of_forall fun U => div_nonneg (w.nonneg U) w.pos.le), integral_div, div_self w.pos.ne', ENNReal.ofReal_one]

theorem wlaw_pos : ∀ᵐ U ∂(wlaw w), 0 < w.toFun U := by
  unfold wlaw
  rw [ae_withDensity_iff (dens_meas w)]
  refine Eventually.of_forall fun U hU => lt_of_le_of_ne (w.nonneg U) fun h => hU ?_
  rw [← h, zero_div, ENNReal.ofReal_zero]

theorem meanR_wlaw (r : (T → X) → ℝ) : ∫ U, r U ∂(wlaw w) = w.meanR r := by
  unfold Weight.meanR
  rw [← integral_wlaw w, integral_complex_ofReal, Complex.ofReal_re]

/-- If the weight does not see the links of `A`, then a mixed configuration has the same law. -/
theorem mix_law {A : Set T} (blind : ∀ U V : T → X, (∀ e, e ∉ A → U e = V e) → w.toFun U = w.toFun V) :
    ((wlaw w).prod (wlaw w)).map (mix A) = wlaw w := by
  classical
  haveI := prob_wlaw w
  set d := fun U => ENNReal.ofReal (w.toFun U / ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ)) with hd
  have md : Measurable d := dens_meas w
  have dd : ∀ U V : T → X, (∀ e, e ∉ A → U e = V e) → d U = d V := fun U V h => by simp only [hd, blind U V h]
  have pp : (wlaw w).prod (wlaw w) = ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => μ)).withDensity fun q => d q.1 * d q.2 :=
    prod_withDensity md md
  ext B hB
  have fstlaw : ((wlaw w).prod (wlaw w)) (Prod.fst ⁻¹' B) = wlaw w B := by
    rw [← Measure.map_apply measurable_fst hB, ← Measure.fst, Measure.fst_prod]
  rw [Measure.map_apply (measurable_mix A) hB, ← fstlaw, pp, withDensity_apply _ (measurable_mix A hB), withDensity_apply _ (measurable_fst hB),
    ← lintegral_indicator (measurable_mix A hB), ← lintegral_indicator (measurable_fst hB)]
  have mG : Measurable ((Prod.fst ⁻¹' B : Set ((T → X) × (T → X))).indicator fun q => d q.1 * d q.2) :=
    ((md.comp measurable_fst).mul (md.comp measurable_snd)).indicator (measurable_fst hB)
  rw [← (exchange (μ := μ) A).lintegral_comp mG]
  congr 1; funext q
  have a1 : d (mix A q) = d q.1 := dd _ _ fun e he => by simp [mix, he]
  have a2 : d (mix A q.swap) = d q.2 := dd _ _ fun e he => by simp [mix, he]
  by_cases h : mix A q ∈ B
  · rw [Set.indicator_of_mem (show q ∈ mix A ⁻¹' B from h), Set.indicator_of_mem (show (mix A q, mix A q.swap) ∈ Prod.fst ⁻¹' B from h)]
    show d q.1 * d q.2 = d (mix A q) * d (mix A q.swap)
    rw [a1, a2]
  · rw [Set.indicator_of_notMem (show q ∉ mix A ⁻¹' B from h), Set.indicator_of_notMem (show (mix A q, mix A q.swap) ∉ Prod.fst ⁻¹' B from h)]

/-- **`Joins` holds in the model**, off the label links, also for configurations of different classes. -/
theorem joins_class [MeasurableEq X] {cell : T → Q} {F : Finset T} {S : Set X} {lam : ℝ} (hS : MeasurableSet S) (h1 : μ S ≠ 0) (hl : 0 < lam) :
    Joins cell (classWeight μ F hS h1 hl) {e | e ∉ F} ind (Fintype.card Q) (Fintype.card Q + 1) 0 := by
  classical
  set w := classWeight μ F hS h1 hl with hw
  haveI := prob_wlaw w
  set n := Fintype.card Q
  let num : Q ≃ Fin n := Fintype.equivFin Q
  let A : ℕ → Set T := fun j => {e | e ∉ F ∧ (num (cell e)).val < j}
  let Φ : (T → X) × (T → X) → (ℕ → T → X) × (T → X) := fun q => (fun j => mix (A j) q, q.2)
  have mΦ : Measurable Φ := (measurable_pi_lambda _ fun j => measurable_mix (A j)).prodMk measurable_snd
  have blind : ∀ j (U V : T → X), (∀ e, e ∉ A j → U e = V e) → w.toFun U = w.toFun V := fun j U V h =>
    classW_congr fun e he => by rw [h e fun h' => h'.1 he]
  haveI pr := Measure.isProbabilityMeasure_map (μ := (wlaw w).prod (wlaw w)) mΦ.aemeasurable
  have mev : ∀ j, Measurable fun p : (ℕ → T → X) × (T → X) => p.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
  refine ⟨((wlaw w).prod (wlaw w)).map Φ, n, ∅, ⟨pr, mev, MeasurableSet.empty, by simp, ?_, ?_, ?_⟩, fun H j => ?_, ?_⟩
  · have h : ∀ j, ∀ᵐ p ∂(((wlaw w).prod (wlaw w)).map Φ), j < n → Near cell w.toFun (p.1 j) (p.1 (j + 1)) := fun j => by
      by_cases hj : j < n
      swap
      · exact Eventually.of_forall fun p h => absurd h hj
      have : ∀ᵐ p ∂(((wlaw w).prod (wlaw w)).map Φ), Near cell w.toFun (p.1 j) (p.1 (j + 1)) := by
        refine (ae_map_iff mΦ.aemeasurable ((measurable_near w.meas).preimage ((mev j).prodMk (mev (j + 1))))).2 ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (wlaw_pos w)] with q hq
        have pos : ∀ k, 0 < w.toFun (mix (A k) q) := fun k => by
          rwa [blind k (mix (A k) q) q.1 fun e he => by simp [mix, he]]
        refine ⟨pos j, pos (j + 1), num.symm ⟨j, hj⟩, fun e he => ?_⟩
        have ne : (num (cell e)).val ≠ j := fun h => he ((num.symm_apply_eq.2 (Fin.ext h.symm)).symm)
        have : e ∈ A j ↔ e ∈ A (j + 1) := by
          show (e ∉ F ∧ _ < j) ↔ (e ∉ F ∧ _ < j + 1)
          exact and_congr_right fun _ => by omega
        show mix (A j) q e = mix (A (j + 1)) q e
        by_cases h : e ∈ A j
        · simp [mix, h, this.1 h]
        · have h' : e ∉ A (j + 1) := fun h' => h (this.2 h')
          simp [mix, h, h']
      exact this.mono fun p hp _ => hp
    filter_upwards [ae_all_iff.2 h] with p hp _ j hj
    exact hp j hj
  · have b : ∀ U V : T → X, ind U V ≤ 1 := fun U V => by unfold ind; split_ifs <;> norm_num
    refine (integral_mono (Integrable.of_bound (Finset.measurable_sum _ fun j _ => measurable_ind (mev j) (mev (j + 1))).aestronglyMeasurable
      (n : ℝ) (Eventually.of_forall fun p => ?_)) (integrable_const (n : ℝ)) fun p => ?_).trans (by simp)
    · rw [Real.norm_of_nonneg (sum_nonneg fun j _ => charge_ind.nonneg _ _)]
      exact (sum_le_sum fun j _ => b _ _).trans (by simp)
    · exact (sum_le_sum fun j _ => b _ _).trans (by simp)
  · intro r hr
    obtain ⟨H, hH⟩ := hr.bdd
    have ij : ∀ j, Integrable (fun p : (ℕ → T → X) × (T → X) => r (p.1 j)) (((wlaw w).prod (wlaw w)).map Φ) := fun j =>
      Integrable.of_bound (hr.meas.comp (mev j)).aestronglyMeasurable H (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hr.nonneg _)]; exact hH _)
    rw [integral_finsetSum _ fun j _ => ij j]
    have e : ∀ j, ∫ p, r (p.1 j) ∂(((wlaw w).prod (wlaw w)).map Φ) = w.meanR r := fun j => by
      have mr : Measurable fun p : (ℕ → T → X) × (T → X) => r (p.1 j) := hr.meas.comp (mev j)
      rw [integral_map mΦ.aemeasurable mr.aestronglyMeasurable, ← meanR_wlaw w r]
      conv_rhs => rw [← mix_law w (blind j)]
      exact (integral_map (measurable_mix (A j)).aemeasurable hr.meas.aestronglyMeasurable).symm
    rw [sum_congr rfl fun j _ => e j]
    simp
  · have e0 : ∀ q : (T → X) × (T → X), mix (A 0) q = q.1 := fun q => funext fun e => by simp [mix, A]
    have mH : Measurable fun p : (ℕ → T → X) × (T → X) => H (p.1 0) p.2 := j.meas.comp ((mev 0).prodMk measurable_snd)
    rw [integral_map mΦ.aemeasurable mH.aestronglyMeasurable]
    show ∫ q, H (mix (A 0) q) q.2 ∂((wlaw w).prod (wlaw w)) = _
    simp_rw [e0]
    rw [integral_prod_symm _ (Integrable.of_bound j.meas.aestronglyMeasurable 1 (Eventually.of_forall fun q => j.le _ _)), ← integral_wlaw w]
    congr 1; funext V
    exact integral_wlaw w _
  · have mE : MeasurableSet {p : (ℕ → T → X) × (T → X) | ∀ e, e ∉ F → p.1 n e = p.2 e} := by
      have : {p : (ℕ → T → X) × (T → X) | ∀ e, e ∉ F → p.1 n e = p.2 e} = ⋂ e, ⋂ (_ : e ∉ F), {p | p.1 n e = p.2 e} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((measurable_pi_apply e).comp (mev n)) ((measurable_pi_apply e).comp measurable_snd)
    have h : ∀ᵐ p ∂(((wlaw w).prod (wlaw w)).map Φ), ∀ e, e ∉ F → p.1 n e = p.2 e :=
      (ae_map_iff mΦ.aemeasurable mE).2 (Eventually.of_forall fun q e he => by
        show mix (A n) q e = q.2 e
        have : e ∈ A n := ⟨he, (num (cell e)).isLt⟩
        simp [mix, this])
    filter_upwards [h] with p hp _ e he
    exact hp e he

end Join

/-! ## The relative weight of the classes is free -/

section Share
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : Finset T} {S : Set X} {lam : ℝ}

theorem real_inClass (S : Set X) : (Measure.pi fun _ : T => μ).real (inClass F S) = μ.real S ^ #F := by
  classical
  have : (inClass F S : Set (T → X)) = Set.univ.pi fun e => if e ∈ F then S else Set.univ := by
    ext U
    simp only [inClass, Set.mem_setOf_eq, Set.mem_univ_pi]
    exact forall_congr' fun e => by by_cases h : e ∈ F <;> simp [h]
  rw [this, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have : ∀ e, (μ (if e ∈ F then S else Set.univ)).toReal = if e ∈ F then μ.real S else 1 := fun e => by
    by_cases h : e ∈ F <;> simp [h, Measure.real]
  simp_rw [this]
  simp

/-- The probability of the first class. -/
theorem share_class (hS : MeasurableSet S) (h1 : μ S ≠ 0) (hl : 0 < lam) (hF : F.Nonempty) :
    (classWeight μ F hS h1 hl).meanR ((inClass F S).indicator fun _ => 1) =
      lam * μ.real S ^ #F / (lam * μ.real S ^ #F + μ.real Sᶜ ^ #F) := by
  classical
  obtain ⟨d, hd⟩ := hF
  have mA := measurable_inClass (F := F) hS
  have mB := measurable_inClass (F := F) hS.compl
  have i1 : Integrable ((inClass F S).indicator fun _ => lam) (Measure.pi fun _ : T => μ) := (integrable_const _).indicator mA
  have i2 : Integrable ((inClass F Sᶜ).indicator fun _ => (1 : ℝ)) (Measure.pi fun _ : T => μ) := (integrable_const _).indicator mB
  have e : ∀ U : T → X, classW F S lam U = (inClass F S).indicator (fun _ => lam) U + (inClass F Sᶜ).indicator (fun _ => 1) U := fun U => by
    by_cases a : U ∈ inClass F S
    · have b : U ∉ inClass F Sᶜ := fun b => b d hd (a d hd)
      simp [classW, a, b]
    · by_cases b : U ∈ inClass F Sᶜ <;> simp [classW, a, b]
  have e2 : ∀ U : T → X, (inClass F S).indicator (fun _ => (1 : ℝ)) U * classW F S lam U = (inClass F S).indicator (fun _ => lam) U := fun U => by
    by_cases a : U ∈ inClass F S <;> simp [classW, a]
  have I1 : ∫ U, (inClass F S).indicator (fun _ => lam) U ∂(Measure.pi fun _ : T => μ) = lam * μ.real S ^ #F := by
    rw [integral_indicator mA, setIntegral_const, real_inClass, smul_eq_mul, mul_comm]
  have I2 : ∫ U, (inClass F Sᶜ).indicator (fun _ => (1 : ℝ)) U ∂(Measure.pi fun _ : T => μ) = μ.real Sᶜ ^ #F := by
    rw [integral_indicator mB, setIntegral_const, real_inClass, smul_eq_mul, mul_one]
  rw [Weight.meanR_eq]
  show (∫ U, (inClass F S).indicator (fun _ => (1 : ℝ)) U * classW F S lam U ∂_) / (∫ U, classW F S lam U ∂_) = _
  simp_rw [e2, e]
  rw [integral_add i1 i2, I1, I2]

/-- **Every share is possible**, with the same constants in `steps_class` and `joins_class`. So those clauses say nothing about it. -/
theorem any_share (hS : MeasurableSet S) (h1 : μ S ≠ 0) (h2 : μ Sᶜ ≠ 0) (hF : F.Nonempty) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    ∃ (lam : ℝ) (hl : 0 < lam), (classWeight μ F hS h1 hl).meanR ((inClass F S).indicator fun _ => 1) = p := by
  have a : 0 < μ.real S ^ #F := pow_pos (ENNReal.toReal_pos h1 (measure_ne_top _ _)) _
  have b : 0 < μ.real Sᶜ ^ #F := pow_pos (ENNReal.toReal_pos h2 (measure_ne_top _ _)) _
  have q : 0 < 1 - p := by linarith
  refine ⟨p * μ.real Sᶜ ^ #F / ((1 - p) * μ.real S ^ #F), by positivity, ?_⟩
  rw [share_class hS h1 _ hF]
  field_simp
  ring

end Share

/-- The hypotheses can be met: two or more cells, each with one label link and one free link, and each cell is a box. -/
theorem steps_example [MeasurableEq X] [Nontrivial Q] {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S) (h1 : μ S ≠ 0)
    (h2 : μ Sᶜ ≠ 0) {lam : ℝ} (hl : 0 < lam) :
    StepsDown μ (Prod.fst : Q × Bool → Q) (classW {e | e.2 = true} S lam) (fun y : Q => {y}) Set.univ ind 1 1 0 := by
  refine steps_class hS h1 h2 hl (fun y => ?_) fun y => ?_
  · obtain ⟨z, hz⟩ := exists_ne y
    exact ⟨(z, true), by simp, hz⟩
  · have : ({i | y ∈ ({i} : Finset Q)} : Finset Q) = {y} := by ext i; simp [eq_comm]
    rw [this]; simp

end YangMills.OneCell.Control

#print axioms YangMills.OneCell.Control.steps_class
#print axioms YangMills.OneCell.Control.joins_class
#print axioms YangMills.OneCell.Control.any_share
#print axioms YangMills.OneCell.Control.steps_example
