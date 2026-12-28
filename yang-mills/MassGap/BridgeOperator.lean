import MassGap.BridgeOperatorBox
import MassGap.BridgeOperatorClass

/-! # `ClassBridge` from a strip rule and rare bad configurations

**The mass gap is not proved.** This is the third part of `ClassBridge`, for any finite central cover: the operator, the traces and the assembly. Two inputs are hypotheses:

* `StripData.Reads` (topology): outside a set `bad` a configuration is in exactly one flux class, and for each of the four directions the strip rule reads this class;
* `StripData.Rare` (rarity): the weight of `bad` is below every power of the spacing, on all tori with half sides between one unit and half the period.

`classBridge_of_strips` derives `ClassBridge κ C`. All trace formulas are exact. The only error is the weight of `bad`, once for each comparison. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeOp
open MeasureTheory Filter Finset Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect
open YangMills.FluxSeed (Through lineLength)
open YangMills.CoverSeed (wgt wgt_pos classSet classZ famZ spacePart timePart Bridge ClassBridge)
open scoped Topology

/-! ## The planes with and without the time axis -/

section Planes
variable {A : Type} [AddCommGroup A]

theorem through_time : ∀ q : Directions, Through timeAxis q ↔ q.val.2 = timeAxis := by decide

/-- The plane of the time axis and the space axis `i`. -/
def tpl (i : Fin 3) : Directions := ⟨(i.castSucc, timeAxis), Fin.castSucc_lt_last i⟩
/-- The planes `01`, `02`, `12`. -/
def spl3 : Fin 3 → Directions := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

theorem tpl_time : ∀ i, (tpl i).val.2 = timeAxis := fun _ => rfl
theorem tpl_idx : ∀ i, Fin.ofNat 3 (tpl i).val.1.val = i := by decide
theorem tpl_of : ∀ q : Directions, q.val.2 = timeAxis → tpl (Fin.ofNat 3 q.val.1.val) = q := by decide
theorem spl3_space : ∀ i, (spl3 i).val.2 ≠ timeAxis := by decide
theorem spl3_idx : ∀ i, Fin.ofNat 3 ((spl3 i).val.1.val + (spl3 i).val.2.val - 1) = i := by decide
theorem spl3_of : ∀ q : Directions, q.val.2 ≠ timeAxis → spl3 (Fin.ofNat 3 (q.val.1.val + q.val.2.val - 1)) = q := by decide

/-- The magnetic flux `m` in the planes without the time axis. -/
def offm (m : Fin 3 → A) : Off timeAxis → A := fun q => spacePart m q.1

theorem offm_inj {m m' : Fin 3 → A} (h : offm m = offm m') : m = m' := funext fun i => by
  have := congrFun h ⟨spl3 i, fun h' => spl3_space i ((through_time _).1 h')⟩
  simp only [offm, spacePart, if_neg (spl3_space i), spl3_idx] at this
  exact this

theorem offm_surj (v : Off timeAxis → A) : ∃ m, offm m = v := by
  refine ⟨fun i => v ⟨spl3 i, fun h' => spl3_space i ((through_time _).1 h')⟩, funext fun q => ?_⟩
  have hq : q.1.val.2 ≠ timeAxis := fun h => q.2 ((through_time _).2 h)
  simp only [offm, spacePart, if_neg hq]
  exact congrArg v (Subtype.ext (spl3_of q.1 hq))

theorem timePart_inj {e e' : Fin 3 → A} (h : timePart e = timePart e') : e = e' := funext fun i => by
  have := congrFun h (tpl i)
  simp only [timePart, if_pos (tpl_time i), tpl_idx] at this
  exact this

/-- The fluxes with the magnetic part `m`. -/
theorem exists_time_iff (φ : Directions → A) (m : Fin 3 → A) : (∃ e, spacePart m + timePart e = φ) ↔ (fun q : Off timeAxis => φ q.1) = offm m := by
  constructor
  · rintro ⟨e, rfl⟩
    funext q
    have hq : q.1.val.2 ≠ timeAxis := fun h => q.2 ((through_time _).2 h)
    simp [offm, timePart, hq]
  · intro h
    refine ⟨fun i => φ (tpl i), funext fun q => ?_⟩
    by_cases hq : q.val.2 = timeAxis
    · simp only [Pi.add_apply, spacePart, timePart, if_pos hq, zero_add, tpl_of q hq]
    · have := congrFun h ⟨q, fun h' => hq ((through_time _).1 h')⟩
      simp only [Pi.add_apply, timePart, if_neg hq, add_zero]
      exact this.symm

end Planes

/-! ## Integrals against the Boltzmann weight -/

section Weight
variable {g : GaugeGroup} {L : Axis → ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The weight of a set of configurations. For the set of configurations that are not `Good` this is `FluxBridge.badW`. -/
def weightOf (β : ℝ) (X : Set (BoxConfiguration g L)) : ℝ := ∫ U, X.indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ : BoxSite L × Axis => haar)

variable {β : ℝ}

theorem weightOf_nonneg (X : Set (BoxConfiguration g L)) : 0 ≤ weightOf haar β X := integral_nonneg fun U => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U

theorem integrable_mul_exp (hβ : 0 ≤ β) {F : BoxConfiguration g L → ℝ} (mF : Measurable F) {c : ℝ} (hF : ∀ U, |F U| ≤ c) :
    Integrable (fun U => F U * Real.exp (-β * boxEnergy U)) (Measure.pi fun _ : BoxSite L × Axis => haar) :=
  (FluxRare.integrable_weight haar hβ).bdd_mul mF.aestronglyMeasurable (Eventually.of_forall fun U => (Real.norm_eq_abs _).le.trans (hF U))

theorem integrable_ind (hβ : 0 ≤ β) {X : Set (BoxConfiguration g L)} (hX : MeasurableSet X) :
    Integrable (X.indicator fun U => Real.exp (-β * boxEnergy U)) (Measure.pi fun _ : BoxSite L × Axis => haar) := (FluxRare.integrable_weight haar hβ).indicator hX

theorem weightOf_eq (X : Set (BoxConfiguration g L)) : weightOf haar β X = ∫ U, X.indicator (fun _ => 1) U * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar) := by
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases h : U ∈ X <;> simp [h]

/-- Two observables that agree outside `X`. -/
theorem int_close (hβ : 0 ≤ β) {F F' : BoxConfiguration g L → ℝ} (mF : Measurable F) (mF' : Measurable F') {c c' k : ℝ} (hF : ∀ U, |F U| ≤ c) (hF' : ∀ U, |F' U| ≤ c')
    {X : Set (BoxConfiguration g L)} (hX : MeasurableSet X) (h : ∀ U, |F U - F' U| ≤ k * X.indicator (fun _ => 1) U) :
    |∫ U, F U * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar) - ∫ U, F' U * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar)| ≤
      k * weightOf haar β X := by
  rw [← integral_sub (integrable_mul_exp haar hβ mF hF) (integrable_mul_exp haar hβ mF' hF'), weightOf_eq, ← integral_const_mul]
  have i2 : Integrable (fun U => k * (X.indicator (fun _ => 1) U * Real.exp (-β * boxEnergy U))) (Measure.pi fun _ : BoxSite L × Axis => haar) :=
    (integrable_mul_exp haar hβ (measurable_const.indicator hX) (c := 1) fun U => by by_cases h : U ∈ X <;> simp [h]).const_mul k
  refine (Real.norm_eq_abs _).symm.le.trans ((norm_integral_le_of_norm_le i2 (Eventually.of_forall fun U => ?_)))
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h U) (Real.exp_pos _).le

end Weight

/-! ## What the rule reads is measurable -/

section Read
variable {g : GaugeGroup} {L : Axis → ℕ+} {A : Type} [AddCommGroup A] [Fintype A] {a : Axis}

theorem measurable_sliceAt (t : ZMod (L a).val) : Measurable fun U : BoxConfiguration g L => sliceAt a U t :=
  measurable_pi_lambda _ fun _ => (continuous_imageEquiv g).measurable.comp (measurable_pi_apply _)
theorem measurable_linksAt (t : ZMod (L a).val) : Measurable fun U : BoxConfiguration g L => linksAt a U t :=
  measurable_pi_lambda _ fun _ => (continuous_imageEquiv g).measurable.comp (measurable_pi_apply _)
theorem measurable_stepAt (t : ZMod (L a).val) : Measurable fun U : BoxConfiguration g L => stepAt a U t :=
  (measurable_sliceAt t).prodMk ((measurable_linksAt t).prodMk (measurable_sliceAt (t + 1)))

theorem measurableSet_mag (R : StripRule A (toUGroup g) (Sd L a) a) (v : Off a → A) : MeasurableSet {U : BoxConfiguration g L | ∀ t, R.mag (sliceAt a U t) = v} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun t => measurable_sliceAt t (R.mag_meas v)

theorem measurableSet_splits (R : StripRule A (toUGroup g) (Sd L a) a) (φ : Directions → A) : MeasurableSet {U : BoxConfiguration g L | Splits R U φ} := by
  have h1 := measurableSet_mag R fun p => φ p.1
  have h2 : MeasurableSet {U : BoxConfiguration g L | ∑ t, R.ele (stepAt a U t) = fun p => φ p.1} := by
    have f : ∀ e : ZMod (L a).val → Thr a → A, MeasurableSet {U : BoxConfiguration g L | (fun t => R.ele (stepAt a U t)) = e} := fun e => by
      have : {U : BoxConfiguration g L | (fun t => R.ele (stepAt a U t)) = e} = ⋂ t, {U | R.ele (stepAt a U t) = e t} := by ext U; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun t => measurable_stepAt t (R.ele_meas (e t))
    have := measurable_of_fibres f fun e => (∑ t, e t = fun p : Thr a => φ p.1 : Prop)
    exact measurableSet_setOf.2 this
  exact h1.inter h2

theorem Splits.unique {R : StripRule A (toUGroup g) (Sd L a) a} {U : BoxConfiguration g L} {φ φ' : Directions → A} (h : Splits R U φ) (h' : Splits R U φ') : φ' = φ := by
  funext p
  by_cases hp : Through a p
  · exact congrFun (h'.2.symm.trans h.2) ⟨p, hp⟩
  · exact congrFun ((h'.1 0).symm.trans (h.1 0)) ⟨p, hp⟩

end Read

/-! ## The hypotheses -/

section Main
variable {g : GaugeGroup} (κ : YangMills.FiniteCover g) (C : WilsonFamily g)

/-- The torus with the half sides `s`, as in `famZ`. -/
abbrev sidesOf (s : Axis → ℕ) : Axis → ℕ+ := fun i => Nat.toPNat' (2 * s i)

/-- Half sides between one unit and half the period. -/
def InRange (N p : ℕ) (s : Axis → ℕ) : Prop := ∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N

/-- A strip rule for each spacing, period, direction and shape of the slices, and the bad configurations of each torus. The rule may not depend on the number of steps. -/
structure StripData where
  rule : ∀ (_N _p : ℕ) (a : Axis) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)], StripRule κ.Z (toUGroup g) S a
  bad : ∀ (_N _p : ℕ) (L : Axis → ℕ+), Set (BoxConfiguration g L)
  bad_meas : ∀ N p L, MeasurableSet (bad N p L)

variable {κ C}

/-- **Input 1, topology.** A configuration that is not bad is in exactly one flux class, and the rule reads this class in each of the four directions. -/
def StripData.Reads (Y : StripData κ) (C : WilsonFamily g) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s : Axis → ℕ, InRange C N p s → ∀ U : BoxConfiguration g (sidesOf s), U ∉ Y.bad N p (sidesOf s) →
    ∃ φ : Directions → κ.Z, (∀ φ', U ∈ classSet κ (lineLength C N) φ' ↔ φ' = φ) ∧ ∀ a, Splits (Y.rule N p a (Sd (sidesOf s) a)) U φ

/-- **Input 2, rarity.** The form of `FluxRare.good_rare`. -/
def StripData.Rare (Y : StripData κ) (C : WilsonFamily g) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ (K : ℕ) (η : ℝ), 0 < η → ∀ᶠ N : ℕ in atTop, ∀ s : Axis → ℕ, InRange C N p s →
    weightOf C.haar (C.beta N p) (Y.bad N p (sidesOf s)) * ((C.denominator N : ℕ) : ℝ) ^ K ≤ η * partitionFunction g C.haar (C.beta N p) (sidesOf s)

/-- The configurations whose slices all have the same magnetic flux. -/
def StripData.same (Y : StripData κ) (C : WilsonFamily g) (N p : ℕ) : Set (Configuration g (side C N p)) :=
  {U | ∃ v, ∀ t, (Y.rule N p timeAxis (Sl (side C N p))).mag (YangMills.Ultra.slice t U) = v}

theorem StripData.same_meas (Y : StripData κ) (N p : ℕ) : MeasurableSet (Y.same C N p) := by
  have : Y.same C N p = ⋃ v, ⋂ t, YangMills.Ultra.slice t ⁻¹' {x | (Y.rule N p timeAxis (Sl (side C N p))).mag x = v} := by ext U; simp [StripData.same]
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iInter fun t => measurable_slice t ((Y.rule N p timeAxis _).mag_meas v)

/-! ## One torus -/

section One
variable {L : Axis → ℕ+} {β : ℝ} {r : ℕ} {X : Set (BoxConfiguration g L)}

/-- The rule and the classes agree up to the weight of the bad configurations. -/
theorem class_sub_read (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (hβ : 0 ≤ β) (hX : MeasurableSet X) {a : Axis} (R : StripRule κ.Z (toUGroup g) (Sd L a) a)
    (h : ∀ U ∉ X, ∃ φ : Directions → κ.Z, (∀ φ', U ∈ classSet κ r φ' ↔ φ' = φ) ∧ Splits R U φ) (φ : Directions → κ.Z) :
    |classZ κ haar β r φ L - readZ haar β R φ| ≤ weightOf haar β X := by
  classical
  have e := weightOf_eq haar (β := β) (classSet (L := L) κ r φ)
  rw [show classZ κ haar β r φ L = weightOf haar β (classSet (L := L) κ r φ) from rfl, e, ← one_mul (weightOf haar β X)]
  have mS := measurableSet_splits R φ
  refine int_close haar hβ (measurable_const.indicator (measurableSet_classSet κ r φ)) (Measurable.ite mS measurable_const measurable_const) (c := 1) (c' := 1)
    (fun U => by by_cases h : U ∈ classSet κ r φ <;> simp [h]) (fun U => by split_ifs <;> simp) hX fun U => ?_
  by_cases hU : U ∈ X
  · rw [Set.indicator_of_mem hU]
    by_cases h1 : U ∈ classSet κ r φ <;> by_cases h2 : Splits R U φ <;> simp [h1, h2]
  · rw [Set.indicator_of_notMem hU]
    obtain ⟨ψ, h1, h2⟩ := h U hU
    have : U ∈ classSet κ r φ ↔ Splits R U φ := (h1 φ).trans ⟨fun e => e ▸ h2, fun h' => h2.unique h'⟩
    by_cases h3 : Splits R U φ
    · simp [this.2 h3, h3]
    · rw [Set.indicator_of_notMem fun h' => h3 (this.1 h'), if_neg h3]; simp

/-- The classes cover everything but the bad configurations. -/
theorem cover_le (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (hβ : 0 ≤ β) (hX : MeasurableSet X) (h : ∀ U ∉ X, ∃ φ : Directions → κ.Z, U ∈ classSet κ r φ) :
    partitionFunction g haar β L ≤ ∑ φ, classZ κ haar β r φ L + weightOf haar β X := by
  have i1 : ∀ φ ∈ (univ : Finset (Directions → κ.Z)), Integrable ((classSet (L := L) κ r φ).indicator fun U => Real.exp (-β * boxEnergy U)) (Measure.pi fun _ : BoxSite L × Axis => haar) :=
    fun φ _ => integrable_ind haar hβ (measurableSet_classSet κ r φ)
  unfold partitionFunction classZ weightOf
  rw [← integral_finsetSum _ i1, ← integral_add (integrable_finsetSum _ i1) (integrable_ind haar hβ hX)]
  refine integral_mono (FluxRare.integrable_weight haar hβ) ((integrable_finsetSum _ i1).add (integrable_ind haar hβ hX)) fun U => ?_
  have pos : ∀ φ ∈ (univ : Finset (Directions → κ.Z)), 0 ≤ (classSet (L := L) κ r φ).indicator (fun U => Real.exp (-β * boxEnergy U)) U :=
    fun φ _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U
  show Real.exp (-β * boxEnergy U) ≤ ∑ φ, (classSet (L := L) κ r φ).indicator (fun U => Real.exp (-β * boxEnergy U)) U + X.indicator (fun U => Real.exp (-β * boxEnergy U)) U
  by_cases hU : U ∈ X
  · rw [Set.indicator_of_mem hU]; exact le_add_of_nonneg_left (sum_nonneg pos)
  · obtain ⟨φ, hφ⟩ := h U hU
    rw [Set.indicator_of_notMem hU, add_zero]
    have := single_le_sum pos (mem_univ φ)
    rwa [Set.indicator_of_mem hφ] at this

open Classical in
/-- **The block clause on one torus.** The weight of the configurations with magnetic flux `m` in all slices is the sum of the classes over the electric fluxes. -/
theorem electric_sum (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (hβ : 0 ≤ β) (hX : MeasurableSet X) (R : StripRule κ.Z (toUGroup g) (Sd L timeAxis) timeAxis)
    (h : ∀ U ∉ X, ∃ φ : Directions → κ.Z, (∀ φ', U ∈ classSet κ r φ' ↔ φ' = φ) ∧ Splits R U φ) (m : Fin 3 → κ.Z) :
    |∫ U, (if ∀ t, R.mag (sliceAt timeAxis U t) = offm m then 1 else 0) * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar) -
      ∑ e : Fin 3 → κ.Z, classZ κ haar β r (spacePart m + timePart e) L| ≤ wgt κ.Z * weightOf haar β X := by
  have card : ((Fintype.card (Fin 3 → κ.Z) : ℕ) : ℝ) = wgt κ.Z := by simp [wgt]
  have w1 : 1 ≤ wgt κ.Z := by rw [← card]; exact_mod_cast Fintype.card_pos
  have mc : ∀ φ, Measurable ((classSet (L := L) κ r φ).indicator fun _ => (1 : ℝ)) := fun φ => measurable_const.indicator (measurableSet_classSet κ r φ)
  have c01 : ∀ φ U, 0 ≤ (classSet (L := L) κ r φ).indicator (fun _ => (1 : ℝ)) U ∧ (classSet (L := L) κ r φ).indicator (fun _ => (1 : ℝ)) U ≤ 1 := fun φ U => by
    by_cases h : U ∈ classSet κ r φ <;> simp [h]
  have s0 : ∀ U : BoxConfiguration g L, 0 ≤ ∑ e : Fin 3 → κ.Z, (classSet (L := L) κ r (spacePart m + timePart e)).indicator (fun _ => (1 : ℝ)) U := fun U => sum_nonneg fun e _ => (c01 _ U).1
  have s1 : ∀ U : BoxConfiguration g L, ∑ e : Fin 3 → κ.Z, (classSet (L := L) κ r (spacePart m + timePart e)).indicator (fun _ => (1 : ℝ)) U ≤ wgt κ.Z := fun U => by
    refine (sum_le_sum fun e _ => (c01 (spacePart m + timePart e) U).2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card]
  have eS : ∑ e : Fin 3 → κ.Z, classZ κ haar β r (spacePart m + timePart e) L =
      ∫ U, (∑ e : Fin 3 → κ.Z, (classSet (L := L) κ r (spacePart m + timePart e)).indicator (fun _ => (1 : ℝ)) U) * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar) := by
    simp_rw [sum_mul]
    rw [integral_finsetSum _ fun e _ => integrable_mul_exp haar hβ (mc _) (c := 1) fun U => abs_le.2 ⟨by linarith [(c01 (spacePart m + timePart e) U).1], (c01 _ U).2⟩]
    exact sum_congr rfl fun e _ => weightOf_eq haar _
  rw [eS]
  refine int_close haar hβ (Measurable.ite (measurableSet_mag R (offm m)) measurable_const measurable_const) (Finset.measurable_sum _ fun e _ => mc _) (c := 1) (c' := wgt κ.Z)
    (fun U => by split_ifs <;> simp) (fun U => abs_le.2 ⟨by linarith [s0 U], s1 U⟩) hX fun U => ?_
  by_cases hU : U ∈ X
  · rw [Set.indicator_of_mem hU, mul_one, abs_le]
    have := s0 U; have := s1 U
    split_ifs <;> constructor <;> linarith
  · rw [Set.indicator_of_notMem hU, mul_zero]
    obtain ⟨φ, h1, h2⟩ := h U hU
    have iff1 : (∀ t, R.mag (sliceAt timeAxis U t) = offm m) ↔ ∃ e, spacePart m + timePart e = φ := by
      rw [exists_time_iff]
      exact ⟨fun h => (h2.1 0).symm.trans (h 0), fun h t => (h2.1 t).trans h⟩
    have ind : ∀ e : Fin 3 → κ.Z, (classSet (L := L) κ r (spacePart m + timePart e)).indicator (fun _ => (1 : ℝ)) U = if spacePart m + timePart e = φ then 1 else 0 := fun e => by
      by_cases h : spacePart m + timePart e = φ
      · rw [if_pos h, Set.indicator_of_mem ((h1 _).2 h)]
      · rw [if_neg h, Set.indicator_of_notMem fun h' => h ((h1 _).1 h')]
    simp_rw [ind]
    by_cases h3 : ∃ e, spacePart m + timePart e = φ
    · obtain ⟨e, he⟩ := h3
      rw [if_pos (iff1.2 ⟨e, he⟩), sum_eq_single e (fun e' _ hne => if_neg fun h' => hne (timePart_inj (add_left_cancel (h'.trans he.symm)))) fun h' => absurd (mem_univ e) h', if_pos he]
      simp
    · rw [if_neg fun h' => h3 (iff1.1 h'), sum_eq_zero fun e _ => if_neg fun h' => h3 ⟨e, h'⟩]
      simp

end One

/-- The trace of a power of the block, for slices of any shape `S`. -/
theorem hasSum_block_any (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {A : Type} [AddCommGroup A] [Fintype A] {β : ℝ} (hβ : 0 ≤ β) {a : Axis}
    (R : ∀ (S : Fin 3 → ℕ) [∀ k, NeZero (S k)], StripRule A (toUGroup g) S a) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (v : Off a → A) {ι : Type}
    (b : HilbertBasis ι ℂ (SliceHilbertG (toUGroup g) S)) {μ : ι → ℝ} (hb : ∀ i, block (G := toUGroup g) hβ ((R S).mag_meas v) (b i) = (μ i : ℂ) • b i)
    (L : Axis → ℕ+) (hL : Sd L a = S) (h2 : 2 ≤ (L a).val) : open Classical in
    HasSum (fun i => μ i ^ (L a).val)
      (∫ U, (if ∀ t, (R (Sd L a)).mag (sliceAt a U t) = v then 1 else 0) * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar)) := by
  subst hL
  convert hasSum_block_box haar hβ h2 ((R (Sd L a)).mag_meas v) b hb using 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  by_cases h : ∀ t, (R (Sd L a)).mag (sliceAt a U t) = v
  · rw [if_pos h, if_pos (show ∀ t, sliceAt a U t ∈ {x | (R (Sd L a)).mag x = v} from h)]
  · rw [if_neg h, if_neg (show ¬ ∀ t, sliceAt a U t ∈ {x | (R (Sd L a)).mag x = v} from h)]

/-! ## The assembly -/

theorem pos_beta (reg : WilsonRegularity C) (p : ℕ) : ∀ᶠ N : ℕ in atTop, 0 ≤ C.beta N p := by
  obtain ⟨M, hM⟩ := FluxRare.rare_lines reg one_pos 1 0
  filter_upwards [hM p] with N hN; linarith [hN.1]

theorem sd_update (s : Axis → ℕ) (a : Axis) (t : ℕ) : Sd (sidesOf (update s a t)) a = Sd (sidesOf s) a := funext fun k => by
  simp only [Sd, sidesOf, update_of_ne (Fin.succAbove_ne a k)]

theorem side_update (s : Axis → ℕ) (a : Axis) {t : ℕ} (ht : 1 ≤ t) : (sidesOf (update s a t) a).val = 2 * t := by
  show ((Nat.toPNat' (2 * update s a t a) : ℕ+) : ℕ) = _
  rw [update_self, Nat.toPNat'_coe, if_pos (by omega)]

theorem half_side (even : ∀ p, 2 ∣ (C.period p : ℕ)) (N p : ℕ) : Nat.toPNat' (2 * ((C.period p : ℕ) / 2 * C.denominator N)) = side C N p := by
  apply PNat.coe_injective
  obtain ⟨m, hm⟩ := even p
  have e : 2 * ((C.period p : ℕ) / 2 * C.denominator N) = (C.period p : ℕ) * C.denominator N := by rw [hm, Nat.mul_div_cancel_left _ two_pos]; ring
  have e2 : ((side C N p : ℕ+) : ℕ) = (C.period p : ℕ) * C.denominator N := PNat.mul_coe _ _
  rw [e, e2, Nat.toPNat'_coe, if_pos (Nat.mul_pos (C.period p).pos (C.denominator N).pos)]

theorem half_pos' (even : ∀ p, 2 ∣ (C.period p : ℕ)) (N p : ℕ) : (C.denominator N : ℕ) ≤ (C.period p : ℕ) / 2 * C.denominator N := by
  obtain ⟨m, hm⟩ := even p
  have := (C.period p).pos
  rw [hm, Nat.mul_div_cancel_left _ two_pos]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- **`PowerRare` for the configurations with one magnetic flux**: on the cube it follows from the two inputs. -/
theorem StripData.power (Y : StripData κ) (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) (reads : Y.Reads C) (rare : Y.Rare C) : PowerRare C (Y.same C) := by
  haveI := C.probability; haveI := C.invariantHaar
  filter_upwards [reads, rare] with p reads rare k
  have o0 : ∀ N, 0 ≤ offCore C N p (Y.same C N p) := fun N => by rw [offCore_eq C N p (Y.same_meas N p)]; exact measureReal_nonneg
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨N₀, ev⟩ := ((reads.and (rare k (η / 2) (by positivity))).and (pos_beta reg p)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2⟩, hβ⟩ := ev N hN.le
  have rg : InRange C N p fun _ => (C.period p : ℕ) / 2 * C.denominator N := fun _ => ⟨half_pos' even N p, le_rfl⟩
  have cube : sidesOf (fun _ : Axis => (C.period p : ℕ) / 2 * C.denominator N) = fun _ => side C N p := funext fun _ => half_side even N p
  have b := h2 _ rg
  have good : ∀ L, sidesOf (fun _ : Axis => (C.period p : ℕ) / 2 * C.denominator N) = L → ∀ U ∉ Y.bad N p L, ∃ φ : Directions → κ.Z, ∀ a, Splits (Y.rule N p a (Sd L a)) U φ := by
    rintro _ rfl U hU
    obtain ⟨φ, -, h⟩ := h1 _ rg U hU; exact ⟨φ, h⟩
  replace good := good _ cube
  have mX := Y.bad_meas N p fun _ => side C N p
  rw [cube] at b
  have Z := FluxRare.partition_pos' C.haar hβ fun _ => side C N p
  haveI := FluxRare.isProbability_boxLaw C.haar hβ fun _ => side C N p
  rw [show weightOf C.haar (C.beta N p) (Y.bad N p fun _ => side C N p) = _ from FluxRare.weight_eq C.haar hβ mX] at b
  have le : offCore C N p (Y.same C N p) ≤ (FluxRare.boxLaw C.haar (C.beta N p) fun _ => side C N p).real (Y.bad N p fun _ => side C N p) := by
    rw [offCore_eq C N p (Y.same_meas N p), ← FluxRare.boxLaw_const]
    refine measureReal_mono (fun U hU => ?_) (measure_ne_top _ _)
    by_contra hn
    obtain ⟨φ, h3⟩ := good U hn
    refine hU ⟨fun q => φ q.1, fun t => ?_⟩
    have := (h3 timeAxis).1 t
    have e : sliceAt (L := fun _ => side C N p) timeAxis U t = YangMills.Ultra.slice t U := funext fun e => by
      show imageEquiv g (U (pt timeAxis t e.1, timeAxis.succAbove e.2)) = imageEquiv g (U (at' (side C N p) t e.1, e.2.castSucc))
      have a1 : pt (L := fun _ => side C N p) timeAxis t e.1 = at' (side C N p) t e.1 := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · fin_cases j <;> rfl
      rw [a1, Fin.succAbove_last]
    rw [e] at this
    exact this
  have main : ((C.denominator N : ℕ) : ℝ) ^ k * offCore C N p (Y.same C N p) ≤ η / 2 := by
    refine le_of_mul_le_mul_right ?_ Z
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le Z.le) (by positivity : 0 ≤ ((C.denominator N : ℕ) : ℝ) ^ k)).trans b)
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (o0 N))]
  linarith

/-- The blocks of the magnetic fluxes miss only the configurations outside `same`. -/
theorem uncovered (Y : StripData κ) {N p : ℕ} (hβ : 0 ≤ C.beta N p) : haveI := C.probability
    1 - ∑ m : Fin 3 → κ.Z, mass C.haar (C.beta N p) {x | (Y.rule N p timeAxis (Sl (side C N p))).mag x = offm m} ≤ offCore C N p (Y.same C N p) := by
  haveI := C.probability; haveI := C.invariantHaar
  let B : (Fin 3 → κ.Z) → Set (SConfigG (toUGroup g) (Sl (side C N p))) := fun m => {x | (Y.rule N p timeAxis (Sl (side C N p))).mag x = offm m}
  have hB : ∀ m, MeasurableSet (B m) := fun m => (Y.rule N p timeAxis _).mag_meas _
  haveI : IsProbabilityMeasure (wilsonLaw g (side C N p) (C.beta N p) C.haar) := FluxRare.isProbability_boxLaw C.haar hβ fun _ => side C N p
  have dis : Pairwise fun m m' => Disjoint (B m) (B m') := fun m m' h => Set.disjoint_left.2 fun x h1 h2 => h (offm_inj ((show _ = offm m from h1).symm.trans h2))
  have e : ∑ m, mass C.haar (C.beta N p) (B m) = (wilsonLaw g (side C N p) (C.beta N p) C.haar).real (⋃ m, allIn (B m)) := by
    have := measureReal_biUnion_finset (μ := wilsonLaw g (side C N p) (C.beta N p) C.haar) (s := (univ : Finset (Fin 3 → κ.Z))) (f := fun m => allIn (B m))
      (fun m _ m' _ h => allIn_disjoint dis h) fun m _ => measurableSet_allIn (hB m)
    simp only [mem_univ, Set.iUnion_true] at this
    exact this.symm
  have sub : Y.same C N p ⊆ ⋃ m, allIn (B m) := fun U ⟨v, hv⟩ => by
    obtain ⟨m, rfl⟩ := offm_surj v
    exact Set.mem_iUnion.2 ⟨m, hv⟩
  show 1 - ∑ m, mass C.haar (C.beta N p) (B m) ≤ _
  rw [e, offCore_eq C N p (Y.same_meas N p), probReal_compl_eq_one_sub (Y.same_meas N p)]
  linarith [measureReal_mono (μ := wilsonLaw g (side C N p) (C.beta N p) C.haar) sub]

set_option maxHeartbeats 1000000 in
/-- **`ClassBridge` from the topology of the strips and the rarity of the bad configurations**, for every finite central cover. -/
theorem classBridge_of_strips (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) (Y : StripData κ) (reads : Y.Reads C) (rare : Y.Rare C) : ClassBridge κ C := by
  haveI := C.probability; haveI := C.invariantHaar
  refine ⟨Y.same C, fun N p => Y.same_meas N p, Y.power reg even reads rare, ?_⟩
  have hden : Tendsto (fun N => (C.denominator N : ℕ)) atTop atTop := C.denominatorStrict.tendsto_atTop
  filter_upwards [reads, rare] with p reads rare η hη
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Fintype.card κ.Z : ℝ) ^ 6 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact pow_pos (by exact_mod_cast Fintype.card_pos) 6
  obtain ⟨η₁, h1, h1a, h1b⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ 2 * q * η₁ ≤ η / 2 ∧ (6 * q + 1) * η₁ ≤ 1 / 2 := by
    refine ⟨min (η / (4 * q)) (1 / (2 * (6 * q + 1))), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (min_le_left (η / (4 * q)) (1 / (2 * (6 * q + 1)))) (by positivity : 0 ≤ 2 * q)
      refine this.trans (le_of_eq ?_); field_simp; ring
    · have := mul_le_mul_of_nonneg_left (min_le_right (η / (4 * q)) (1 / (2 * (6 * q + 1)))) (by positivity : 0 ≤ 6 * q + 1)
      refine this.trans (le_of_eq ?_); field_simp
  filter_upwards [reads, rare 2 η₁ h1, pos_beta reg p, hden.eventually_ge_atTop 2] with N reads rare hβ D2
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (C.denominator N : ℕ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = (C.period p : ℕ) / 2 * C.denominator N := ⟨_, rfl⟩
  have D0 : (0 : ℝ) < (D : ℝ) ^ 2 := by rw [hD]; positivity
  have D1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D))
  have rgI : ∀ s : Axis → ℕ, (∀ i, D ≤ s i ∧ s i ≤ H) → InRange C N p s := fun s hs => by rw [hD, hH] at hs; exact hs
  let W : (Axis → ℕ) → ℝ := fun s => weightOf C.haar (C.beta N p) (Y.bad N p (sidesOf s))
  let T : (Axis → ℕ) → ℝ := fun s => partitionFunction g C.haar (C.beta N p) (sidesOf s)
  have mX := fun s : Axis → ℕ => Y.bad_meas N p (sidesOf s)
  have good : ∀ s : Axis → ℕ, (∀ i, D ≤ s i ∧ s i ≤ H) → ∀ (a : Axis), ∀ U ∉ Y.bad N p (sidesOf s), ∃ φ : Directions → κ.Z, (∀ φ', U ∈ classSet κ (lineLength C N) φ' ↔ φ' = φ) ∧
      Splits (Y.rule N p a (Sd (sidesOf s) a)) U φ := fun s hs a U hU => by
    obtain ⟨φ, h1, h2⟩ := reads s (rgI s hs) U hU; exact ⟨φ, h1, h2 a⟩
  have rg : ∀ (s : Axis → ℕ) (a : Axis) (t : ℕ), (∀ i, D ≤ s i ∧ s i ≤ H) → D ≤ t → t ≤ H → ∀ i, D ≤ update s a t i ∧ update s a t i ≤ H := fun s a t hs t1 t2 i => by
    by_cases h : i = a
    · subst h; simpa using ⟨t1, t2⟩
    · rw [update_of_ne h]; exact hs i
  have w0 := wgt_pos (A := κ.Z)
  obtain ⟨tw, wle⟩ := FluxRare.twisted_of_abs_char (Z := famZ κ C N p) (W := W) (T := T) (lo := D) (hi := H) (δ := η₁ / (D : ℝ) ^ 2) (by omega)
    (fun φ s => CoverSeed.classZ_nonneg κ C.haar (C.beta N p) _ φ _) (fun s _ => FluxRare.partition_pos' C.haar hβ _)
    (fun s hs => cover_le C.haar hβ (mX s) fun U hU => by obtain ⟨φ, h1, -⟩ := good s hs 0 U hU; exact ⟨φ, (h1 φ).2 rfl⟩)
    (fun s hs => by
      have := rare s (rgI s hs)
      rw [← hD] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ D0]; exact this)
    (by positivity) (by rw [← hq]; exact (mul_le_mul_of_nonneg_left (div_le_self h1.le D1) (by positivity)).trans h1b)
    (fun τ s => classZ_perm κ C.haar (C.beta N p) _ (sidesOf s) τ)
    (fun a φ s hφ hs => by
      obtain ⟨ι, μ, χ, m0, sm, F⟩ := exists_box_family C.haar hβ (Y.rule N p a) (Sd (sidesOf s) a) hφ
      refine ⟨ι, μ, χ, m0, fun t ht => sm t (by omega), fun k hk t t1 t2 => ?_⟩
      have h1 := F (sidesOf (update s a t)) (sd_update s a t) t (by omega) (side_update s a (by omega)) k hk
      rw [h1.tsum_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos w0]
      exact mul_le_mul_of_nonneg_left (class_sub_read C.haar hβ (mX _) _ (good _ (rg s a t hs t1 t2) a) (φ + k)) w0.le)
    (e := η / (2 * (D : ℝ) ^ 2)) (by positivity)
  rw [← hq] at tw wle
  refine ⟨2 * q * (η₁ / (D : ℝ) ^ 2) + η / (2 * (D : ℝ) ^ 2), by positivity, ?_, by rw [← hH, ← hD]; exact tw,
    fun m => {x | (Y.rule N p timeAxis (Sl (side C N p))).mag x = offm m}, fun m => (Y.rule N p timeAxis _).mag_meas _,
    fun m m' h => Set.disjoint_left.2 fun x h1 h2 => h (offm_inj ((show _ = offm m from h1).symm.trans h2)), uncovered Y hβ, fun hβ' m ι b μ hb => ⟨fun t ht => ?_, fun t t1 t2 => ?_⟩⟩
  · rw [← hD]
    have : (2 * q * (η₁ / (D : ℝ) ^ 2) + η / (2 * (D : ℝ) ^ 2)) * (D : ℝ) ^ 2 = 2 * q * η₁ + η / 2 := by
      have : (D : ℝ) ≠ 0 := by rintro h; rw [h] at D0; norm_num at D0
      field_simp
    rw [this]; linarith
  · have S1 : Sd (slab (Nat.toPNat' t) (side C N p)) timeAxis = Sl (side C N p) := funext fun k => by
      simp only [Sd, slab, Sl, if_neg (Fin.succAbove_ne timeAxis k)]
    have S2 : (slab (Nat.toPNat' t) (side C N p) timeAxis).val = t := by
      show ((if timeAxis = timeAxis then Nat.toPNat' t else side C N p : ℕ+) : ℕ) = t
      rw [if_pos rfl, Nat.toPNat'_coe, if_pos (by omega)]
    have := hasSum_block_any C.haar hβ (Y.rule N p timeAxis) (Sl (side C N p)) (offm m) b hb _ S1 (by omega)
    exact this.summable.congr fun i => by rw [S2]
  · rw [← hD] at t1
    rw [← hH] at t2 ⊢
    have hs : ∀ i, D ≤ update (fun _ : Axis => H) timeAxis t i ∧ update (fun _ : Axis => H) timeAxis t i ≤ H :=
      rg _ _ _ (fun _ => ⟨by rw [hD, hH]; exact half_pos' even N p, le_rfl⟩) t1 t2
    have S1 : Sd (sidesOf (update (fun _ : Axis => H) timeAxis t)) timeAxis = Sl (side C N p) := by
      rw [sd_update]; funext k
      show ((Nat.toPNat' (2 * H) : ℕ+) : ℕ) = _
      rw [hH, half_side even N p]
    have S2 := side_update (fun _ : Axis => H) timeAxis (show 1 ≤ t by omega)
    have h := hasSum_block_any C.haar hβ (Y.rule N p timeAxis) (Sl (side C N p)) (offm m) b hb _ S1 (by omega)
    rw [show (∑' i, μ i ^ (2 * t)) = _ from (tsum_congr fun i => by rw [S2]).trans h.tsum_eq]
    refine (electric_sum C.haar hβ (mX _) _ (good _ hs timeAxis) m).trans ?_
    have a1 := mul_le_mul_of_nonneg_left (wle _ hs) w0.le
    have z0 := (tw.pos _ hs).le
    refine a1.trans ?_
    have : 0 ≤ η / (2 * (D : ℝ) ^ 2) * (wgt κ.Z * famZ κ C N p 0 (update (fun _ => H) timeAxis t)) := by positivity
    linarith

end Main
end YangMills.BridgeOp

#print axioms YangMills.BridgeOp.StripData.power
#print axioms YangMills.BridgeOp.classBridge_of_strips
