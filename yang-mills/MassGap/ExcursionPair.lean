import MassGap.LocalBoxInfluence

/-! # Two boundary conditions in one block

* `dis`: the indicator that two configurations differ in a cell;
* `Coupling`: a joint law of the heat baths of one block with two boundary conditions;
* `Split.coupling_of_base`: couplings of the conditional laws give a `Coupling`. In particular there is always one
  (`coupling_indep`), and one without new differences if the boundaries agree (`coupling_diag`);
* `Coupling.sub_le`: what a coupling says about the heat baths of a function. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped ComplexConjugate ENNReal

variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]

/-- `1` if the configurations differ in the cell `z`, else `0`. -/
def dis (cell : T → Q) (z : Q) (U V : T → X) : ℝ :=
  open Classical in if ∃ e, cell e = z ∧ U e ≠ V e then 1 else 0

section Dis
variable {cell : T → Q} {z : Q} {U V : T → X}

theorem dis_nonneg : 0 ≤ dis cell z U V := by unfold dis; split_ifs <;> norm_num
theorem dis_le_one : dis cell z U V ≤ 1 := by unfold dis; split_ifs <;> norm_num

theorem dis_eq_one {e : T} (h : U e ≠ V e) : dis cell (cell e) U V = 1 := if_pos ⟨e, rfl, h⟩

theorem dis_eq_zero (h : ∀ e, cell e = z → U e = V e) : dis cell z U V = 0 :=
  if_neg fun ⟨e, he, h'⟩ => h' (h e he)

theorem eq_of_dis (h : dis cell z U V = 0) (e : T) (he : cell e = z) : U e = V e := by
  by_contra h'
  rw [← he, dis_eq_one h'] at h
  exact one_ne_zero h

theorem dis_congr {U' V' : T → X} (h1 : ∀ e, cell e = z → U e = U' e) (h2 : ∀ e, cell e = z → V e = V' e) :
    dis cell z U V = dis cell z U' V' := by
  unfold dis
  congr 1
  exact propext (exists_congr fun e => and_congr_right fun he => by rw [h1 e he, h2 e he])

theorem measurable_dis [MeasurableEq X] : Measurable fun q : (T → X) × (T → X) => dis cell z q.1 q.2 := by
  classical
  unfold dis
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {q : (T → X) × (T → X) | ∃ e, cell e = z ∧ q.1 e ≠ q.2 e} =
      ⋃ e, ⋃ (_ : cell e = z), {q | q.1 e = q.2 e}ᶜ := by ext; simp
  rw [this]
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ => (measurableSet_eq_fun
    ((measurable_pi_apply e).comp measurable_fst) ((measurable_pi_apply e).comp measurable_snd)).compl

end Dis

/-- A joint law of the two heat baths of the block `D` with boundary conditions `U` and `V`. The last four clauses
follow from the first ones; they are listed for convenience. -/
structure Coupling (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (D : Finset Q) (U V : T → X)
    (γ : Measure ((T → X) × (T → X))) : Prop where
  prob : IsProbabilityMeasure γ
  left : ∀ f ∈ bounded T X, ∫ q, f q.1 ∂γ = heat μ cell w D f U
  right : ∀ f ∈ bounded T X, ∫ q, f q.2 ∂γ = heat μ cell w D f V
  left_out : ∀ᵐ q ∂γ, ∀ e, cell e ∉ D → q.1 e = U e
  right_out : ∀ᵐ q ∂γ, ∀ e, cell e ∉ D → q.2 e = V e
  left_pos : ∀ᵐ q ∂γ, 0 < w q.1
  right_pos : ∀ᵐ q ∂γ, 0 < w q.2

/-! ## Couplings from the conditional laws -/

section Base
variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q}

variable (μ) in
/-- The law of the fresh links in the block. -/
def Split.base (s : Split cell w D D') (U : T → X) : Measure (T → X) :=
  (Measure.pi fun _ : T => μ).withDensity fun W => ENNReal.ofReal (s.inner (glue cell D U W) / s.Z μ U)

namespace Split
variable (s : Split cell w D D')

theorem measurable_dens (U : T → X) :
    Measurable fun W => ENNReal.ofReal (s.inner (glue cell D U W) / s.Z μ U) :=
  ENNReal.measurable_ofReal.comp ((s.inner_meas.comp (meas_glue U)).div_const _)

theorem prob_base {U : T → X} (hZ : 0 < s.Z μ U) : IsProbabilityMeasure (s.base μ U) := by
  constructor
  unfold base
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((s.integrable_inner U).div_const _)
      (Filter.Eventually.of_forall fun W => div_nonneg (s.inner_nonneg _) hZ.le), integral_div]
  rw [show (∫ W, s.inner (glue cell D U W) ∂(Measure.pi fun _ : T => μ)) = s.Z μ U from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

theorem integral_base {U : T → X} (hU : 0 < w U) (hZ : 0 < s.Z μ U) (f : (T → X) → ℂ) :
    ∫ W, f (glue cell D U W) ∂(s.base μ U) = heat μ cell w D f U := by
  rw [s.heat_eq f hU]
  unfold base bath
  rw [if_neg hZ.ne', integral_withDensity_eq_integral_toReal_smul (s.measurable_dens U)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold num
  rw [div_eq_mul_inv, ← integral_mul_const]
  congr 1; funext W
  rw [ENNReal.toReal_ofReal (div_nonneg (s.inner_nonneg _) hZ.le), Complex.real_smul]
  push_cast; ring

theorem outer_pos {U : T → X} (hU : 0 < w U) : 0 < s.outer U := by
  refine lt_of_le_of_ne (s.outer_nonneg U) fun h => ?_
  rw [s.eq, ← h, mul_zero] at hU; exact lt_irrefl _ hU

theorem base_pos {U : T → X} (hU : 0 < w U) : ∀ᵐ W ∂(s.base μ U), 0 < w (glue cell D U W) := by
  unfold base
  rw [ae_withDensity_iff (s.measurable_dens U)]
  refine Filter.Eventually.of_forall fun W hW => ?_
  rw [s.eq, s.outer_glue]
  refine mul_pos (lt_of_le_of_ne (s.inner_nonneg _) fun h => hW ?_) (s.outer_pos hU)
  rw [← h, zero_div, ENNReal.ofReal_zero]

theorem Z_pos {U : T → X} (h : 0 < ∫ W, w (glue cell D U W) ∂(Measure.pi fun _ : T => μ)) : 0 < s.Z μ U := by
  refine lt_of_le_of_ne (s.Z_nonneg U) fun h0 => h.ne' ?_
  have : ∀ W, w (glue cell D U W) = s.inner (glue cell D U W) * s.outer U := fun W => by
    rw [s.eq, s.outer_glue]
  simp_rw [this]
  rw [integral_mul_const]
  exact mul_eq_zero_of_left h0.symm _

/-- Boundary conditions that agree near the block have the same conditional law. -/
theorem base_congr {U V : T → X} (h : ∀ e, cell e ∈ D' → cell e ∉ D → U e = V e) : s.base μ U = s.base μ V := by
  have e : ∀ W, s.inner (glue cell D U W) = s.inner (glue cell D V W) := fun W =>
    s.inner_local _ _ fun e he => by
      by_cases hd : cell e ∈ D
      · simp [glue, hd]
      · simp only [glue, if_neg hd]; exact h e he hd
  have eZ : s.Z μ U = s.Z μ V := by unfold Z; simp_rw [e]
  unfold base
  simp_rw [e, eZ]

/-- **Couplings of the conditional laws give couplings of the heat baths.** -/
theorem coupling_of_base [MeasurableSingletonClass X] {U V : T → X} (hU : 0 < w U) (hV : 0 < w V) (hw : Measurable w)
    (ZU : 0 < s.Z μ U) (ZV : 0 < s.Z μ V) (π : Measure ((T → X) × (T → X)))
    (h1 : π.map Prod.fst = s.base μ U) (h2 : π.map Prod.snd = s.base μ V) :
    Coupling μ cell w D U V (π.map (Prod.map (glue cell D U) (glue cell D V))) := by
  have mU : Measurable (glue cell D U : (T → X) → T → X) := meas_glue U
  have mV : Measurable (glue cell D V : (T → X) → T → X) := meas_glue V
  have mp : Measurable (Prod.map (glue cell D U) (glue cell D V) : (T → X) × (T → X) → _) := mU.prodMap mV
  have pi : IsProbabilityMeasure π := ⟨by
    have := s.prob_base (μ := μ) ZU
    have h : π.map Prod.fst Set.univ = 1 := by rw [h1]; exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h⟩
  have mout : ∀ U : T → X, MeasurableSet {W : T → X | ∀ e, cell e ∉ D → W e = U e} := fun U => by
    have : {W : T → X | ∀ e, cell e ∉ D → W e = U e} = ⋂ e, ⋂ (_ : cell e ∉ D), (fun W => W e) ⁻¹' {U e} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      measurable_pi_apply e (measurableSet_singleton _)
  have mpos : MeasurableSet {W : T → X | 0 < w W} := measurableSet_lt measurable_const hw
  refine ⟨Measure.isProbabilityMeasure_map mp.aemeasurable, fun f hf => ?_, fun f hf => ?_, ?_, ?_, ?_, ?_⟩
  · refine (integral_map (f := fun q : (T → X) × (T → X) => f q.1) mp.aemeasurable
      (hf.1.comp measurable_fst).aestronglyMeasurable).trans ?_
    rw [← s.integral_base hU ZU f, ← h1]
    exact (integral_map (f := fun W => f (glue cell D U W)) measurable_fst.aemeasurable
      (hf.1.comp mU).aestronglyMeasurable).symm
  · refine (integral_map (f := fun q : (T → X) × (T → X) => f q.2) mp.aemeasurable
      (hf.1.comp measurable_snd).aestronglyMeasurable).trans ?_
    rw [← s.integral_base hV ZV f, ← h2]
    exact (integral_map (f := fun W => f (glue cell D V W)) measurable_snd.aemeasurable
      (hf.1.comp mV).aestronglyMeasurable).symm
  · exact (ae_map_iff (p := fun q : (T → X) × (T → X) => ∀ e, cell e ∉ D → q.1 e = U e) mp.aemeasurable
      (measurable_fst (mout U))).2 (Filter.Eventually.of_forall fun q e he => by simp [glue, he])
  · exact (ae_map_iff (p := fun q : (T → X) × (T → X) => ∀ e, cell e ∉ D → q.2 e = V e) mp.aemeasurable
      (measurable_snd (mout V))).2 (Filter.Eventually.of_forall fun q e he => by simp [glue, he])
  · refine (ae_map_iff (p := fun q : (T → X) × (T → X) => 0 < w q.1) mp.aemeasurable (measurable_fst mpos)).2 ?_
    have := s.base_pos (μ := μ) hU
    rw [← h1] at this
    exact (ae_map_iff (p := fun W => 0 < w (glue cell D U W)) measurable_fst.aemeasurable (mU mpos)).1 this
  · refine (ae_map_iff (p := fun q : (T → X) × (T → X) => 0 < w q.2) mp.aemeasurable (measurable_snd mpos)).2 ?_
    have := s.base_pos (μ := μ) hV
    rw [← h2] at this
    exact (ae_map_iff (p := fun W => 0 < w (glue cell D V W)) measurable_snd.aemeasurable (mV mpos)).1 this

theorem coupling_indep [MeasurableSingletonClass X] {U V : T → X} (hU : 0 < w U) (hV : 0 < w V) (hw : Measurable w)
    (ZU : 0 < s.Z μ U) (ZV : 0 < s.Z μ V) : ∃ γ, Coupling μ cell w D U V γ := by
  haveI := s.prob_base (μ := μ) ZU
  haveI := s.prob_base (μ := μ) ZV
  refine ⟨_, s.coupling_of_base hU hV hw ZU ZV ((s.base μ U).prod (s.base μ V)) ?_ ?_⟩
  · rw [← Measure.fst, Measure.fst_prod]
  · rw [← Measure.snd, Measure.snd_prod]

/-- If the boundaries agree near the block, the block can be filled in the same way. -/
theorem coupling_diag [MeasurableEq X] {U V : T → X} (hU : 0 < w U) (hV : 0 < w V) (hw : Measurable w)
    (ZU : 0 < s.Z μ U) (ZV : 0 < s.Z μ V) (h : ∀ e, cell e ∈ D' → cell e ∉ D → U e = V e) :
    ∃ γ, Coupling μ cell w D U V γ ∧ ∀ᵐ q ∂γ, ∀ e, cell e ∈ D → q.1 e = q.2 e := by
  have mΔ : Measurable fun W : T → X => (W, W) := measurable_id.prodMk measurable_id
  refine ⟨_, s.coupling_of_base hU hV hw ZU ZV ((s.base μ U).map fun W => (W, W)) ?_ ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mΔ]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd mΔ, ← s.base_congr h]; exact Measure.map_id
  · have mp : Measurable (Prod.map (glue cell D U) (glue cell D V) : (T → X) × (T → X) → _) :=
      (meas_glue U).prodMap (meas_glue V)
    rw [Measure.map_map mp mΔ]
    refine (ae_map_iff (p := fun q : (T → X) × (T → X) => ∀ e, cell e ∈ D → q.1 e = q.2 e)
      (mp.comp mΔ).aemeasurable ?_).2 ?_
    swap
    · exact Filter.Eventually.of_forall fun W e he => by simp [glue, he]
    · have : {q : (T → X) × (T → X) | ∀ e, cell e ∈ D → q.1 e = q.2 e} =
          ⋂ e, ⋂ (_ : cell e ∈ D), {q | q.1 e = q.2 e} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => measurableSet_eq_fun
        ((measurable_pi_apply e).comp measurable_fst) ((measurable_pi_apply e).comp measurable_snd)

end Split
end Base

/-! ## What a coupling says about the heat baths -/

/-- The heat bath of a real function. -/
def heatR (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (D : Finset Q) (h : (T → X) → ℝ) (U : T → X) : ℝ :=
  (heat μ cell w D (fun W => (h W : ℂ)) U).re

/-- Bounded measurable nonnegative functions. -/
structure Rough (h : (T → X) → ℝ) : Prop where
  meas : Measurable h
  nonneg : ∀ U, 0 ≤ h U
  bdd : ∃ H : ℝ, ∀ U, h U ≤ H

theorem Rough.mem {h : (T → X) → ℝ} (r : Rough h) : (fun W => (h W : ℂ)) ∈ bounded T X := by
  obtain ⟨H, hH⟩ := r.bdd
  exact ⟨Complex.measurable_ofReal.comp r.meas, H, fun U => by
    rw [Complex.norm_real, Real.norm_of_nonneg (r.nonneg U)]; exact hH U⟩

namespace Coupling
variable {μ : Measure X} {cell : T → Q} {w : (T → X) → ℝ} {D : Finset Q} {U V : T → X}
  {γ : Measure ((T → X) × (T → X))} (c : Coupling μ cell w D U V γ) {h : (T → X) → ℝ}
include c

theorem integral_left (r : Rough h) : ∫ q, h q.1 ∂γ = heatR μ cell w D h U := by
  unfold heatR; rw [← c.left _ r.mem, integral_complex_ofReal, Complex.ofReal_re]

theorem integral_right (r : Rough h) : ∫ q, h q.2 ∂γ = heatR μ cell w D h V := by
  unfold heatR; rw [← c.right _ r.mem, integral_complex_ofReal, Complex.ofReal_re]

theorem integrable_left (r : Rough h) : Integrable (fun q => h q.1) γ := by
  haveI := c.prob
  obtain ⟨H, hH⟩ := r.bdd
  exact Integrable.of_bound (r.meas.comp measurable_fst).aestronglyMeasurable H
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (r.nonneg _)]; exact hH _)

theorem integrable_right (r : Rough h) : Integrable (fun q => h q.2) γ := by
  haveI := c.prob
  obtain ⟨H, hH⟩ := r.bdd
  exact Integrable.of_bound (r.meas.comp measurable_snd).aestronglyMeasurable H
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (r.nonneg _)]; exact hH _)

theorem heatR_nonneg_left (r : Rough h) : 0 ≤ heatR μ cell w D h U := by
  rw [← c.integral_left r]; exact integral_nonneg fun _ => r.nonneg _

theorem heatR_nonneg_right (r : Rough h) : 0 ≤ heatR μ cell w D h V := by
  rw [← c.integral_right r]; exact integral_nonneg fun _ => r.nonneg _

/-- A function that does not see the block is not changed. -/
theorem heatR_fix_left (r : Rough h) (fix : ∀ W W' : T → X, (∀ e, cell e ∉ D → W e = W' e) → h W = h W') :
    heatR μ cell w D h U = h U := by
  haveI := c.prob
  rw [← c.integral_left r, integral_congr_ae (c.left_out.mono fun q hq => fix _ _ hq)]
  simp

theorem heatR_fix_right (r : Rough h) (fix : ∀ W W' : T → X, (∀ e, cell e ∉ D → W e = W' e) → h W = h W') :
    heatR μ cell w D h V = h V := by
  haveI := c.prob
  rw [← c.integral_right r, integral_congr_ae (c.right_out.mono fun q hq => fix _ _ hq)]
  simp

/-- **One block.** `f` changes by at most `∑ a z` over the cells that differ, plus roughness terms with
coefficients `g y`, where `τ y` bounds `g y` after the update. -/
theorem sub_le [MeasurableEq X] {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b τ ρ : Q → ℝ}
    {g : Q → (T → X) → (T → X) → ℝ} {hh : Q → (T → X) → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (rough : ∀ y, Rough (hh y))
    (osc : ∀ U V, 0 < w U → 0 < w V →
      ‖f U - f V‖ ≤ ∑ z, a z * dis cell z U V + ∑ y, b y * ((hh y U + hh y V) * g y U V))
    (hτ : ∀ᵐ q ∂γ, ∀ y, g y q.1 q.2 ≤ τ y) (hρ : ∀ z ∈ D, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ρ z) :
    ‖heat μ cell w D f U - heat μ cell w D f V‖ ≤
      ∑ z, (if z ∈ D then a z * ρ z else a z * dis cell z U V) +
        ∑ y, b y * ((heatR μ cell w D (hh y) U + heatR μ cell w D (hh y) V) * τ y) := by
  haveI := c.prob
  have i1 : ∀ z, Integrable (fun q : (T → X) × (T → X) => dis cell z q.1 q.2) γ := fun z =>
    Integrable.of_bound measurable_dis.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
  have i2 : ∀ y, Integrable (fun q : (T → X) × (T → X) => (hh y q.1 + hh y q.2) * τ y) γ := fun y =>
    ((c.integrable_left (rough y)).add (c.integrable_right (rough y))).mul_const _
  obtain ⟨hm, F, hF⟩ := hf
  have i3 : Integrable (fun q : (T → X) × (T → X) => f q.1) γ := Integrable.of_bound
    (hm.comp measurable_fst).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  have i4 : Integrable (fun q : (T → X) × (T → X) => f q.2) γ := Integrable.of_bound
    (hm.comp measurable_snd).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  rw [← c.left f ⟨hm, F, hF⟩, ← c.right f ⟨hm, F, hF⟩, ← integral_sub i3 i4]
  have i5 : Integrable (fun q : (T → X) × (T → X) => ∑ z, a z * dis cell z q.1 q.2) γ :=
    integrable_finsetSum _ fun z _ => (i1 z).const_mul _
  have i6 : Integrable (fun q : (T → X) × (T → X) => ∑ y, b y * ((hh y q.1 + hh y q.2) * τ y)) γ :=
    integrable_finsetSum _ fun y _ => (i2 y).const_mul _
  refine (norm_integral_le_of_norm_le (i5.add i6) ?_).trans ?_
  · filter_upwards [c.left_pos, c.right_pos, hτ] with q h1 h2 h3
    refine (osc _ _ h1 h2).trans (add_le_add_right (sum_le_sum fun y _ => ?_) _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3 y)
      (add_nonneg ((rough y).nonneg _) ((rough y).nonneg _))) (hb y)
  · simp only [Pi.add_apply]
    rw [integral_add i5 i6, integral_finsetSum _ fun z _ => (i1 z).const_mul _,
      integral_finsetSum _ fun y _ => (i2 y).const_mul _]
    refine add_le_add (sum_le_sum fun z _ => ?_) (sum_le_sum fun y _ => ?_)
    · rw [integral_const_mul]
      split_ifs with hz
      · exact mul_le_mul_of_nonneg_left (hρ z hz) (ha z)
      · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (ha z)
        have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = dis cell z U V := by
          filter_upwards [c.left_out, c.right_out] with q h1 h2
          exact dis_congr (fun e he => h1 e (he ▸ hz)) fun e he => h2 e (he ▸ hz)
        rw [integral_congr_ae this]; simp
    · rw [integral_const_mul, integral_mul_const,
        integral_add (c.integrable_left (rough y)) (c.integrable_right (rough y)), c.integral_left (rough y),
        c.integral_right (rough y)]

end Coupling

end YangMills.LocalBox
