import MassGap.LocalBoxCone
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! # Heat baths on a finite product space

Configurations are functions `T → X`; `cell : T → Q` groups the coordinates. For a weight `w` and a
finite set `D` of cells, `heat D f U` is the mean of `f` when the coordinates in `D` are resampled
from `w` with the others kept at `U`. So it is a conditional expectation given a boundary
condition.

If `w` factors at `D` into a part that reads only `D'` and a part that does not read `D`
(`Split`), the heat baths satisfy `Local`: they are symmetric, contract, fix what does not depend on
`D`, and enlarge supports by at most `D'`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

variable {T X Q : Type*} [Fintype T] [DecidableEq Q] [MeasurableSpace X]

/-- `V` on the cells of `D`, `U` elsewhere. -/
def glue (cell : T → Q) (D : Finset Q) (U V : T → X) : T → X :=
  fun e => if cell e ∈ D then V e else U e

section Glue
variable (cell : T → Q) (D : Finset Q)

theorem measurable_glue : Measurable fun q : (T → X) × (T → X) => glue cell D q.1 q.2 := by
  refine measurable_pi_lambda _ fun e => ?_
  unfold glue
  by_cases h : cell e ∈ D
  · simp only [if_pos h]; exact (measurable_pi_apply e).comp measurable_snd
  · simp only [if_neg h]; exact (measurable_pi_apply e).comp measurable_fst

theorem glue_glue (U V V' : T → X) : glue cell D (glue cell D U V) V' = glue cell D U V' := by
  funext e; by_cases h : cell e ∈ D <;> simp [glue, h]

variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Resampling some coordinates preserves the product measure. -/
theorem measurePreserving_glue : MeasurePreserving (fun q : (T → X) × (T → X) => glue cell D q.1 q.2)
    ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => μ)) (Measure.pi fun _ : T => μ) := by
  classical
  refine ⟨measurable_glue cell D, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_glue cell D) (MeasurableSet.univ_pi hs)]
  have e : (fun q : (T → X) × (T → X) => glue cell D q.1 q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e => if cell e ∈ D then Set.univ else s e) ×ˢ
        (Set.univ.pi fun e => if cell e ∈ D then s e else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, glue]
    constructor
    · intro h
      exact ⟨fun e => by have := h e; by_cases k : cell e ∈ D <;> simp_all,
        fun e => by have := h e; by_cases k : cell e ∈ D <;> simp_all⟩
    · rintro ⟨h1, h2⟩ e
      have a := h1 e; have b := h2 e
      by_cases k : cell e ∈ D <;> simp_all
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases k : cell e ∈ D <;> simp [k]

theorem integral_glue {F : (T → X) → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    ∫ U, F U ∂(Measure.pi fun _ : T => μ) =
      ∫ U, ∫ V, F (glue cell D U V) ∂(Measure.pi fun _ : T => μ) ∂(Measure.pi fun _ : T => μ) := by
  have h := measurePreserving_glue (X := X) cell D μ
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, integral_prod]
  · rw [h.map_eq]
  · exact Integrable.of_bound (hF.comp h.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => hC _)

end Glue

/-! ## Bounded observables with the inner product of a weight -/

/-- Bounded measurable complex functions. -/
def bounded (T X : Type*) [MeasurableSpace X] : Submodule ℂ ((T → X) → ℂ) where
  carrier := {f | Measurable f ∧ ∃ C : ℝ, ∀ U, ‖f U‖ ≤ C}
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, C', hC'⟩
    exact ⟨hf.add hg, C + C', fun U => (norm_add_le _ _).trans (add_le_add (hC U) (hC' U))⟩
  zero_mem' := ⟨measurable_const, 0, fun U => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, C, hC⟩
    exact ⟨hf.const_smul c, ‖c‖ * C, fun U => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC U) (norm_nonneg _)⟩

/-- A bounded measurable nonnegative weight, not almost everywhere zero. -/
structure Weight (T : Type*) [Fintype T] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  toFun : (T → X) → ℝ
  meas : Measurable toFun
  nonneg : ∀ U, 0 ≤ toFun U
  bdd : ∃ M : ℝ, ∀ U, toFun U ≤ M
  pos : 0 < ∫ U, toFun U ∂(Measure.pi fun _ : T => μ)

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Expectation in the normalized weight. -/
def Weight.mean (w : Weight T μ) (F : (T → X) → ℂ) : ℂ :=
  (∫ U, F U * (w.toFun U : ℂ) ∂(Measure.pi fun _ : T => μ)) /
    ((∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ) : ℝ) : ℂ)

section Mean
variable (w : Weight T μ)

theorem Weight.integrable {F : (T → X) → ℂ} (hF : F ∈ bounded T X) :
    Integrable (fun U => F U * (w.toFun U : ℂ)) (Measure.pi fun _ : T => μ) := by
  obtain ⟨hm, C, hC⟩ := hF
  obtain ⟨M, hM⟩ := w.bdd
  refine Integrable.of_bound (hm.mul (Complex.measurable_ofReal.comp w.meas)).aestronglyMeasurable
    (C * M) (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg U)]
  exact mul_le_mul (hC U) (hM U) (w.nonneg U) ((norm_nonneg _).trans (hC U))

theorem Weight.integrable_self : Integrable w.toFun (Measure.pi fun _ : T => μ) := by
  obtain ⟨M, hM⟩ := w.bdd
  exact Integrable.of_bound w.meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun U => by
    rw [Real.norm_of_nonneg (w.nonneg U)]; exact hM U)

theorem Weight.mean_add {F G : (T → X) → ℂ} (hF : F ∈ bounded T X) (hG : G ∈ bounded T X) :
    w.mean (fun U => F U + G U) = w.mean F + w.mean G := by
  unfold Weight.mean
  simp_rw [add_mul]
  rw [integral_add (w.integrable hF) (w.integrable hG), add_div]

theorem Weight.mean_smul (c : ℂ) (F : (T → X) → ℂ) :
    w.mean (fun U => c * F U) = c * w.mean F := by
  unfold Weight.mean
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem Weight.mean_const (c : ℂ) : w.mean (fun _ => c) = c := by
  unfold Weight.mean
  rw [integral_const_mul, integral_complex_ofReal, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.2 w.pos.ne'), mul_one]

theorem Weight.mean_conj (F : (T → X) → ℂ) : w.mean (fun U => conj (F U)) = conj (w.mean F) := by
  unfold Weight.mean
  rw [map_div₀, ← integral_conj, Complex.conj_ofReal]
  simp

/-- A bound on the support of the weight bounds the mean. -/
theorem Weight.norm_mean_le {F : (T → X) → ℂ} {c : ℝ}
    (h : ∀ U, 0 < w.toFun U → ‖F U‖ ≤ c) : ‖w.mean F‖ ≤ c := by
  unfold Weight.mean
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg w.pos.le, div_le_iff₀ w.pos,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (w.integrable_self.const_mul c)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg U)]
  rcases (w.nonneg U).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h U h0) h0.le

theorem conj_mul_mem {f g : (T → X) → ℂ} (hf : f ∈ bounded T X) (hg : g ∈ bounded T X) :
    (fun U => conj (f U) * g U) ∈ bounded T X := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, C', hC'⟩ := hg
  exact ⟨(Complex.continuous_conj.measurable.comp hf).mul hg, C * C', fun U => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC U) (hC' U) (norm_nonneg _) ((norm_nonneg _).trans (hC U))⟩

/-- Bounded observables, with the inner product `⟨f, g⟩ = mean (conj f * g)`. -/
def Obs (_ : Weight T μ) : Type _ := bounded T X

instance : AddCommGroup (Obs w) := inferInstanceAs (AddCommGroup (bounded T X))
instance : Module ℂ (Obs w) := inferInstanceAs (Module ℂ (bounded T X))
instance : CoeFun (Obs w) fun _ => (T → X) → ℂ := ⟨fun f => f.1⟩

theorem Obs.ext {f g : Obs w} (h : ∀ U, f U = g U) : f = g := Subtype.ext (funext h)

@[reducible] def obsCore : PreInnerProductSpace.Core ℂ (Obs w) where
  inner f g := w.mean fun U => conj (f U) * g U
  conj_inner_symm f g := by
    show conj (w.mean fun U => conj (g U) * f U) = _
    rw [← w.mean_conj]
    congr 1; funext U; rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg f := by
    show 0 ≤ (w.mean fun U => conj (f U) * f U).re
    have e : (w.mean fun U => conj (f U) * f U) =
        ((∫ U, ‖f U‖ ^ 2 * w.toFun U ∂(Measure.pi fun _ : T => μ)) /
          (∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ)) : ℝ) := by
      unfold Weight.mean
      rw [Complex.ofReal_div]
      congr 1
      refine Eq.trans ?_ integral_complex_ofReal
      congr 1; funext U; dsimp only; rw [Complex.conj_mul']; push_cast; rfl
    rw [e, Complex.ofReal_re]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (w.nonneg U)) w.pos.le
  add_left f g h := by
    show (w.mean fun U => conj (f U + g U) * h U) = _
    rw [← w.mean_add (conj_mul_mem f.2 h.2) (conj_mul_mem g.2 h.2)]
    congr 1; funext U; rw [map_add, add_mul]
  smul_left f g c := by
    show (w.mean fun U => conj (c * f U) * g U) = _
    rw [← w.mean_smul]
    congr 1; funext U; rw [map_mul, mul_assoc]

instance : SeminormedAddCommGroup (Obs w) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (Obs w) _ _ _ (obsCore w)
instance : InnerProductSpace ℂ (Obs w) := InnerProductSpace.ofCore (obsCore w)

theorem Obs.inner_eq (f g : Obs w) : ⟪f, g⟫_ℂ = w.mean fun U => conj (f U) * g U := rfl

/-- The constant one. -/
def Obs.one : Obs w := ⟨fun _ => 1, measurable_const, 1, fun _ => by simp⟩

theorem Obs.one_inner (f : Obs w) : ⟪Obs.one w, f⟫_ℂ = w.mean f := by
  rw [Obs.inner_eq]; congr 1; funext U; simp [Obs.one]

theorem Obs.inner_one (f : Obs w) : ⟪f, Obs.one w⟫_ℂ = conj (w.mean f) := by
  rw [← inner_conj_symm, Obs.one_inner]

theorem Obs.norm_sq (f : Obs w) : ((‖f‖ ^ 2 : ℝ) : ℂ) = w.mean fun U => ((‖f U‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [Obs.inner_eq] at h
  push_cast
  rw [show ((‖f‖ : ℝ) : ℂ) ^ 2 = w.mean fun U => conj (f U) * f U from h.symm]
  congr 1; funext U; rw [Complex.conj_mul']

theorem Obs.norm_one : ‖Obs.one w‖ = 1 := by
  have h := Obs.norm_sq w (Obs.one w)
  have e : (fun U : T → X => ((‖(Obs.one w) U‖ ^ 2 : ℝ) : ℂ)) = fun _ => 1 := by
    funext U; simp [Obs.one]
  rw [e, w.mean_const] at h
  have h2 : ‖Obs.one w‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem Obs.norm_le_of_support {f : Obs w} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ U, 0 < w.toFun U → ‖f U‖ ≤ c) : ‖f‖ ≤ c := by
  refine le_of_sq_le_sq ?_ hc
  have h1 : ‖((‖f‖ ^ 2 : ℝ) : ℂ)‖ ≤ c ^ 2 := by
    rw [Obs.norm_sq]
    refine w.norm_mean_le fun U hU => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h U hU) 2
  rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1

end Mean

/-! ## Heat baths -/

/-- The mean of `f` over the cells of `D`, resampled from the weight, with boundary condition `U`.
If the weight vanishes identically in `D` it is `f U`; this happens only where the weight is `0`. -/
def heat (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (D : Finset Q) (f : (T → X) → ℂ)
    (U : T → X) : ℂ :=
  open Classical in
  if ∫ V, w (glue cell D U V) ∂(Measure.pi fun _ : T => μ) = 0 then f U else
    (∫ V, f (glue cell D U V) * (w (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ)) /
      ((∫ V, w (glue cell D U V) ∂(Measure.pi fun _ : T => μ) : ℝ) : ℂ)

/-- The weight is a product of a factor that reads only the cells `D'`, and one that does not read
the cells `D`. This is the Markov property at `D`. -/
structure Split (cell : T → Q) (w : (T → X) → ℝ) (D D' : Finset Q) where
  inner : (T → X) → ℝ
  outer : (T → X) → ℝ
  inner_meas : Measurable inner
  outer_meas : Measurable outer
  inner_nonneg : ∀ U, 0 ≤ inner U
  outer_nonneg : ∀ U, 0 ≤ outer U
  inner_bdd : ∃ M : ℝ, ∀ U, inner U ≤ M
  outer_bdd : ∃ M : ℝ, ∀ U, outer U ≤ M
  eq : ∀ U, w U = inner U * outer U
  inner_local : ∀ U V, (∀ e, cell e ∈ D' → U e = V e) → inner U = inner V
  outer_local : ∀ U V, (∀ e, cell e ∉ D → U e = V e) → outer U = outer V

namespace Split
variable {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q} (s : Split cell w D D')

theorem outer_glue (U V : T → X) : s.outer (glue cell D U V) = s.outer U :=
  s.outer_local _ _ fun e he => by simp [glue, he]

variable (μ) in
/-- Local normalization. -/
def Z (U : T → X) : ℝ := ∫ V, s.inner (glue cell D U V) ∂(Measure.pi fun _ : T => μ)

variable (μ) in
/-- Local numerator. -/
def num (f : (T → X) → ℂ) (U : T → X) : ℂ :=
  ∫ V, f (glue cell D U V) * (s.inner (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ)

variable (μ) in
/-- The heat bath computed with the inner factor. -/
def bath (f : (T → X) → ℂ) (U : T → X) : ℂ :=
  open Classical in if s.Z μ U = 0 then f U else s.num μ f U / (s.Z μ U : ℂ)

theorem Z_glue (U V : T → X) : s.Z μ (glue cell D U V) = s.Z μ U := by
  unfold Z; simp_rw [glue_glue]

theorem num_glue (f : (T → X) → ℂ) (U V : T → X) : s.num μ f (glue cell D U V) = s.num μ f U := by
  unfold num; simp_rw [glue_glue]

theorem Z_nonneg (U : T → X) : 0 ≤ s.Z μ U := integral_nonneg fun _ => s.inner_nonneg _

theorem meas_glue (U : T → X) : Measurable (glue cell D U) :=
  (measurable_glue cell D).comp measurable_prodMk_left

theorem integrable_inner (U : T → X) :
    Integrable (fun V => s.inner (glue cell D U V)) (Measure.pi fun _ : T => μ) := by
  obtain ⟨M, hM⟩ := s.inner_bdd
  exact Integrable.of_bound (s.inner_meas.comp (meas_glue U)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun V => by
      rw [Real.norm_of_nonneg (s.inner_nonneg _)]; exact hM _)

theorem integrable_num {f : (T → X) → ℂ} (hf : f ∈ bounded T X) (U : T → X) :
    Integrable (fun V => f (glue cell D U V) * (s.inner (glue cell D U V) : ℂ))
      (Measure.pi fun _ : T => μ) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨M, hM⟩ := s.inner_bdd
  refine Integrable.of_bound ((hm.comp (meas_glue U)).mul (Complex.measurable_ofReal.comp
    (s.inner_meas.comp (meas_glue U)))).aestronglyMeasurable (C * M)
    (Filter.Eventually.of_forall fun V => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.inner_nonneg _)]
  exact mul_le_mul (hC _) (hM _) (s.inner_nonneg _) ((norm_nonneg _).trans (hC U))

theorem norm_num_le {f : (T → X) → ℂ} {C : ℝ} (hC : ∀ U, ‖f U‖ ≤ C) (U : T → X) :
    ‖s.num μ f U‖ ≤ C * s.Z μ U := by
  unfold num Z
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((s.integrable_inner U).const_mul C)
    (Filter.Eventually.of_forall fun V => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.inner_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hC _) (s.inner_nonneg _)

theorem measurable_Z : Measurable (s.Z μ) :=
  ((s.inner_meas.comp (measurable_glue cell D)).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_num {f : (T → X) → ℂ} (hf : Measurable f) : Measurable (s.num μ f) :=
  (((hf.comp (measurable_glue cell D)).mul (Complex.measurable_ofReal.comp
    (s.inner_meas.comp (measurable_glue cell D)))).stronglyMeasurable.integral_prod_right').measurable

theorem bath_mem {f : (T → X) → ℂ} (hf : f ∈ bounded T X) : s.bath μ f ∈ bounded T X := by
  classical
  have h0 := hf
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨?_, C, fun U => ?_⟩
  · unfold bath
    exact Measurable.ite (s.measurable_Z (measurableSet_singleton 0)) hm
      ((s.measurable_num hm).div (Complex.measurable_ofReal.comp s.measurable_Z))
  · unfold bath
    split_ifs with h
    · exact hC U
    · have hZ : 0 < s.Z μ U := lt_of_le_of_ne (s.Z_nonneg U) (Ne.symm h)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
      exact s.norm_num_le hC U

theorem num_add {f g : (T → X) → ℂ} (hf : f ∈ bounded T X) (hg : g ∈ bounded T X) (U : T → X) :
    s.num μ (f + g) U = s.num μ f U + s.num μ g U := by
  unfold num
  rw [← integral_add (s.integrable_num hf U) (s.integrable_num hg U)]
  congr 1; funext V; rw [Pi.add_apply, add_mul]

theorem num_smul (c : ℂ) (f : (T → X) → ℂ) (U : T → X) :
    s.num μ (c • f) U = c * s.num μ f U := by
  unfold num
  rw [← integral_const_mul]
  congr 1; funext V; rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The heat bath as a linear map. -/
def map (w' : Weight T μ) : Obs w' →ₗ[ℂ] Obs w' where
  toFun f := ⟨s.bath μ f.1, s.bath_mem f.2⟩
  map_add' f g := Subtype.ext <| funext fun U => by
    show s.bath μ (f.1 + g.1) U = s.bath μ f.1 U + s.bath μ g.1 U
    unfold bath
    split_ifs
    · rfl
    · rw [s.num_add f.2 g.2, add_div]
  map_smul' c f := Subtype.ext <| funext fun U => by
    show s.bath μ (c • f.1) U = c * s.bath μ f.1 U
    unfold bath
    split_ifs
    · rfl
    · rw [s.num_smul, mul_div_assoc]

theorem map_apply (w' : Weight T μ) (f : Obs w') (U : T → X) : s.map w' f U = s.bath μ f.1 U := rfl

/-- The two sides of detailed balance, on one boundary condition. -/
theorem inner_fiber {f g : (T → X) → ℂ} (hf : f ∈ bounded T X) (hg : g ∈ bounded T X) (U : T → X) :
    ∫ V, conj (s.bath μ f (glue cell D U V)) * g (glue cell D U V) * (w (glue cell D U V) : ℂ)
        ∂(Measure.pi fun _ : T => μ) =
      if s.Z μ U = 0 then 0 else
        (s.outer U : ℂ) * conj (s.num μ f U) * s.num μ g U / (s.Z μ U : ℂ) := by
  classical
  split_ifs with h
  · obtain ⟨C, hC⟩ := (conj_mul_mem (s.bath_mem (μ := μ) hf) hg).2
    obtain ⟨M, hM⟩ := s.outer_bdd
    have hb : ∀ V, ‖conj (s.bath μ f V) * g V * (s.outer V : ℂ)‖ ≤ C * M := fun V => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.outer_nonneg _)]
      exact mul_le_mul (hC V) (hM V) (s.outer_nonneg _) ((norm_nonneg _).trans (hC V))
    have h2 := s.norm_num_le (μ := μ) hb U
    rw [h, mul_zero] at h2
    rw [← norm_le_zero_iff]
    refine le_trans (le_of_eq ?_) h2
    unfold num
    congr 2; funext V; rw [s.eq]; push_cast; ring
  · have e : ∀ V, conj (s.bath μ f (glue cell D U V)) * g (glue cell D U V) *
        (w (glue cell D U V) : ℂ) = (s.outer U : ℂ) * conj (s.num μ f U) / (s.Z μ U : ℂ) *
          (g (glue cell D U V) * (s.inner (glue cell D U V) : ℂ)) := fun V => by
      unfold bath
      rw [s.Z_glue, if_neg h, s.num_glue, s.eq, s.outer_glue, map_div₀, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [e]
    rw [integral_const_mul]
    unfold num
    ring

theorem map_sym (w' : Weight T μ) (hw : w'.toFun = w) (f g : Obs w') :
    ⟪s.map w' f, g⟫_ℂ = ⟪f, s.map w' g⟫_ℂ := by
  classical
  have key : ∀ f g : Obs w', ∫ U, conj (s.map w' f U) * g U * (w'.toFun U : ℂ)
      ∂(Measure.pi fun _ : T => μ) = ∫ U, (if s.Z μ U = 0 then 0 else
        (s.outer U : ℂ) * conj (s.num μ f U) * s.num μ g U / (s.Z μ U : ℂ))
          ∂(Measure.pi fun _ : T => μ) := fun f g => by
    obtain ⟨hm, C, hC⟩ := conj_mul_mem (s.bath_mem (μ := μ) f.2) g.2
    obtain ⟨M, hM⟩ := w'.bdd
    refine (integral_glue cell D μ (C := C * M)
      (hm.mul (Complex.measurable_ofReal.comp w'.meas)) fun U => by
        rw [Pi.mul_apply, norm_mul, Function.comp_apply, Complex.norm_real,
          Real.norm_of_nonneg (w'.nonneg U)]
        exact mul_le_mul (hC U) (hM U) (w'.nonneg U) ((norm_nonneg _).trans (hC U))).trans ?_
    congr 1; funext U
    rw [← s.inner_fiber f.2 g.2 U, hw]
    rfl
  rw [Obs.inner_eq, ← inner_conj_symm, Obs.inner_eq]
  unfold Weight.mean
  rw [key f g, map_div₀, ← integral_conj, Complex.conj_ofReal]
  congr 1
  have e : ∀ U, conj (conj (s.map w' g U) * f U * (w'.toFun U : ℂ)) =
      conj (conj (s.map w' g U) * f U * (w'.toFun U : ℂ)) := fun _ => rfl
  rw [show (∫ U, conj (conj (s.map w' g U) * f U * (w'.toFun U : ℂ))
      ∂(Measure.pi fun _ : T => μ)) = conj (∫ U, conj (s.map w' g U) * f U * (w'.toFun U : ℂ)
        ∂(Measure.pi fun _ : T => μ)) from integral_conj, key g f, ← integral_conj]
  congr 1; funext U
  split_ifs
  · simp
  · rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj]
    ring

theorem bath_bath (f : (T → X) → ℂ) : s.bath μ (s.bath μ f) = s.bath μ f := by
  classical
  funext U
  have b0 : ∀ g : (T → X) → ℂ, s.bath μ g U =
      if s.Z μ U = 0 then g U else s.num μ g U / (s.Z μ U : ℂ) := fun g => by
    unfold bath; congr
  by_cases h : s.Z μ U = 0
  · rw [b0 (s.bath μ f), if_pos h]
  · rw [b0 (s.bath μ f), if_neg h, div_eq_iff (Complex.ofReal_ne_zero.2 h)]
    have e : ∀ V, s.bath μ f (glue cell D U V) = s.bath μ f U := fun V => by
      unfold bath; rw [s.Z_glue, s.num_glue]; simp only [if_neg h]
    unfold num
    simp_rw [e]
    rw [integral_const_mul, integral_complex_ofReal]
    rfl

theorem map_contr (w' : Weight T μ) (hw : w'.toFun = w) (f : Obs w') : ‖s.map w' f‖ ≤ ‖f‖ := by
  have h1 : s.map w' (s.map w' f) = s.map w' f := Subtype.ext (s.bath_bath f.1)
  have h2 : ‖s.map w' f‖ ^ 2 = ‖⟪f, s.map w' f⟫_ℂ‖ := by
    rw [← h1, ← s.map_sym w' hw, h1, inner_self_eq_norm_sq_to_K]; simp
  have h3 := norm_inner_le_norm (𝕜 := ℂ) f (s.map w' f)
  rcases (norm_nonneg (s.map w' f)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rw [← sq, h2]; exact h3) h0

/-- Where the weight is positive the two forms of the heat bath agree. -/
theorem heat_eq (f : (T → X) → ℂ) {U : T → X} (hU : 0 < w U) :
    heat μ cell w D f U = s.bath μ f U := by
  classical
  have ho : 0 < s.outer U := by
    refine lt_of_le_of_ne (s.outer_nonneg U) fun h => ?_
    rw [s.eq, ← h, mul_zero] at hU; exact lt_irrefl _ hU
  have e1 : ∫ V, w (glue cell D U V) ∂(Measure.pi fun _ : T => μ) = s.Z μ U * s.outer U := by
    unfold Z
    rw [← integral_mul_const]
    congr 1; funext V; rw [s.eq, s.outer_glue]
  have e2 : ∫ V, f (glue cell D U V) * (w (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ) =
      s.num μ f U * (s.outer U : ℂ) := by
    unfold num
    rw [← integral_mul_const]
    congr 1; funext V; rw [s.eq, s.outer_glue]; push_cast; ring
  unfold heat bath
  rw [e1, e2]
  by_cases h : s.Z μ U = 0
  · rw [if_pos h, if_pos (by rw [h, zero_mul])]
  · rw [if_neg h, if_neg (mul_ne_zero h ho.ne')]
    push_cast
    exact mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 ho.ne')

end Split

/-- Observables that read only the cells of `Y`. -/
def reads (cell : T → Q) (w : Weight T μ) (Y : Finset Q) : Set (Obs w) :=
  {f | ∀ U V : T → X, (∀ e, cell e ∈ Y → U e = V e) → f U = f V}

/-- **Heat baths are local.** -/
theorem local_bath {ι : Type*} (cell : T → Q) (w : Weight T μ) (Λ Λ' : ι → Finset Q)
    (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) :
    Local (fun i => (s i).map w) (reads cell w) Λ Λ' where
  sub := hsub
  sym i := (s i).map_sym w rfl
  contr i := (s i).map_contr w rfl
  fix i Y f hf hd := by
    classical
    refine Obs.ext w fun U => ?_
    rw [Split.map_apply]
    unfold Split.bath
    split_ifs with h
    · rfl
    · rw [div_eq_iff (Complex.ofReal_ne_zero.2 h)]
      have e : ∀ V, f.1 (glue cell (Λ i) U V) = f.1 U := fun V => hf _ _ fun e he => by
        simp [glue, disjoint_left.1 hd he]
      unfold Split.num
      simp_rw [e]
      rw [integral_const_mul]
      exact congrArg (f.1 U * ·) integral_complex_ofReal
  grow i Y f hf := by
    intro U V hUV
    have hg : ∀ W, (∀ e, cell e ∈ Y ∪ Λ' i → glue cell (Λ i) U W e = glue cell (Λ i) V W e) :=
      fun W e he => by simp only [glue]; split_ifs; exacts [rfl, hUV e he]
    have e1 : (s i).Z μ U = (s i).Z μ V := by
      unfold Split.Z; congr 1; funext W
      exact (s i).inner_local _ _ fun e he => hg W e (mem_union_right _ he)
    have e2 : (s i).num μ f.1 U = (s i).num μ f.1 V := by
      unfold Split.num; congr 1; funext W
      rw [(s i).inner_local _ _ fun e he => hg W e (mem_union_right _ he),
        show f.1 (glue cell (Λ i) U W) = f.1 (glue cell (Λ i) V W) from
          hf _ _ fun e he => hg W e (mem_union_left _ he)]
    show (s i).bath μ f.1 U = (s i).bath μ f.1 V
    unfold Split.bath
    rw [e1, e2, show f.1 U = f.1 V from hf U V fun e he => hUV e (mem_union_left _ he)]

end YangMills.LocalBox
