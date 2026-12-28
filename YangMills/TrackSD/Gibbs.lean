import YangMills.TrackSD.Site
import YangMills.TrackD.MetricDob
import DobGibbs

/-!
# Track SD (3): Gibbs means on a finite product of copies of SU(2)

`Ex V F` is the mean of `F` for the density `e^V` with respect to product Haar measure.
* `Ex_tower`: conditioning on the coordinates in `S`.
* `Ex_site`: resampling one coordinate.
* `Ex_neg`: change of sign of every link.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Product Haar measure. -/
abbrev piS (I : Type*) [Fintype I] : Measure (I → S2) := Measure.pi fun _ : I => sig

theorem intgP {f : (I → S2) → ℝ} (hf : Continuous f) : Integrable f (piS I) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

theorem cmE {F V : (I → S2) → ℝ} (hF : Continuous F) (hV : Continuous V) :
    Continuous fun x => F x * Real.exp (V x) := hF.mul hV.rexp

/-- Mean of `F` for the density `e^V`. -/
def Ex (V F : (I → S2) → ℝ) : ℝ :=
  (∫ x, F x * Real.exp (V x) ∂(piS I)) / ∫ x, Real.exp (V x) ∂(piS I)

theorem pf_pos {V : (I → S2) → ℝ} (hV : Continuous V) : 0 < ∫ x, Real.exp (V x) ∂(piS I) :=
  integral_exp_pos (intgP hV.rexp)

section basic

variable {V : (I → S2) → ℝ} (hV : Continuous V)
include hV

theorem Ex_const (r : ℝ) : Ex V (fun _ => r) = r := by
  unfold Ex; rw [integral_const_mul, mul_div_assoc, div_self (pf_pos hV).ne', mul_one]

theorem Ex_add {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Ex V (fun x => F x + G x) = Ex V F + Ex V G := by
  unfold Ex
  rw [← add_div, ← integral_add (intgP (cmE hF hV)) (intgP (cmE hG hV))]
  congr 2; funext x; ring

omit hV in
theorem Ex_smul (r : ℝ) (F : (I → S2) → ℝ) : Ex V (fun x => r * F x) = r * Ex V F := by
  unfold Ex; rw [← mul_div_assoc, ← integral_const_mul]; simp only [mul_assoc]

theorem Ex_sub {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Ex V (fun x => F x - G x) = Ex V F - Ex V G := by
  have h := Ex_add hV hF (hG.const_mul (-1))
  rw [Ex_smul] at h
  rw [show Ex V F - Ex V G = Ex V F + -1 * Ex V G by ring, ← h]
  congr 1; funext x; ring

theorem Ex_sum {κ : Type*} (s : Finset κ) {F : κ → (I → S2) → ℝ} (hF : ∀ k, Continuous (F k)) :
    Ex V (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, Ex V (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Ex_const hV 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [Ex_add hV (hF k) (continuous_finsetSum _ fun k _ => hF k), ih]

theorem Ex_mono {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, F x ≤ G x) : Ex V F ≤ Ex V G := by
  unfold Ex
  apply div_le_div_of_nonneg_right _ (pf_pos hV).le
  exact integral_mono (intgP (hF.mul hV.rexp)) (intgP (hG.mul hV.rexp)) fun x =>
    mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

theorem Ex_abs_le {F : (I → S2) → ℝ} {M : ℝ} (hF : Continuous F) (h : ∀ x, |F x| ≤ M) :
    |Ex V F| ≤ M := by
  rw [abs_le]
  constructor
  · rw [← Ex_const hV (-M)]
    exact Ex_mono hV continuous_const hF fun x => (abs_le.1 (h x)).1
  · conv_rhs => rw [← Ex_const hV M]
    exact Ex_mono hV hF continuous_const fun x => (abs_le.1 (h x)).2

theorem Ex_abs_le' {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, |F x| ≤ G x) : |Ex V F| ≤ Ex V G := by
  rw [abs_le]
  constructor
  · rw [show -Ex V G = -1 * Ex V G by ring, ← Ex_smul]
    exact Ex_mono hV (by fun_prop) hF fun x => by have := (abs_le.1 (h x)).1; linarith
  · exact Ex_mono hV hF hG fun x => (abs_le.1 (h x)).2

/-- `E|F| ≤ (E F²)^{1/2}`, in the form used here. -/
theorem Ex_abs_sq {F : (I → S2) → ℝ} {M : ℝ} (hF : Continuous F) (hM : 0 ≤ M)
    (h : Ex V (fun x => F x ^ 2) ≤ M ^ 2) : Ex V (fun x => |F x|) ≤ M := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < M + ε := by linarith
  have h1 : Ex V (fun x => |F x|) ≤ Ex V fun x => (2 * (M + ε))⁻¹ * F x ^ 2 + (M + ε) / 2 := by
    refine Ex_mono hV hF.abs (by fun_prop) fun x => ?_
    rw [← sub_nonneg]
    have : (2 * (M + ε))⁻¹ * F x ^ 2 + (M + ε) / 2 - |F x|
        = (2 * (M + ε))⁻¹ * (|F x| - (M + ε)) ^ 2 := by
      rw [← sq_abs (F x)]; field_simp; ring
    rw [this]; positivity
  rw [Ex_add hV (by fun_prop) continuous_const, Ex_smul, Ex_const hV] at h1
  have h2 : (2 * (M + ε))⁻¹ * Ex V (fun x => F x ^ 2) ≤ (M + ε) / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
  linarith

end basic

/-- `x` with the coordinates in `S` taken from `z`. -/
def pw (S : Finset I) (z x : I → S2) : I → S2 := S.piecewise z x

theorem pw_mem {S : Finset I} {i : I} (h : i ∈ S) (z x : I → S2) : pw S z x i = z i :=
  Finset.piecewise_eq_of_mem S z x h

theorem pw_notMem {S : Finset I} {i : I} (h : i ∉ S) (z x : I → S2) : pw S z x i = x i :=
  Finset.piecewise_eq_of_notMem S z x h

theorem continuous_pw (S : Finset I) : Continuous fun p : (I → S2) × (I → S2) => pw S p.1 p.2 := by
  apply continuous_pi; intro i
  by_cases h : i ∈ S
  · simp only [pw_mem h]; fun_prop
  · simp only [pw_notMem h]; fun_prop

theorem continuous_pw' (S : Finset I) (z : I → S2) : Continuous (pw S z) :=
  (continuous_pw S).comp (continuous_const.prodMk continuous_id)

theorem measurePreserving_pw (S : Finset I) :
    MeasurePreserving (fun p : (I → S2) × (I → S2) => pw S p.1 p.2) ((piS I).prod (piS I)) (piS I) := by
  have hm : Measurable fun p : (I → S2) × (I → S2) => pw S p.1 p.2 := (continuous_pw S).measurable
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  have hpre : (fun p : (I → S2) × (I → S2) => pw S p.1 p.2) ⁻¹' Set.univ.pi A
      = (Set.univ.pi fun i => if i ∈ S then A i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then Set.univ else A i) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> by_cases hi : i ∈ S <;>
        simp_all [pw_mem, pw_notMem]
    · rintro ⟨h1, h2⟩ i
      have a := h1 i
      have b := h2 i
      by_cases hi : i ∈ S <;> simp_all [pw_mem, pw_notMem]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

theorem integral_pw (S : Finset I) {f : (I → S2) → ℝ} (hf : Continuous f) :
    ∫ z, (∫ x, f (pw S z x) ∂(piS I)) ∂(piS I) = ∫ x, f x ∂(piS I) := by
  have hmp := measurePreserving_pw S
  have hc : Continuous fun p : (I → S2) × (I → S2) => f (pw S p.1 p.2) := hf.comp (continuous_pw S)
  have hint : Integrable (fun p : (I → S2) × (I → S2) => f (pw S p.1 p.2))
      ((piS I).prod (piS I)) := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hc).isBounded.exists_norm_le
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)
  rw [← integral_prod _ hint]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem continuous_int {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → (I → S2) → ℝ}
    (hf : Continuous f.uncurry) : Continuous fun z => ∫ x, f z x ∂(piS I) := by
  have := continuous_parametric_integral_of_continuous (μ := piS I) hf isCompact_univ
  simpa only [Measure.restrict_univ] using this

/-- Conditional mean, given the coordinates in `S`. -/
def Cx (V F : (I → S2) → ℝ) (S : Finset I) (z : I → S2) : ℝ :=
  Ex (fun x => V (pw S z x)) fun x => F (pw S z x)

theorem continuous_Cx {V F : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) (S : Finset I) :
    Continuous (Cx V F S) := by
  have h1 : Continuous fun p : (I → S2) × (I → S2) => Real.exp (V (pw S p.1 p.2)) :=
    (hV.comp (continuous_pw S)).rexp
  have h2 : Continuous fun p : (I → S2) × (I → S2) => F (pw S p.1 p.2) := hF.comp (continuous_pw S)
  exact (continuous_int (h2.mul h1)).div (continuous_int h1) fun z =>
    (pf_pos (hV.comp (continuous_pw' S z))).ne'

theorem pw_pw (S : Finset I) (z x y : I → S2) : pw S (pw S z x) y = pw S z y := by
  funext i; by_cases h : i ∈ S
  · simp [pw_mem h]
  · simp [pw_notMem h]

theorem Cx_pw (V F : (I → S2) → ℝ) (S : Finset I) (z x : I → S2) :
    Cx V F S (pw S z x) = Cx V F S z := by unfold Cx; simp only [pw_pw]

/-- **Conditioning on the coordinates in `S`**, with a factor that depends only on them. -/
theorem Ex_tower_mul {V F H : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F)
    (hH : Continuous H) (S : Finset I) (hHS : ∀ z x, H (pw S z x) = H z) :
    Ex V (fun x => H x * F x) = Ex V fun z => H z * Cx V F S z := by
  unfold Ex
  congr 1
  beta_reduce
  rw [← integral_pw S (cmE (F := fun x => H x * F x) (hH.mul hF) hV),
    ← integral_pw S (cmE (F := fun x => H x * Cx V F S x) (hH.mul (continuous_Cx hV hF S)) hV)]
  congr 1; funext z
  simp only [hHS, Cx_pw, mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  congr 1
  exact (div_mul_cancel₀ _ (pf_pos (hV.comp (continuous_pw' S z))).ne').symm

theorem Ex_tower {V F : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) (S : Finset I) :
    Ex V F = Ex V (Cx V F S) := by
  have := Ex_tower_mul hV hF (H := fun _ => 1) continuous_const S fun _ _ => rfl
  simpa only [one_mul] using this

theorem continuous_sm {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {φ : X → ℍ[ℝ]} (hφ : Continuous φ) {f : X → S2 → ℝ}
    (hf : Continuous f.uncurry) : Continuous fun x => sm (φ x) (f x) := by
  have cq := continuous_qt
  have h1 : Continuous fun p : X × S2 => Real.exp ⟪φ p.1, qt p.2⟫_ℝ := by fun_prop
  have h2 : Continuous fun p : X × S2 => f p.1 p.2 * Real.exp ⟪φ p.1, qt p.2⟫_ℝ := hf.mul h1
  have i1 := continuous_parametric_integral_of_continuous (μ := sig)
    (f := fun x s => f x s * Real.exp ⟪φ x, qt s⟫_ℝ) h2 isCompact_univ
  have i2 := continuous_parametric_integral_of_continuous (μ := sig)
    (f := fun x s => 1 * Real.exp ⟪φ x, qt s⟫_ℝ)
    (by simpa only [one_mul, uncurry_def] using h1) isCompact_univ
  simp only [Measure.restrict_univ] at i1 i2
  exact i1.div i2 fun x => (Z_pos (φ x)).ne'

/-- Resampling the coordinate `i` in the field `φ`. -/
def Rs (φ : (I → S2) → ℍ[ℝ]) (i : I) (F : (I → S2) → ℝ) (x : I → S2) : ℝ :=
  sm (φ x) fun s => F (update x i s)

theorem continuous_Rs {φ : (I → S2) → ℍ[ℝ]} (hφ : Continuous φ) (i : I) {F : (I → S2) → ℝ}
    (hF : Continuous F) : Continuous (Rs φ i F) :=
  continuous_sm hφ (hF.comp (continuous_fst.update i continuous_snd))

theorem Ex_site {V F : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) {i : I}
    {φ : (I → S2) → ℍ[ℝ]} (hφ : Continuous φ) (hi : ∀ x s, φ (update x i s) = φ x)
    {k : (I → S2) → ℝ} (hk : ∀ x s, V (update x i s) = k x + ⟪φ x, qt s⟫_ℝ) :
    Ex V F = Ex V (Rs φ i F) := by
  unfold Ex
  congr 1
  rw [← integral_resample sig i (cmE hF hV),
    ← integral_resample sig i (cmE (continuous_Rs hφ i hF) hV)]
  congr 1; funext x
  have e : ∀ s, Rs φ i F (update x i s) = Rs φ i F x := fun s => by
    unfold Rs; simp only [hi, update_idem]
  simp only [e, hk, Real.exp_add]
  rw [integral_const_mul, integral_const_mul]
  have e1 : ∫ s, F (update x i s) * (Real.exp (k x) * Real.exp ⟪φ x, qt s⟫_ℝ) ∂sig
      = Real.exp (k x) * vN (φ x) fun s => F (update x i s) := by
    unfold vN; rw [← integral_const_mul]; congr 1; funext s; ring
  have e2 : ∫ s, Real.exp ⟪φ x, qt s⟫_ℝ ∂sig = vN (φ x) fun _ => 1 := by unfold vN; simp
  rw [e1, e2]
  unfold Rs sm
  have := (Z_pos (φ x)).ne'
  field_simp

/-- The element `-1` of SU(2). -/
def mI : S2 := Classical.choose (exists_qt (q := -1) (by simp))

theorem qt_mI (s : S2) : qt (mI * s) = -qt s := by
  rw [qt_mul, show qt mI = -1 from Classical.choose_spec (exists_qt (q := -1) (by simp))]; simp

/-- Change of sign of every link. -/
def ng (x : I → S2) : I → S2 := fun i => mI * x i

theorem continuous_ng : Continuous (ng : (I → S2) → I → S2) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem Ex_neg {V F : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) :
    Ex (fun x => V (ng x)) (fun x => F (ng x)) = Ex V F := by
  have hmp : MeasurePreserving (ng : (I → S2) → I → S2) (piS I) (piS I) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_mul_left sig mI
  have key : ∀ {f : (I → S2) → ℝ}, Continuous f → ∫ x, f (ng x) ∂(piS I) = ∫ x, f x ∂(piS I) := by
    intro f hf
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  unfold Ex
  rw [← key (f := fun x => Real.exp (V x)) hV.rexp, ← key (cmE hF hV)]

/-- Telescoping. -/
theorem lip_tele {F : (I → S2) → ℝ} {δ : I → ℝ} (h : LipBound dq F δ) (x y : I → S2) :
    |F x - F y| ≤ ∑ i, δ i * dq (x i) (y i) := by
  have key : ∀ S : Finset I, |F (pw S x y) - F y| ≤ ∑ i ∈ S, δ i * dq (x i) (y i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [pw]
    | insert i S hi ih =>
      have e : pw (insert i S) x y = update (pw S x y) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [pw_mem]
        · rw [update_of_ne hj]
          by_cases hjS : j ∈ S
          · rw [pw_mem hjS, pw_mem (Finset.mem_insert_of_mem hjS)]
          · rw [pw_notMem hjS, pw_notMem (by simp [hj, hjS])]
      have h1 := h (pw S x y) i (x i)
      rw [← e, pw_notMem hi] at h1
      rw [Finset.sum_insert hi]
      exact (abs_sub_le _ _ _).trans (add_le_add h1 ih)
  have := key Finset.univ
  rwa [show pw Finset.univ x y = x from funext fun i => pw_mem (Finset.mem_univ i) _ _] at this

end YangMills.TrackSD
