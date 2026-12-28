import YangMills.TrackSD.Gibbs
import YangMills.TrackCA.Ball

/-!
# Track BK (1): moving one spin from the sphere into the ball

A Gibbs density `exp (k x + ⟨φ x, x_i⟩)` on copies of S³ is scaled at the link `i`: the field becomes
`r φ`, `0 ≤ r ≤ 1`. The divergence theorem in the ball then turns a factor `⟨v, x_i⟩` into
`⟨v, φ⟩`, exactly. So a mean at `r = 1` is an integral over `r` of means that are linear in the field,
with weights `Z(r)/Z(1) ≤ 1` (`fluxB`, `quadB`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Differentiation under the integral on a compact product. -/
theorem hasDerivAt_int {f g : ℝ → (I → S2) → ℝ} (hg : Continuous g.uncurry)
    (hf : ∀ r, Continuous (f r)) (h : ∀ x r, HasDerivAt (fun r => f r x) (g r x) r) (r : ℝ) :
    HasDerivAt (fun r => ∫ x, f r x ∂(piS I)) (∫ x, g r x ∂(piS I)) r := by
  obtain ⟨C, hC⟩ := (((isCompact_closedBall r 1).prod
    (isCompact_univ (X := I → S2))).image hg).isBounded.exists_norm_le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := piS I) (x₀ := r)
    (F := f) (F' := g) (s := Metric.ball r 1) (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (intgP (hf r))
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hC _ ⟨(s, x), ⟨Metric.ball_subset_closedBall hs, trivial⟩, rfl⟩)
    (integrable_const _) (Filter.Eventually.of_forall fun x s _ => h x s)).2

theorem continuous_sigint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → S2 → ℝ} (hf : Continuous f.uncurry) :
    Continuous fun z => ∫ s, f z s ∂sig := by
  have := continuous_parametric_integral_of_continuous (μ := sig) hf isCompact_univ
  simpa only [Measure.restrict_univ] using this

/-- Independence of the coordinate `i`. -/
def Ind {α : Type*} (i : I) (f : (I → S2) → α) : Prop := ∀ x s, f (update x i s) = f x

/-- The data at one link. -/
structure Loc (i : I) (k α : (I → S2) → ℝ) (φ γ v : (I → S2) → ℍ[ℝ]) : Prop where
  ck : Continuous k
  cα : Continuous α
  cφ : Continuous φ
  cγ : Continuous γ
  cv : Continuous v
  ik : Ind i k
  iα : Ind i α
  iφ : Ind i φ
  iγ : Ind i γ
  iv : Ind i v

/-- Scaled energy. -/
def Vr (i : I) (k : (I → S2) → ℝ) (φ : (I → S2) → ℍ[ℝ]) (r : ℝ) (x : I → S2) : ℝ :=
  k x + r * ⟪φ x, qt (x i)⟫_ℝ

variable {i : I} {k α : (I → S2) → ℝ} {φ γ v : (I → S2) → ℍ[ℝ]}

theorem cVr2 (h : Loc i k α φ γ v) : Continuous (Vr i k φ).uncurry := by
  have cq := continuous_qt
  have := h.ck; have := h.cφ
  unfold Vr uncurry
  have h1 : Continuous fun p : ℝ × (I → S2) => qt (p.2 i) := by fun_prop
  fun_prop

theorem cVr (h : Loc i k α φ γ v) (r : ℝ) : Continuous (Vr i k φ r) :=
  (cVr2 h).comp (continuous_const.prodMk continuous_id)

theorem cVr' {i : I} {k : (I → S2) → ℝ} {φ : (I → S2) → ℍ[ℝ]} (ck : Continuous k) (cφ : Continuous φ)
    (r : ℝ) : Continuous (Vr i k φ r) := by
  have cq := continuous_qt
  unfold Vr
  have h1 : Continuous fun p : I → S2 => qt (p i) := by fun_prop
  fun_prop

/-- Resampling in the integral. -/
theorem int_res (i : I) {f : (I → S2) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(piS I) = ∫ x, ∫ s, f (update x i s) ∂sig ∂(piS I) :=
  (integral_resample sig i hf).symm

/-- **The partition function grows with the radius.** -/
theorem Zr_mono (ck : Continuous k) (cφ : Continuous φ) (ik : Ind i k) (iφ : Ind i φ) {r r' : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ r') :
    ∫ x, Real.exp (Vr i k φ r x) ∂(piS I) ≤ ∫ x, Real.exp (Vr i k φ r' x) ∂(piS I) := by
  have cq := continuous_qt
  rw [int_res i (cVr' ck cφ r).rexp, int_res i (cVr' ck cφ r').rexp]
  have e : ∀ (t : ℝ) (x : I → S2), ∫ s, Real.exp (Vr i k φ t (update x i s)) ∂sig
      = Real.exp (k x) * ∫ s, Real.cosh (t * ⟪φ x, qt s⟫_ℝ) ∂sig := by
    intro t x
    unfold Vr
    simp only [ik x, iφ x, update_self, Real.exp_add]
    rw [integral_const_mul]
    congr 1
    have h := integral_even (H := fun u => Real.exp (t * ⟪φ x, u⟫_ℝ)) (by fun_prop)
    rw [h]
    congr 1; funext s
    rw [Real.cosh_eq, inner_neg_right, mul_neg]
  simp only [e]
  have cc : ∀ t : ℝ, Continuous fun x => Real.exp (k x) * ∫ s, Real.cosh (t * ⟪φ x, qt s⟫_ℝ) ∂sig := by
    intro t
    refine ck.rexp.mul (continuous_sigint (f := fun x s => Real.cosh (t * ⟪φ x, qt s⟫_ℝ)) ?_)
    have : Continuous fun p : (I → S2) × S2 => qt p.2 := cq.comp continuous_snd
    exact Real.continuous_cosh.comp (continuous_const.mul ((cφ.comp continuous_fst).inner this))
  refine integral_mono (intgP (cc r)) (intgP (cc r')) fun x => ?_
  refine mul_le_mul_of_nonneg_left (integral_mono (intg ?_) (intg ?_) fun s => ?_) (Real.exp_pos _).le
  · exact Real.continuous_cosh.comp (by fun_prop)
  · exact Real.continuous_cosh.comp (by fun_prop)
  · rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- **The flux identity.** -/
theorem hasDerivAt_J (h : Loc i k α φ γ v) (r : ℝ) :
    HasDerivAt (fun r => r ^ 3 * ∫ x, ⟪v x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
        * Real.exp (Vr i k φ r x) ∂(piS I))
      (r ^ 3 * ∫ x, (⟪v x, φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪v x, γ x⟫_ℝ)
        * Real.exp (Vr i k φ r x) ∂(piS I)) r := by
  have cq := continuous_qt
  obtain ⟨ck, cα, cφ, cγ, cv, ik, iα, iφ, iγ, iv⟩ := h
  have cqi : Continuous fun x : I → S2 => qt (x i) := by fun_prop
  have c3 : Continuous fun p : (ℝ × (I → S2)) × S2 => qt p.2 := cq.comp continuous_snd
  -- the integrand on the sphere
  let H : (I → S2) → ℍ[ℝ] → ℝ := fun x u => (α x + ⟪γ x, u⟫_ℝ) * Real.exp (k x + ⟪φ x, u⟫_ℝ)
  have hH : ∀ x, ContDiff ℝ 1 (H x) := fun x =>
    (contDiff_const.add (contDiff_inner_left _)).mul (contDiff_const.add (contDiff_inner_left _)).exp
  have hD : ∀ x u w, fderiv ℝ (H x) u w
      = (⟪v x, w⟫_ℝ * 0 + (⟪φ x, w⟫_ℝ * (α x + ⟪γ x, u⟫_ℝ) + ⟪γ x, w⟫_ℝ)) * Real.exp (k x + ⟪φ x, u⟫_ℝ) := by
    intro x u w
    have h1 := (hasFDerivAt_inner (γ x) u).const_add (α x)
    have h2 := ((hasFDerivAt_inner (φ x) u).const_add (k x)).exp
    rw [show fderiv ℝ (H x) u = _ from (h1.mul h2).fderiv]
    simp
    ring
  let f : ℝ → (I → S2) → ℝ := fun r x => r ^ 3 * ∫ s, H x (r • qt s) * ⟪v x, qt s⟫_ℝ ∂sig
  let g : ℝ → (I → S2) → ℝ := fun r x => r ^ 3 * ∫ s, fderiv ℝ (H x) (r • qt s) (v x) ∂sig
  have cg : Continuous g.uncurry := by
    refine (continuous_fst.pow 3).mul (continuous_sigint
      (f := fun (p : ℝ × (I → S2)) s => fderiv ℝ (H p.2) (p.1 • qt s) (v p.2)) ?_)
    simp only [uncurry_def, hD]
    fun_prop
  have cf : ∀ r, Continuous (f r) := by
    intro r
    refine continuous_const.mul (continuous_sigint
      (f := fun (x : I → S2) s => H x (r • qt s) * ⟪v x, qt s⟫_ℝ) ?_)
    have : Continuous fun p : (I → S2) × S2 => qt p.2 := cq.comp continuous_snd
    simp only [uncurry_def, H]
    fun_prop
  have key := hasDerivAt_int cg cf (fun x r => TrackCA.hasDerivAt_flux (hH x) (v x) r) r
  have e1 : ∀ r, ∫ x, f r x ∂(piS I) = r ^ 3 * ∫ x, ⟪v x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
        * Real.exp (Vr i k φ r x) ∂(piS I) := by
    intro r
    simp only [f]
    rw [integral_const_mul, int_res i (by
      have := cVr' (i := i) ck cφ r
      fun_prop : Continuous fun x => ⟪v x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
        * Real.exp (Vr i k φ r x))]
    congr 2; funext x; congr 1; funext s
    simp only [Vr, ik x, iα x, iφ x, iγ x, iv x, update_self, H, inner_smul_right]
    ring
  have e2 : ∫ x, g r x ∂(piS I) = r ^ 3 * ∫ x, (⟪v x, φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪v x, γ x⟫_ℝ)
        * Real.exp (Vr i k φ r x) ∂(piS I) := by
    simp only [g]
    rw [integral_const_mul, int_res i (by
      have := cVr' (i := i) ck cφ r
      fun_prop : Continuous fun x => (⟪v x, φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪v x, γ x⟫_ℝ)
        * Real.exp (Vr i k φ r x))]
    congr 2; funext x; congr 1; funext s
    rw [hD]
    simp only [Vr, ik x, iα x, iφ x, iγ x, iv x, update_self, inner_smul_right,
      real_inner_comm (φ x) (v x), real_inner_comm (γ x) (v x)]
    ring
  rw [← e2]
  exact key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (e1 r).symm)

/-! ### The trace part -/

/-- The standard basis of the quaternions. -/
def eb : Fin 4 → ℍ[ℝ] := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem norm_eb (j : Fin 4) : ‖eb j‖ = 1 := by
  have : ‖eb j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
    fin_cases j <;> simp [eb]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem sum_eb (x y : ℍ[ℝ]) : ∑ j, ⟪x, eb j⟫_ℝ * ⟪eb j, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [Fin.sum_univ_four, inner_eq, eb]
  simp

/-- Trace. -/
def trq (O : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℝ := ∑ j, ⟪O (eb j), eb j⟫_ℝ

theorem abs_trq_le (O : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : |trq O| ≤ 4 * ‖O‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j : Fin 4, ‖O‖ := Finset.sum_le_sum fun j _ => by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_eb, mul_one]
        have := O.le_opNorm (eb j)
        rwa [norm_eb, mul_one] at this
    _ = _ := by simp

set_option maxHeartbeats 1000000 in
/-- **The flux identity for a quadratic form.** -/
theorem hasDerivAt_Jq (h : Loc i k α φ γ v) (O : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (r : ℝ) :
    HasDerivAt (fun r => r ^ 4 * ∫ x, ⟪O (qt (x i)), qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
        * Real.exp (Vr i k φ r x) ∂(piS I))
      (r ^ 3 * ∫ x, (trq O * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
          + r * (⟪O (qt (x i)), φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪O (qt (x i)), γ x⟫_ℝ))
        * Real.exp (Vr i k φ r x) ∂(piS I)) r := by
  have cq := continuous_qt
  obtain ⟨ck, cα, cφ, cγ, cv, ik, iα, iφ, iγ, iv⟩ := h
  have cqi : Continuous fun x : I → S2 => qt (x i) := by fun_prop
  have c3 : Continuous fun p : (ℝ × (I → S2)) × S2 => qt p.2 := cq.comp continuous_snd
  let B : (I → S2) → ℍ[ℝ] → ℝ := fun x u => (α x + ⟪γ x, u⟫_ℝ) * Real.exp (k x + ⟪φ x, u⟫_ℝ)
  let H : Fin 4 → (I → S2) → ℍ[ℝ] → ℝ := fun j x u => ⟪O u, eb j⟫_ℝ * B x u
  have hO : ∀ j u, HasFDerivAt (fun u => ⟪O u, eb j⟫_ℝ) ((innerSL ℝ (eb j)).comp O) u := by
    intro j u
    have : (fun u => ⟪O u, eb j⟫_ℝ) = fun u => ((innerSL ℝ (eb j)).comp O) u := by
      funext u; simp [real_inner_comm]
    rw [this]; exact ((innerSL ℝ (eb j)).comp O).hasFDerivAt
  have hH : ∀ j x, ContDiff ℝ 1 (H j x) := fun j x => by
    refine ContDiff.mul ?_
      ((contDiff_const.add (contDiff_inner_left _)).mul (contDiff_const.add (contDiff_inner_left _)).exp)
    have : (fun u => ⟪O u, eb j⟫_ℝ) = fun u => ((innerSL ℝ (eb j)).comp O) u := by
      funext u; simp [real_inner_comm]
    rw [this]; exact ((innerSL ℝ (eb j)).comp O).contDiff
  have hD : ∀ j x u w, fderiv ℝ (H j x) u w
      = (⟪O w, eb j⟫_ℝ * (α x + ⟪γ x, u⟫_ℝ)
        + ⟪O u, eb j⟫_ℝ * (⟪φ x, w⟫_ℝ * (α x + ⟪γ x, u⟫_ℝ) + ⟪γ x, w⟫_ℝ)) * Real.exp (k x + ⟪φ x, u⟫_ℝ) := by
    intro j x u w
    have h1 := (hasFDerivAt_inner (γ x) u).const_add (α x)
    have h2 := ((hasFDerivAt_inner (φ x) u).const_add (k x)).exp
    rw [show fderiv ℝ (H j x) u = _ from ((hO j u).mul (h1.mul h2)).fderiv]
    simp [real_inner_comm (O w)]
    ring
  let f : Fin 4 → ℝ → (I → S2) → ℝ := fun j r x => r ^ 3 * ∫ s, H j x (r • qt s) * ⟪eb j, qt s⟫_ℝ ∂sig
  let g : Fin 4 → ℝ → (I → S2) → ℝ := fun j r x => r ^ 3 * ∫ s, fderiv ℝ (H j x) (r • qt s) (eb j) ∂sig
  have cg : ∀ j, Continuous (g j).uncurry := by
    intro j
    refine (continuous_fst.pow 3).mul (continuous_sigint
      (f := fun (p : ℝ × (I → S2)) s => fderiv ℝ (H j p.2) (p.1 • qt s) (eb j)) ?_)
    simp only [uncurry_def, hD]
    fun_prop
  have cfs : ∀ (j : Fin 4) (r : ℝ), Continuous fun p : (I → S2) × S2 => H j p.1 (r • qt p.2) * ⟪eb j, qt p.2⟫_ℝ := by
    intro j r
    have : Continuous fun p : (I → S2) × S2 => qt p.2 := cq.comp continuous_snd
    simp only [H, B]
    fun_prop
  have cf : ∀ j r, Continuous (f j r) := fun j r =>
    continuous_const.mul (continuous_sigint (f := fun (x : I → S2) s => H j x (r • qt s) * ⟪eb j, qt s⟫_ℝ)
      (cfs j r))
  have key := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hasDerivAt_int (cg j) (cf j)
    (fun x r => TrackCA.hasDerivAt_flux (hH j x) (eb j) r) r
  have e1 : ∀ r, ∑ j, ∫ x, f j r x ∂(piS I) = r ^ 4 * ∫ x, ⟪O (qt (x i)), qt (x i)⟫_ℝ
      * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) * Real.exp (Vr i k φ r x) ∂(piS I) := by
    intro r
    rw [← integral_finsetSum _ fun j _ => intgP (cf j r), int_res i (by
      have := cVr' (i := i) ck cφ r
      fun_prop : Continuous fun x => ⟪O (qt (x i)), qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
        * Real.exp (Vr i k φ r x)), ← integral_const_mul]
    congr 1; funext x
    simp only [f]
    have it : ∀ j ∈ Finset.univ, Integrable (fun s : S2 => H j x (r • qt s) * ⟪eb j, qt s⟫_ℝ) sig :=
      fun j _ => intg (by simp only [H, B]; fun_prop)
    rw [← Finset.mul_sum, ← integral_finsetSum _ it, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext s
    simp only [Vr, ik x, iα x, iφ x, iγ x, update_self, H, B, inner_smul_right, map_smul,
      real_inner_smul_left]
    rw [← sum_eb (O (qt s)) (qt s), Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ j, ∫ x, g j r x ∂(piS I) = r ^ 3 * ∫ x, (trq O * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
          + r * (⟪O (qt (x i)), φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪O (qt (x i)), γ x⟫_ℝ))
        * Real.exp (Vr i k φ r x) ∂(piS I) := by
    have ig : ∀ j ∈ Finset.univ, Integrable (fun x => g j r x) (piS I) :=
      fun j _ => intgP ((cg j).comp (Continuous.prodMk_right r))
    rw [← integral_finsetSum _ ig, int_res i (by
      have := cVr' (i := i) ck cφ r
      fun_prop : Continuous fun x => (trq O * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
          + r * (⟪O (qt (x i)), φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪O (qt (x i)), γ x⟫_ℝ))
        * Real.exp (Vr i k φ r x)), ← integral_const_mul]
    congr 1; funext x
    simp only [g]
    have it : ∀ j ∈ Finset.univ, Integrable (fun s : S2 => fderiv ℝ (H j x) (r • qt s) (eb j)) sig :=
      fun j _ => intg (by simp only [hD]; fun_prop)
    rw [← Finset.mul_sum, ← integral_finsetSum _ it]
    congr 2; funext s
    simp only [hD, Vr, ik x, iα x, iφ x, iγ x, update_self, inner_smul_right, map_smul,
      real_inner_smul_left]
    rw [← Finset.sum_mul]
    congr 1
    have a1 := sum_eb (O (qt s)) (φ x)
    have a2 := sum_eb (O (qt s)) (γ x)
    unfold trq
    rw [← a1, ← a2]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (eb j) (φ x), real_inner_comm (eb j) (γ x)]
    ring
  rw [← e2]
  exact key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (e1 r).symm)

/-! ### Bounds -/

theorem mvt01 {f f' B B' : ℝ → ℝ} {a : ℝ} (ha : a ≤ 1) (hf : ∀ r, HasDerivAt f (f' r) r)
    (hB : ∀ r, HasDerivAt B (B' r) r) (h0 : |f a| ≤ B a) (h : ∀ r, a ≤ r → r ≤ 1 → |f' r| ≤ B' r) :
    |f 1| ≤ B 1 := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := a) (b := 1) (f := f) (f' := f')
    (B := B) (B' := B') (fun r _ => (hf r).continuousAt.continuousWithinAt)
    (fun r _ => (hf r).hasDerivWithinAt) (by simpa using h0) hB
    (fun r hr => by simpa using h r hr.1 hr.2.le)
  simpa using this (Set.right_mem_Icc.2 ha)

theorem int_eq_Ex {V F : (I → S2) → ℝ} (hV : Continuous V) :
    ∫ x, F x * Real.exp (V x) ∂(piS I) = Ex V F * ∫ x, Real.exp (V x) ∂(piS I) := by
  unfold Ex; rw [div_mul_cancel₀ _ (pf_pos hV).ne']

/-- **Moving into the ball**: a bound at `r = 1` from bounds that are linear in the field. -/
theorem fluxB (h : Loc i k α φ γ v) {c0 c1 : ℝ}
    (hb : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (Vr i k φ r) (fun x => ⟪v x, φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
      + ⟪v x, γ x⟫_ℝ)| ≤ c0 + c1 * ((1 - r ^ 2) / 2)) :
    |Ex (Vr i k φ 1) (fun x => ⟪v x, qt (x i)⟫_ℝ * (α x + 1 * ⟪γ x, qt (x i)⟫_ℝ))| ≤ c0 / 4 + c1 / 24 := by
  set Z := fun r => ∫ x, Real.exp (Vr i k φ r x) ∂(piS I) with hZ
  have Zp : ∀ r, 0 < Z r := fun r => pf_pos (cVr h r)
  have key := mvt01 zero_le_one (hasDerivAt_J h)
    (B := fun r => Z 1 * (c0 * (r ^ 4 / 4) + c1 * (r ^ 4 / 8 - r ^ 6 / 12)))
    (B' := fun r => Z 1 * (r ^ 3 * (c0 + c1 * ((1 - r ^ 2) / 2))))
    (fun r => by
      have h4 := (hasDerivAt_pow 4 r)
      have h6 := (hasDerivAt_pow 6 r)
      have := (((h4.div_const 4).const_mul c0).add (((h4.div_const 8).sub (h6.div_const 12)).const_mul c1)).const_mul (Z 1)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun r h0 h1 => by
      rw [int_eq_Ex (cVr h r), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 3), abs_mul,
        abs_of_pos (Zp r)]
      have a1 := hb r h0 h1
      have a2 : Z r ≤ Z 1 := Zr_mono h.ck h.cφ h.ik h.iφ h0 h1
      have a3 := (abs_nonneg _).trans a1
      calc _ ≤ r ^ 3 * ((c0 + c1 * ((1 - r ^ 2) / 2)) * Z 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul a1 a2 (Zp r).le a3
        _ = _ := by ring)
  beta_reduce at key
  rw [one_pow, one_mul, int_eq_Ex (cVr h 1), abs_mul, abs_of_pos (Zp 1), mul_comm] at key
  have := le_of_mul_le_mul_left key (Zp 1)
  refine this.trans (le_of_eq ?_); norm_num; ring

/-- The same for a quadratic form in the spin. -/
theorem quadB (h : Loc i k α φ γ v) (O : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) {c0 c1 c2 d : ℝ}
    (hb : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (Vr i k φ r) (fun x => trq O * (α x + r * ⟪γ x, qt (x i)⟫_ℝ)
          + r * (⟪O (qt (x i)), φ x⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ) + ⟪O (qt (x i)), γ x⟫_ℝ))|
      ≤ d + c0 * ((1 - r ^ 2) / 2) + r ^ 2 * (c1 + c2 * ((1 - r ^ 2) / 2))) :
    |Ex (Vr i k φ 1) (fun x => ⟪O (qt (x i)), qt (x i)⟫_ℝ * (α x + 1 * ⟪γ x, qt (x i)⟫_ℝ))|
      ≤ d / 4 + c0 / 24 + c1 / 6 + c2 / 48 := by
  set Z := fun r => ∫ x, Real.exp (Vr i k φ r x) ∂(piS I) with hZ
  have Zp : ∀ r, 0 < Z r := fun r => pf_pos (cVr h r)
  have key := mvt01 zero_le_one (hasDerivAt_Jq h O)
    (B := fun r => Z 1 * (d * (r ^ 4 / 4) + c0 * (r ^ 4 / 8 - r ^ 6 / 12) + c1 * (r ^ 6 / 6)
      + c2 * (r ^ 6 / 12 - r ^ 8 / 16)))
    (B' := fun r => Z 1 * (r ^ 3 * (d + c0 * ((1 - r ^ 2) / 2) + r ^ 2 * (c1 + c2 * ((1 - r ^ 2) / 2)))))
    (fun r => by
      have h4 := (hasDerivAt_pow 4 r)
      have h6 := (hasDerivAt_pow 6 r)
      have h8 := (hasDerivAt_pow 8 r)
      have := ((((h4.div_const 4).const_mul d).add
        (((h4.div_const 8).sub (h6.div_const 12)).const_mul c0)).add
        ((h6.div_const 6).const_mul c1)).add (((h6.div_const 12).sub (h8.div_const 16)).const_mul c2)
      refine (this.const_mul (Z 1)).congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun r h0 h1 => by
      rw [int_eq_Ex (cVr h r), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 3), abs_mul,
        abs_of_pos (Zp r)]
      have a1 := hb r h0 h1
      have a2 : Z r ≤ Z 1 := Zr_mono h.ck h.cφ h.ik h.iφ h0 h1
      have a3 := (abs_nonneg _).trans a1
      calc _ ≤ r ^ 3 * ((d + c0 * ((1 - r ^ 2) / 2) + r ^ 2 * (c1 + c2 * ((1 - r ^ 2) / 2))) * Z 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul a1 a2 (Zp r).le a3
        _ = _ := by ring)
  beta_reduce at key
  rw [one_pow, one_mul, int_eq_Ex (cVr h 1), abs_mul, abs_of_pos (Zp 1), mul_comm] at key
  have := le_of_mul_le_mul_left key (Zp 1)
  refine this.trans (le_of_eq ?_); norm_num; ring

/-- Derivative in the radius of a mean. -/
theorem hasDerivAt_mean (h : Loc i k α φ γ v) (r : ℝ) :
    HasDerivAt (fun r => Ex (Vr i k φ r) fun x => α x + r * ⟪γ x, qt (x i)⟫_ℝ)
      (Ex (Vr i k φ r) (fun x => ⟪γ x, qt (x i)⟫_ℝ)
        + (Ex (Vr i k φ r) (fun x => ⟪φ x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ))
          - Ex (Vr i k φ r) (fun x => ⟪φ x, qt (x i)⟫_ℝ)
            * Ex (Vr i k φ r) fun x => α x + r * ⟪γ x, qt (x i)⟫_ℝ)) r := by
  have cq := continuous_qt
  obtain ⟨ck, cα, cφ, cγ, cv, ik, iα, iφ, iγ, iv⟩ := h
  have cqi : Continuous fun x : I → S2 => qt (x i) := by fun_prop
  have cV2 : Continuous fun p : ℝ × (I → S2) => Vr i k φ p.1 p.2 := by unfold Vr; fun_prop
  have cV : ∀ r, Continuous (Vr i k φ r) := cVr' ck cφ
  have dV : ∀ x r, HasDerivAt (fun r => Real.exp (Vr i k φ r x))
      (Real.exp (Vr i k φ r x) * ⟪φ x, qt (x i)⟫_ℝ) r := by
    intro x r
    unfold Vr
    simpa using (((hasDerivAt_id r).mul_const ⟪φ x, qt (x i)⟫_ℝ).const_add (k x)).exp
  have d0 := hasDerivAt_int (I := I) (f := fun r x => Real.exp (Vr i k φ r x))
    (g := fun r x => Real.exp (Vr i k φ r x) * ⟪φ x, qt (x i)⟫_ℝ)
    (by simp only [uncurry_def]; fun_prop) (fun r => (cV r).rexp) dV r
  have d1 := hasDerivAt_int (I := I)
    (f := fun r x => (α x + r * ⟪γ x, qt (x i)⟫_ℝ) * Real.exp (Vr i k φ r x))
    (g := fun r x => (⟪γ x, qt (x i)⟫_ℝ + ⟪φ x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ))
      * Real.exp (Vr i k φ r x))
    (by simp only [uncurry_def]; fun_prop) (fun r => by have := cV r; fun_prop) (fun x r => by
      have h1 := ((hasDerivAt_id r).mul_const ⟪γ x, qt (x i)⟫_ℝ).const_add (α x)
      refine (h1.mul (dV x r)).congr_deriv ?_
      simp only [id]; ring) r
  have hZ := (pf_pos (cV r)).ne'
  refine (d1.div d0 hZ).congr_deriv ?_
  have cVr := cV r
  rw [int_eq_Ex cVr, int_eq_Ex cVr, Ex_add cVr (by fun_prop) (by fun_prop)]
  have : ∫ x, Real.exp (Vr i k φ r x) * ⟪φ x, qt (x i)⟫_ℝ ∂(piS I)
      = Ex (Vr i k φ r) (fun x => ⟪φ x, qt (x i)⟫_ℝ) * ∫ x, Real.exp (Vr i k φ r x) ∂(piS I) := by
    rw [← int_eq_Ex cVr]; congr 1; funext x; ring
  rw [this]
  field_simp
  ring

/-- A mean moves by at most `K (1 - r²)/2` between the radii `r` and `1`. -/
theorem meanB (h : Loc i k α φ γ v) {K : ℝ}
    (hb : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (Vr i k φ r) (fun x => ⟪γ x, qt (x i)⟫_ℝ)
        + (Ex (Vr i k φ r) (fun x => ⟪φ x, qt (x i)⟫_ℝ * (α x + r * ⟪γ x, qt (x i)⟫_ℝ))
          - Ex (Vr i k φ r) (fun x => ⟪φ x, qt (x i)⟫_ℝ)
            * Ex (Vr i k φ r) fun x => α x + r * ⟪γ x, qt (x i)⟫_ℝ)| ≤ K * r) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) :
    |Ex (Vr i k φ r) (fun x => α x + r * ⟪γ x, qt (x i)⟫_ℝ)
      - Ex (Vr i k φ 1) (fun x => α x + 1 * ⟪γ x, qt (x i)⟫_ℝ)| ≤ K * ((1 - r ^ 2) / 2) := by
  have key := mvt01 h1 (fun t => (hasDerivAt_mean h t).sub_const
      (Ex (Vr i k φ r) fun x => α x + r * ⟪γ x, qt (x i)⟫_ℝ))
    (B := fun t => K * ((t ^ 2 - r ^ 2) / 2)) (B' := fun t => K * t)
    (fun t => by
      have := (((hasDerivAt_pow 2 t).sub_const (r ^ 2)).div_const 2).const_mul K
      refine this.congr_deriv ?_
      norm_num)
    (by simp) (fun t ht ht1 => hb t (h0.trans ht) ht1)
  rw [abs_sub_comm]
  simpa using key

end YangMills.TrackBK
