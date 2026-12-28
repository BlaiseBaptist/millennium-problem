import YangMills.TrackD.Cov
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# Track D (ii): from smooth to chordal-Lipschitz functions

`moll f n x = I_n⁻¹ ∫ f(g) (1 + ⟨g,x⟩)^n dσ(g)` is `C¹` on ℍ, inherits the Lipschitz and
oscillation bounds of `f` on S³, and converges to `f`. This gives `cov_lip`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackD

/-- Chordal 1-Lipschitz functions on SU(2). -/
def Lip1 (f : S2 → ℝ) : Prop := ∀ s t, |f s - f t| ≤ dq s t

theorem Lip1.continuous {f : S2 → ℝ} (h : Lip1 f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s => dq s t) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s => dq s t := (continuous_qt.sub continuous_const).norm
    have h1 := this.tendsto t
    simpa [dq] using h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => h s t) h0

/-- Peak normalization. -/
def pkI (n : ℕ) : ℝ := ∫ g : S2, (1 + (qt g).re) ^ n ∂sig

theorem inner_mul_left_unit {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (x y : ℍ[ℝ]) :
    ⟪p * x, p * y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', normSq_eq_norm_mul_self, hp, one_mul]
  simp only [inner_eq, re_mul, imI_mul, imJ_mul, imK_mul]
  linear_combination (x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) * h

theorem inner_one_left (x : ℍ[ℝ]) : ⟪x, (1 : ℍ[ℝ])⟫_ℝ = x.re := by simp [inner_eq]

theorem weight_nonneg (g U : S2) : 0 ≤ 1 + ⟪qt g, qt U⟫_ℝ := by
  have := abs_inner_qt_le (qt g) U
  rw [norm_qt] at this
  linarith [(abs_le.1 this).1]

theorem pkI_eq (n : ℕ) (U : S2) : ∫ g, (1 + ⟪qt g, qt U⟫_ℝ) ^ n ∂sig = pkI n := by
  have h := integral_left (fun x => (1 + ⟪x, qt U⟫_ℝ) ^ n) (norm_qt U)
  rw [← h]
  unfold pkI
  congr 1; funext g
  have := inner_mul_left_unit (norm_qt U) (qt g) 1
  rw [mul_one] at this
  rw [this, inner_one_left]

theorem pkI_pos (n : ℕ) : 0 < pkI n := by
  have cq := continuous_qt
  have hc : Continuous fun g : S2 => (1 + ⟪qt g, qt 1⟫_ℝ) ^ n := by fun_prop
  rw [← pkI_eq n 1]
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : S2))
    (HasCompactSupport.of_compactSpace _)
  · intro g; exact pow_nonneg (weight_nonneg g 1) n
  · rw [qt_one, inner_one_left]; norm_num

/-- The mollified function. -/
def moll (f : S2 → ℝ) (n : ℕ) (x : ℍ[ℝ]) : ℝ :=
  (pkI n)⁻¹ * ∫ g, f g * (1 + ⟪qt g, x⟫_ℝ) ^ n ∂sig

theorem contDiff_moll {f : S2 → ℝ} (hf : Continuous f) (n : ℕ) : ContDiff ℝ 1 (moll f n) := by
  have cq := continuous_qt
  apply contDiff_const.mul
  let F' := fun (x : ℍ[ℝ]) (g : S2) =>
    (f g * (n * (1 + ⟪qt g, x⟫_ℝ) ^ (n - 1))) • innerSL ℝ (qt g)
  have cF' : Continuous fun p : ℍ[ℝ] × S2 => F' p.1 p.2 := by
    have : Continuous fun p : ℍ[ℝ] × S2 => innerSL ℝ (qt p.2) :=
      (innerSL ℝ).continuous.comp (cq.comp continuous_snd)
    exact (by fun_prop : Continuous fun p : ℍ[ℝ] × S2 =>
      f p.2 * (n * (1 + ⟪qt p.2, p.1⟫_ℝ) ^ (n - 1))).smul this
  have cs : Continuous fun p : ℍ[ℝ] × S2 =>
      |f p.2 * (n * (1 + ⟪qt p.2, p.1⟫_ℝ) ^ (n - 1))| := by fun_prop
  have hb : ∀ x : ℍ[ℝ], ∃ C : ℝ, ∀ y ∈ Metric.ball x 1, ∀ g, ‖F' y g‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (((isCompact_closedBall x 1).prod
      (isCompact_univ (X := S2))).image cs).bddAbove
    refine ⟨C, fun y hy g => ?_⟩
    have h1 := hC ⟨(y, g), ⟨Metric.ball_subset_closedBall hy, trivial⟩, rfl⟩
    refine le_trans (le_of_eq ?_) h1
    refine (norm_smul _ _).trans ?_
    have h2 : ‖innerSL ℝ (qt g)‖ = 1 := (innerSL_apply_norm _ (qt g)).trans (norm_qt g)
    exact (congrArg _ h2).trans (mul_one _)
  have hd : ∀ x, HasFDerivAt (fun x => ∫ g, f g * (1 + ⟪qt g, x⟫_ℝ) ^ n ∂sig)
      (∫ g, F' x g ∂sig) x := by
    intro x
    obtain ⟨C, hC⟩ := hb x
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
      (Metric.ball_mem_nhds x one_pos)
    · exact Eventually.of_forall fun y => (by fun_prop :
        Continuous fun g : S2 => f g * (1 + ⟪qt g, y⟫_ℝ) ^ n).aestronglyMeasurable
    · exact intg (by fun_prop)
    · exact (cF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun g y hy =>
        hC y hy g
    · exact integrable_const _
    · refine Eventually.of_forall fun g y _ => ?_
      have h1 := (((hasFDerivAt_inner (qt g) y).const_add 1).pow n).const_mul (f g)
      refine h1.congr_fderiv ?_
      ext v
      simp [F']; ring
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun x => ∫ g, f g * (1 + ⟪qt g, x⟫_ℝ) ^ n ∂sig) = fun x => ∫ g, F' x g ∂sig
    from funext fun x => (hd x).fderiv]
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC⟩ := hb x
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun y =>
      (cF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    exact Eventually.of_forall fun g =>
      hC y hy g
  · exact integrable_const _
  · exact Eventually.of_forall fun g =>
      (cF'.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem moll_shift {f : S2 → ℝ} (n : ℕ) (P U : S2) :
    moll f n (qt P * qt U) = moll (fun g => f (P * g)) n (qt U) := by
  unfold moll
  congr 1
  have h := integral_mul_left_eq_self (μ := sig)
    (fun g => f g * (1 + ⟪qt g, qt P * qt U⟫_ℝ) ^ n) P
  rw [← h]
  congr 1; funext g
  rw [qt_mul, inner_mul_left_unit (norm_qt P)]

/-- Mollification contracts the sup distance on S³. -/
theorem moll_sub_le {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) {C : ℝ}
    (h : ∀ s, |f s - g s| ≤ C) (n : ℕ) (U : S2) : |moll f n (qt U) - moll g n (qt U)| ≤ C := by
  have cq := continuous_qt
  have e : moll f n (qt U) - moll g n (qt U)
      = (pkI n)⁻¹ * ∫ s, (f s - g s) * (1 + ⟪qt s, qt U⟫_ℝ) ^ n ∂sig := by
    unfold moll
    rw [← mul_sub, ← integral_sub (intg (by fun_prop)) (intg (by fun_prop))]
    congr 2; funext s; ring
  have h1 : |∫ s, (f s - g s) * (1 + ⟪qt s, qt U⟫_ℝ) ^ n ∂sig| ≤ C * pkI n := by
    rw [← pkI_eq n U, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono (intg (by fun_prop)) (intg (by fun_prop))
    intro s
    have hw := pow_nonneg (weight_nonneg s U) n
    simp only [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (h s) hw
  rw [e, abs_mul, abs_of_pos (inv_pos.2 (pkI_pos n)), inv_mul_le_iff₀ (pkI_pos n)]
  linarith

theorem moll_const (r : ℝ) (n : ℕ) (U : S2) : moll (fun _ => r) n (qt U) = r := by
  unfold moll
  rw [integral_const_mul, pkI_eq]
  field_simp [(pkI_pos n).ne']

theorem norm_circle_sub_le (n : ℍ[ℝ]) (hn : ‖n‖ = 1) (hr : n.re = 0) (t : ℝ) :
    ‖(Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n - 1‖ ≤ |t| := by
  have h1 := norm_circle hn hr t
  have h2 := @norm_sub_sq_real _ _ _ ((Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n) 1
  rw [h1, inner_one_left, norm_one] at h2
  simp only [re_add, re_smul, re_one, smul_eq_mul, hr, mul_zero, add_zero, mul_one] at h2
  have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
  apply abs_le_of_sq_le_sq' _ (abs_nonneg t) |>.2
  rw [sq_abs, h2]; linarith

/-- Tangential gradient of the mollification of a chordal 1-Lipschitz function. -/
theorem moll_grad {f : S2 → ℝ} (hf : Lip1 f) (n : ℕ) (U : S2) (v : ℍ[ℝ])
    (hv : ⟪qt U, v⟫_ℝ = 0) : |fderiv ℝ (moll f n) (qt U) v| ≤ ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 h0
  set m : ℍ[ℝ] := ‖v‖⁻¹ • (v * star (qt U)) with hm
  have hmn : ‖m‖ = 1 := by
    rw [hm, norm_smul, norm_mul, Quaternion.norm_star, norm_qt, mul_one, norm_inv, norm_norm,
      inv_mul_cancel₀ hvn.ne']
  have hmr : m.re = 0 := by
    rw [hm, re_smul, re_mul_star, real_inner_comm, hv, smul_zero]
  have hmu : m * qt U = ‖v‖⁻¹ • v := by
    rw [hm, smul_mul_assoc, mul_assoc, Quaternion.star_mul_self, normSq_qt]; simp
  have hd := (((contDiff_moll hf.continuous n).differentiable one_ne_zero
    (((Real.cos 0 : ℝ) • (1 : ℍ[ℝ]) + (Real.sin 0 : ℝ) • m) * qt U)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_circle m (qt U) 0)
  have hb := hd.le_of_lip' (C := 1) zero_le_one (Eventually.of_forall fun t => by
    obtain ⟨P, hP⟩ := exists_qt (norm_circle hmn hmr t)
    have h1 := moll_sub_le (f := fun g => f (P * g)) (g := f)
      (hf.continuous.comp (continuous_const.mul continuous_id)) hf.continuous
      (C := ‖qt P - 1‖) (fun s => by
        refine (hf _ _).trans (le_of_eq ?_)
        unfold dq
        rw [qt_mul, show qt P * qt s - qt s = (qt P - 1) * qt s by rw [sub_mul, one_mul],
          norm_mul, norm_qt, mul_one]) n U
    rw [← moll_shift, hP] at h1
    have h2 := norm_circle_sub_le m hmn hmr t
    simp only [Function.comp_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      one_mul, sub_zero, Real.norm_eq_abs]
    exact h1.trans h2)
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, one_mul, neg_zero,
    zero_add, hmu, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm] at hb
  rwa [inv_mul_le_iff₀ hvn, mul_one] at hb

theorem moll_tendsto {f : S2 → ℝ} (hf : Continuous f) (U : S2) :
    Tendsto (fun n => moll f n (qt U)) atTop (𝓝 (f U)) := by
  have cq := continuous_qt
  haveI : TopologicalSpace.MetrizableSpace S2 :=
    (continuous_qt.isClosedEmbedding qt_injective).isEmbedding.metrizableSpace
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := sig) (s := Set.univ) (x₀ := U) (c := fun g : S2 => 1 + ⟪qt g, qt U⟫_ℝ) (g := f)
    isCompact_univ (by fun_prop) (by
      intro y _ hy
      have h1 : ⟪qt U, qt U⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_qt]; norm_num
      have h2 : ⟪qt y, qt U⟫_ℝ < 1 := by
        have h3 := @norm_sub_sq_real _ _ _ (qt y) (qt U)
        rw [norm_qt, norm_qt] at h3
        have : 0 < ‖qt y - qt U‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hy (qt_injective h))
        nlinarith
      simp only [h1]; linarith)
    (fun x _ => weight_nonneg x U)
    (by rw [real_inner_self_eq_norm_sq, norm_qt]; norm_num) (by simp) hf.continuousOn
  simp only [Measure.restrict_univ, pkI_eq, smul_eq_mul] at h
  refine h.congr fun n => ?_
  unfold moll
  congr 1; congr 1; funext g; ring

end YangMills.TrackD
