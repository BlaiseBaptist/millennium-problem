import YangMills.TrackD.Quat

/-!
# Track D (ii): integration by parts on S³ from the invariance of Haar measure

For `H : ℍ → ℝ` of class `C¹` and `w ∈ ℍ`,
`∫ DH(u)[w − ⟨w,u⟩u] dσ(u) = 3 ∫ H(u) ⟨w,u⟩ dσ(u)`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackD

theorem inner_eq (a b : ℍ[ℝ]) :
    ⟪a, b⟫_ℝ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp

/-- Unit quaternions on the circle through `1` and a unit imaginary `n`. -/
theorem norm_circle {n : ℍ[ℝ]} (hn : ‖n‖ = 1) (hr : n.re = 0) (t : ℝ) :
    ‖(Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n‖ = 1 := by
  have h1 : n.re ^ 2 + n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', normSq_eq_norm_mul_self, hn, one_mul]
  have h2 := Real.sin_sq_add_cos_sq t
  have : ‖(Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n‖ ^ 2 = 1 := by
    rw [sq, ← normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [re_add, re_smul, re_one, imI_add, imI_smul, imI_one, imJ_add, imJ_smul, imJ_one,
      imK_add, imK_smul, imK_one, smul_eq_mul, hr] at *
    linear_combination h2 + Real.sin t ^ 2 * h1
  nlinarith [norm_nonneg ((Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n)]

theorem hasDerivAt_circle (n u : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n) * u)
      (((-Real.sin t : ℝ) • (1 : ℍ[ℝ]) + (Real.cos t : ℝ) • n) * u) t :=
  (((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)).mul_const u

/-- Left-invariant derivatives integrate to zero. -/
theorem integral_rot {H : ℍ[ℝ] → ℝ} (hH : ContDiff ℝ 1 H) {n : ℍ[ℝ]} (hn : ‖n‖ = 1)
    (hr : n.re = 0) : ∫ U, fderiv ℝ H (qt U) (n * qt U) ∂sig = 0 := by
  let c : ℝ → ℍ[ℝ] := fun t => (Real.cos t : ℝ) • (1 : ℍ[ℝ]) + (Real.sin t : ℝ) • n
  let c' : ℝ → ℍ[ℝ] := fun t => (-Real.sin t : ℝ) • (1 : ℍ[ℝ]) + (Real.cos t : ℝ) • n
  have hc : Continuous c := by fun_prop
  have hc' : Continuous c' := by fun_prop
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  let F' : ℝ → S2 → ℝ := fun t U => fderiv ℝ H (c t * qt U) (c' t * qt U)
  have hF' : Continuous fun p : ℝ × S2 => F' p.1 p.2 :=
    (hD.comp ((hc.comp continuous_fst).mul (continuous_qt.comp continuous_snd))).clm_apply
      ((hc'.comp continuous_fst).mul (continuous_qt.comp continuous_snd))
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := S2))).image hF').isBounded.exists_norm_le
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sig) (x₀ := (0 : ℝ))
    (F := fun t U => H (c t * qt U)) (F' := F') (s := Metric.ball 0 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t =>
      (hH.continuous.comp (continuous_const.mul continuous_qt)).aestronglyMeasurable)
    (intg (hH.continuous.comp (continuous_const.mul continuous_qt)))
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t ht => hC _ ⟨(t, U), ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      exact ⟨ht.1.le, ht.2.le⟩, trivial⟩, rfl⟩)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U t _ =>
      ((hH.differentiable one_ne_zero (c t * qt U)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_circle n (qt U) t)))).2
  have hconst : (fun t => ∫ U, H (c t * qt U) ∂sig) = fun _ => ∫ U, H (qt U) ∂sig := by
    funext t; exact integral_left H (norm_circle hn hr t)
  rw [hconst] at key
  have h0 := key.unique (hasDerivAt_const _ _)
  have e : F' 0 = fun U => fderiv ℝ H (qt U) (n * qt U) := by
    funext U; simp [F', c, c']
  rw [e] at h0
  exact h0

theorem frame_sum (w u : ℍ[ℝ]) (hu : normSq u = 1) :
    ⟪w, qi * u⟫_ℝ • (qi * u) + ⟪w, qj * u⟫_ℝ • (qj * u) + ⟪w, qk * u⟫_ℝ • (qk * u)
      = w - ⟪w, u⟫_ℝ • u := by
  rw [Quaternion.normSq_def'] at hu
  simp only [inner_eq]
  ext <;> simp [qi, qj, qk]
  · linear_combination (w.re) * hu
  · linear_combination (w.imI) * hu
  · linear_combination (w.imJ) * hu
  · linear_combination (w.imK) * hu

/-- **Integration by parts on S³.** -/
theorem ibp {H : ℍ[ℝ] → ℝ} (hH : ContDiff ℝ 1 H) (w : ℍ[ℝ]) :
    ∫ U, fderiv ℝ H (qt U) (w - ⟪w, qt U⟫_ℝ • qt U) ∂sig = 3 * ∫ U, H (qt U) * ⟪w, qt U⟫_ℝ ∂sig := by
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have cq := continuous_qt
  have cv : ∀ n : ℍ[ℝ], Continuous fun U : S2 => ⟪w, n * qt U⟫_ℝ • (n * qt U) := by
    intro n; fun_prop
  have one : ∀ n : ℍ[ℝ], ‖n‖ = 1 → n.re = 0 → n * n = -1 →
      ∫ U, fderiv ℝ H (qt U) (⟪w, n * qt U⟫_ℝ • (n * qt U)) ∂sig
        = ∫ U, H (qt U) * ⟪w, qt U⟫_ℝ ∂sig := by
    intro n hn hr hnn
    have hG : ContDiff ℝ 1 fun u : ℍ[ℝ] => H u * ⟪w, n * u⟫_ℝ :=
      hH.mul (contDiff_const.inner ℝ (contDiff_const.mul contDiff_id))
    have h := integral_rot hG hn hr
    have e : ∀ u : ℍ[ℝ], fderiv ℝ (fun u : ℍ[ℝ] => H u * ⟪w, n * u⟫_ℝ) u (n * u)
        = fderiv ℝ H u (⟪w, n * u⟫_ℝ • (n * u)) - H u * ⟪w, u⟫_ℝ := by
      intro u
      let L : ℍ[ℝ] →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] n)
      have h1 : HasFDerivAt (fun u : ℍ[ℝ] => ⟪w, n * u⟫_ℝ) L u := L.hasFDerivAt
      have h2 := (hH.differentiable one_ne_zero u).hasFDerivAt.fun_mul h1
      rw [h2.fderiv]
      have h3 : n * (n * u) = -u := by rw [← mul_assoc, hnn, neg_one_mul]
      simp [L, h3, inner_neg_right]
      ring
    simp only [e] at h
    rw [integral_sub, sub_eq_zero] at h
    · exact h
    · exact intg ((hD.comp continuous_qt).clm_apply
        (cv n))
    · exact intg ((hH.continuous.comp continuous_qt).mul (continuous_const.inner continuous_qt))
  have ni : ∀ n : ℍ[ℝ], normSq n = 1 → ‖n‖ = 1 := fun n h => by
    rw [normSq_eq_norm_mul_self] at h; nlinarith [norm_nonneg n]
  have hi := one qi (ni _ (by rw [Quaternion.normSq_def']; simp [qi])) rfl
    (by ext <;> simp [qi])
  have hj := one qj (ni _ (by rw [Quaternion.normSq_def']; simp [qj])) rfl
    (by ext <;> simp [qj])
  have hk := one qk (ni _ (by rw [Quaternion.normSq_def']; simp [qk])) rfl
    (by ext <;> simp [qk])
  have ci : ∀ n : ℍ[ℝ], Integrable
      (fun U => fderiv ℝ H (qt U) (⟪w, n * qt U⟫_ℝ • (n * qt U))) sig := fun n =>
    intg ((hD.comp continuous_qt).clm_apply
        (cv n))
  calc ∫ U, fderiv ℝ H (qt U) (w - ⟪w, qt U⟫_ℝ • qt U) ∂sig
      = ∫ U, (fderiv ℝ H (qt U) (⟪w, qi * qt U⟫_ℝ • (qi * qt U))
          + fderiv ℝ H (qt U) (⟪w, qj * qt U⟫_ℝ • (qj * qt U)))
          + fderiv ℝ H (qt U) (⟪w, qk * qt U⟫_ℝ • (qk * qt U)) ∂sig := by
        congr 1; funext U
        rw [← map_add, ← map_add, frame_sum w (qt U) (normSq_qt U)]
    _ = 3 * ∫ U, H (qt U) * ⟪w, qt U⟫_ℝ ∂sig := by
        have h12 : Integrable (fun U => fderiv ℝ H (qt U) (⟪w, qi * qt U⟫_ℝ • (qi * qt U))
          + fderiv ℝ H (qt U) (⟪w, qj * qt U⟫_ℝ • (qj * qt U))) sig := (ci qi).add (ci qj)
        rw [integral_add h12 (ci qk), integral_add (ci qi) (ci qj), hi, hj, hk]
        ring

end YangMills.TrackD
