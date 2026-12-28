import YangMills.TrackD.Lip

/-!
# Track D (ii): Wasserstein sensitivity of the von Mises–Fisher law on S³

`sens`: for chordal 1-Lipschitz `f` and `|a|², |b|² ≤ 3`,
`|⟨f⟩_b − ⟨f⟩_a| ≤ (√3/6) |b − a|`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackD

/-- A continuous function on SU(2) with oscillation at most 2 is within 1 of a constant. -/
theorem exists_mid {f : S2 → ℝ} (hf : Lip1 f) : ∃ f0, ∀ s, |f s - f0| ≤ 1 := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set S2))
    ⟨1, trivial⟩ hf.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set S2))
    ⟨1, trivial⟩ hf.continuous.continuousOn
  refine ⟨(f p + f q) / 2, fun s => ?_⟩
  have h1 : f p ≤ f s := hp (Set.mem_univ s)
  have h2 : f s ≤ f q := hq (Set.mem_univ s)
  have h3 := (abs_le.1 ((hf q p).trans (dq_le_two q p))).2
  rw [abs_le]; constructor <;> linarith

theorem vN_moll_tendsto {f : S2 → ℝ} (hf : Lip1 f) (a : ℍ[ℝ]) {g : S2 → ℝ} (hg : Continuous g) :
    Tendsto (fun n => vN a fun U => moll f n (qt U) * g U) atTop (𝓝 (vN a fun U => f U * g U)) := by
  have cq := continuous_qt
  obtain ⟨f0, h0⟩ := exists_mid hf
  unfold vN
  apply tendsto_integral_of_dominated_convergence
    (fun U => (|f0| + 1) * |g U| * Real.exp ⟪a, qt U⟫_ℝ)
  · intro n
    have := (contDiff_moll hf.continuous n).continuous
    exact (by fun_prop : Continuous fun U : S2 =>
      moll f n (qt U) * g U * Real.exp ⟪a, qt U⟫_ℝ).aestronglyMeasurable
  · exact intg (by fun_prop)
  · intro n
    refine Eventually.of_forall fun U => ?_
    have h1 := moll_sub_le hf.continuous continuous_const h0 n U
    rw [moll_const] at h1
    have h2 : |moll f n (qt U)| ≤ |f0| + 1 := by
      have := abs_sub_abs_le_abs_sub (moll f n (qt U)) f0
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    gcongr
  · exact Eventually.of_forall fun U =>
      ((moll_tendsto hf.continuous U).mul_const _).mul_const _

/-- **Covariance bound for chordal 1-Lipschitz functions.** -/
theorem cov_lip {f : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 3) :
    |vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ)|
      ≤ Real.sqrt 3 / 6 * vN a (fun _ => 1) ^ 2 := by
  have cq := continuous_qt
  obtain ⟨f0, h0⟩ := exists_mid hf
  have t1 := vN_moll_tendsto hf a (g := fun U => ⟪e, qt U⟫_ℝ) (by fun_prop)
  have t2 := vN_moll_tendsto hf a (g := fun _ => 1) continuous_const
  simp only [mul_one] at t2
  refine le_of_tendsto ((t1.mul_const _).sub (t2.mul_const _)).abs
    (Eventually.of_forall fun n => ?_)
  refine cov_smooth (contDiff_moll hf.continuous n) he ha (moll_grad hf n) (f0 := f0) fun U => ?_
  have h1 := moll_sub_le hf.continuous continuous_const h0 n U
  rwa [moll_const] at h1

theorem hasDerivAt_vN (a w : ℍ[ℝ]) {h : S2 → ℝ} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (fun t : ℝ => vN (a + t • w) h)
      (vN (a + t • w) fun U => h U * ⟪w, qt U⟫_ℝ) t := by
  have cq := continuous_qt
  let F' : ℝ → S2 → ℝ := fun t U => h U * ⟪w, qt U⟫_ℝ * Real.exp ⟪a + t • w, qt U⟫_ℝ
  have cF' : Continuous fun p : ℝ × S2 => F' p.1 p.2 := by fun_prop
  obtain ⟨C, hC⟩ := (((isCompact_closedBall t 1).prod
    (isCompact_univ (X := S2))).image cF').isBounded.exists_norm_le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sig) (x₀ := t)
    (F := fun t U => h U * Real.exp ⟪a + t • w, qt U⟫_ℝ) (F' := F') (s := Metric.ball t 1)
    (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (by fun_prop : Continuous fun U : S2 =>
      h U * Real.exp ⟪a + t • w, qt U⟫_ℝ).aestronglyMeasurable)
    (intg (by fun_prop)) (by fun_prop : Continuous (F' t)).aestronglyMeasurable
    (Eventually.of_forall fun U s hs =>
      hC _ ⟨(s, U), ⟨Metric.ball_subset_closedBall hs, trivial⟩, rfl⟩)
    (integrable_const _)
    (Eventually.of_forall fun U s _ => by
      have h1 : HasDerivAt (fun t : ℝ => ⟪a + t • w, qt U⟫_ℝ) ⟪w, qt U⟫_ℝ s := by
        simp only [inner_add_left, inner_smul_left]
        simpa using ((hasDerivAt_id' s).mul_const ⟪w, qt U⟫_ℝ).const_add ⟪a, qt U⟫_ℝ
      refine (h1.exp.const_mul (h U)).congr_deriv ?_
      simp only [F']; ring)).2

/-- **Sensitivity of the single-link law.** -/
theorem sens {f : S2 → ℝ} (hf : Lip1 f) {a b : ℍ[ℝ]} (ha : ‖a‖ ^ 2 ≤ 3) (hb : ‖b‖ ^ 2 ≤ 3) :
    |vN b f / vN b (fun _ => 1) - vN a f / vN a (fun _ => 1)|
      ≤ Real.sqrt 3 / 6 * ‖b - a‖ := by
  have cq := continuous_qt
  rcases eq_or_ne b a with rfl | hne
  · simp
  set w := b - a with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set e := ‖w‖⁻¹ • w with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwe : ∀ U : S2, ⟪w, qt U⟫_ℝ = ‖w‖ * ⟪e, qt U⟫_ℝ := by
    intro U
    rw [he, inner_smul_left]; simp; field_simp
  have hcv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a + t • w‖ ^ 2 ≤ 3 := by
    intro t ht
    have e1 : a + t • w = (1 - t) • a + t • b := by rw [hw, smul_sub, sub_smul, one_smul]; abel
    have h1 : ‖a + t • w‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ha' : ‖a‖ ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le ha
    have hb' : ‖b‖ ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le hb
    have h2 : ‖a + t • w‖ ≤ Real.sqrt 3 := by nlinarith [ht.1, ht.2]
    rw [← s3]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  let E : ℝ → ℝ := fun t => vN (a + t • w) f / vN (a + t • w) fun _ => 1
  let E' : ℝ → ℝ := fun t => ((vN (a + t • w) fun U => f U * ⟪w, qt U⟫_ℝ)
      * (vN (a + t • w) fun _ => 1) - vN (a + t • w) f
        * (vN (a + t • w) fun U => 1 * ⟪w, qt U⟫_ℝ)) / (vN (a + t • w) fun _ => 1) ^ 2
  have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt E (E' t) (Set.Icc 0 1) t := fun t _ =>
    ((hasDerivAt_vN a w hf.continuous t).div (hasDerivAt_vN a w continuous_const t)
      (Z_pos _).ne').hasDerivWithinAt
  have hB : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖E' t‖ ≤ Real.sqrt 3 / 6 * ‖w‖ := by
    intro t ht
    have hZ := Z_pos (a + t • w)
    have h1 := cov_lip hf he1 (hcv t ⟨ht.1, ht.2.le⟩)
    have e1 : (vN (a + t • w) fun U => f U * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    have e2 : (vN (a + t • w) fun U => 1 * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    simp only [E', e1, e2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2)]
    set Z := vN (a + t • w) fun _ => 1
    set A := vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ
    set X := vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ
    set M := vN (a + t • w) f
    have e3 : ‖w‖ * A * Z - M * (‖w‖ * X) = ‖w‖ * (A * Z - M * X) := by ring
    rw [e3, abs_mul, abs_of_pos hw0]
    calc _ ≤ ‖w‖ * (Real.sqrt 3 / 6 * Z ^ 2) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hE hB
  simp only [E, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at key
  rwa [show a + w = b by rw [hw]; abel] at key

end YangMills.TrackD
