import ChallengeSpec
import MassGap.RadialUniqueness

/-! Boundary uniqueness on the ordered tube. If a continuation is holomorphic in the
times, jointly continuous in times and space, and all its smeared boundary values are
zero, then it vanishes at every time-ordered Euclidean configuration.

Joint continuity is an extra hypothesis: `Hierarchy.Reconstructed` does not provide it. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Complex Set Filter MeasureTheory Function
open scoped Topology ContDiff

/-- An integral over a compact set of functions holomorphic in a parameter is holomorphic. -/
theorem differentiableOn_integral_of_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → X → ℂ}
    (hc : ContinuousOn (uncurry G) (U ×ˢ univ)) (hd : ∀ x, DifferentiableOn ℂ (G · x) U)
    {K : Set X} (hK : IsCompact K) (h0 : ∀ w x, x ∉ K → G w x = 0) :
    DifferentiableOn ℂ (fun w => ∫ x, G w x ∂μ) U := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  have sub : Metric.closedBall w₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨B, hB⟩ := ((isCompact_closedBall w₀ (ε / 2)).prod hK).exists_bound_of_continuousOn
    (hc.mono (prod_mono sub (subset_univ K)))
  have sec : ∀ w ∈ U, Continuous (G w) := fun w hw =>
    hc.comp_continuous (f := fun x => (w, x)) (by fun_prop) fun x => ⟨hw, mem_univ x⟩
  have cs : ∀ w, HasCompactSupport (G w) := fun w => HasCompactSupport.intro hK (h0 w)
  have hdat : ∀ x, ∀ w ∈ U, HasDerivAt (G · x) (deriv (G · x) w) w := fun x w hw =>
    ((hd x w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have quarter : Metric.ball w₀ (ε / 4) ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans hball
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := G) (x₀ := w₀)
    (F' := fun w x => deriv (G · x) w) (s := Metric.ball w₀ (ε / 4))
    (bound := K.indicator fun _ => B / (ε / 4)) (Metric.ball_mem_nhds _ (by positivity))
    ?_ ((sec w₀ hw₀).integrable_of_hasCompactSupport (cs w₀)) ?_ ?_ ?_ ?_
  · exact res.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hw₀] with w hw using (sec w hw).aestronglyMeasurable
  · -- the derivative is a limit of difference quotients
    let s : ℕ → ℂ := fun k => ((ε / 4 / ((k:ℝ) + 1) : ℝ) : ℂ)
    have s0 : ∀ k, s k ≠ 0 := fun k => by
      have : (0:ℝ) < ε / 4 / ((k:ℝ) + 1) := by positivity
      exact ofReal_ne_zero.mpr this.ne'
    have sl : Tendsto s atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall s0⟩
      have : Tendsto (fun k : ℕ => ε / 4 / ((k:ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 4)
      have h2 := (continuous_ofReal.tendsto 0).comp this
      rwa [ofReal_zero] at h2
    have sU : ∀ k, w₀ + s k ∈ U := fun k => sub (by
      have h1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have : ε / 4 / ((k:ℝ) + 1) ≤ ε / 4 :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simp only [s, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]; linarith)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => (s k)⁻¹ • (G (w₀ + s k) x - G w₀ x)) (fun k => ?_)
      (ae_of_all _ fun x => ?_)
    · have c : Continuous fun x => (s k)⁻¹ • (G (w₀ + s k) x - G w₀ x) := by
        have c1 := sec _ (sU k)
        have c2 := sec _ hw₀
        fun_prop
      exact c.aestronglyMeasurable
    · exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hdat x w₀ hw₀))).comp sl
  · refine ae_of_all _ fun x w hw => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have cb : Metric.closedBall w (ε / 4) ⊆ Metric.closedBall w₀ (ε / 2) :=
        Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_ball.mp hw])
      refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz =>
        hB (z, x) ⟨cb (Metric.sphere_subset_closedBall hz), hx⟩
      refine DifferentiableOn.diffContOnCl ((hd x).mono ?_)
      exact Metric.closure_ball_subset_closedBall.trans (cb.trans sub)
    · have : (G · x) = fun _ => 0 := funext fun w => h0 w x hx
      simp [indicator_of_notMem hx, this]
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  · exact ae_of_all _ fun x w hw => hdat x w (quarter hw)

namespace Hierarchy

/-- Times moved along `height` by a complex amount. -/
def lineTimes {n : ℕ} (height : Fin n → ℝ) (w : ℂ) (x : OPEPoints n) : OPEComplexTimes n :=
  fun i => (time (x.ofLp i) : ℂ) + w * height i

/-- The point with time `t` and no spatial part. -/
def timePoint (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

theorem time_add_timePoint (y : Spacetime) (t : ℝ) : time (y + timePoint t) = time y + t := by
  simp [time, timePoint]

theorem spatial_add_timePoint (y : Spacetime) (t : ℝ) :
    spatial (y + timePoint t) = spatial y := by
  ext i
  simp [spatial, timePoint]

theorem lineTimes_mem {n : ℕ} {height : Fin n → ℝ} (hh : StrictMono height) {w : ℂ}
    (hw : w ∈ upperHalf) (x : OPEPoints n) : lineTimes height w x ∈ orderedTube n := by
  intro i j hij
  simpa [lineTimes] using mul_lt_mul_of_pos_left (hh hij) (show 0 < w.im from hw)

theorem continuous_time' : Continuous time := by unfold time; fun_prop
theorem continuous_spatial' : Continuous spatial := by unfold spatial; fun_prop

theorem continuous_spatialPoints {n : ℕ} :
    Continuous (spatialPoints : OPEPoints n → OPESpacePoints n) := by
  have := continuous_spatial'
  unfold spatialPoints; fun_prop

theorem continuous_lineTimes {n : ℕ} (height : Fin n → ℝ) :
    Continuous fun p : ℂ × OPEPoints n => lineTimes height p.1 p.2 := by
  have := continuous_time'
  unfold lineTimes; fun_prop

/-- **Uniqueness on the tube.** Zero distributional boundary values force a jointly
continuous holomorphic continuation to vanish at ordered imaginary times. -/
theorem eq_zero_of_boundary_zero {n : ℕ}
    {F : OPEComplexTimes n → OPESpacePoints n → ℂ}
    (cont : ContinuousOn (uncurry F) (orderedTube n ×ˢ univ))
    (hol : ∀ space, DifferentiableOn ℂ (fun z => F z space) (orderedTube n))
    (bdry : ∀ (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → TestFunction,
      Tendsto (fun r => ∫ x : Points n, F (complexShift r height x) (spatialPoints x) *
        tensorTest tests x) (𝓝[>] 0) (𝓝 0))
    (x₀ : Points n) (hx₀ : StrictMono fun i => time (x₀ i)) :
    F (imaginaryTimes x₀) (spatialPoints x₀) = 0 := by
  set h : Fin n → ℝ := fun i => time (x₀ i) with hh
  -- all compactly supported product tests annihilate the shifted slice
  have slice : ∀ φ : Fin n → Spacetime → ℂ, (∀ i, ContDiff ℝ ∞ (φ i)) →
      (∀ i, HasCompactSupport (φ i)) →
      ∫ x : Points n, F (lineTimes h I x) (spatialPoints x) * ∏ i, φ i (x.ofLp i) = 0 := by
    intro φ smooth compact
    let G : ℂ → Points n → ℂ := fun w x =>
      F (lineTimes h w x) (spatialPoints x) * ∏ i, φ i (x.ofLp i)
    let K : Set (Points n) := (fun x => WithLp.toLp 2 x) '' (univ.pi fun i => tsupport (φ i))
    have hK : IsCompact K :=
      (isCompact_univ_pi fun i => (compact i)).image (PiLp.continuous_toLp 2 _)
    have K0 : ∀ w x, x ∉ K → G w x = 0 := by
      intro w x hx
      have : ∃ i, x.ofLp i ∉ tsupport (φ i) := by
        by_contra hcon
        push Not at hcon
        exact hx ⟨x.ofLp, fun i _ => hcon i, rfl⟩
      obtain ⟨i, hi⟩ := this
      simp only [G]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) 
        (image_eq_zero_of_notMem_tsupport (f := φ i) hi), mul_zero]
    have cφ : ∀ i, Continuous (φ i) := fun i => (smooth i).continuous
    have Gc : ContinuousOn (uncurry G) (upperHalf ×ˢ univ) := by
      refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
      refine cont.comp (f := fun p : ℂ × Points n => (lineTimes h p.1 p.2, spatialPoints p.2))
        ?_ fun p hp => ⟨lineTimes_mem hx₀ hp.1 p.2, mem_univ _⟩
      exact ((continuous_lineTimes h).prodMk
        (continuous_spatialPoints.comp continuous_snd)).continuousOn
    have Gd : ∀ x, DifferentiableOn ℂ (G · x) upperHalf := by
      intro x
      refine DifferentiableOn.mul_const ?_ _
      refine (hol (spatialPoints x)).comp (f := fun w => lineTimes h w x) ?_
        fun w hw => lineTimes_mem hx₀ hw x
      refine Differentiable.differentiableOn ?_
      unfold lineTimes; fun_prop
    have Φd := differentiableOn_integral_of_compact (μ := (volume : Measure (Points n)))
      isOpen_upperHalf Gc Gd hK K0
    refine eq_zero_of_vertical_limits Φd (fun a => ?_) I (by simp [upperHalf])
    -- the vertical limit at `a` is a boundary value of the time-shifted test
    let φa : Fin n → TestFunction := fun i =>
      ((compact i).comp_homeomorph (Homeomorph.addRight (timePoint (-(a * h i))))).toSchwartzMap
        ((smooth i).comp (contDiff_id.add contDiff_const))
    refine (bdry h hx₀ φa).congr fun r => ?_
    let v : Points n := WithLp.toLp 2 fun i => timePoint (a * h i)
    rw [← integral_add_right_eq_self _ v]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e1 : complexShift r h (x + v) = lineTimes h (a + r * I) x := by
      funext i
      simp only [complexShift, lineTimes, v, PiLp.add_apply, time_add_timePoint]
      push_cast; ring
    have e2 : spatialPoints (x + v) = spatialPoints x := by
      funext i
      simp [spatialPoints, v, spatial_add_timePoint]
    have e3 : tensorTest φa (x + v) = ∏ i, φ i (x.ofLp i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      show φ i ((x + v).ofLp i + timePoint (-(a * h i))) = _
      congr 1
      ext j
      by_cases hj : j = timeAxis <;> simp [v, timePoint, hj]
    simp only [e1, e2, e3, G]
  -- localise at the point with the same space and zero time
  let y₀ : Points n := WithLp.toLp 2 fun i => x₀ i + timePoint (-(h i))
  let H : Points n → ℂ := fun x => F (lineTimes h I x) (spatialPoints x)
  have Hc : Continuous H :=
    cont.comp_continuous (f := fun x : Points n => (lineTimes h I x, spatialPoints x))
      (((continuous_lineTimes h).comp (by fun_prop : Continuous fun x : Points n => (I, x))).prodMk
        continuous_spatialPoints)
      fun x => ⟨lineTimes_mem hx₀ (by simp [upperHalf]) x, mem_univ _⟩
  have val : H y₀ = F (imaginaryTimes x₀) (spatialPoints x₀) := by
    have e1 : lineTimes h I y₀ = imaginaryTimes x₀ := by
      funext i
      simp only [lineTimes, imaginaryTimes, y₀, time_add_timePoint]
      simp [h, mul_comm]
    have e2 : spatialPoints y₀ = spatialPoints x₀ := by
      funext i; simp [spatialPoints, y₀, spatial_add_timePoint]
    simp only [H, e1, e2]
  rw [← val]
  by_contra hne
  have hpos : 0 < ‖H y₀‖ := norm_pos_iff.mpr hne
  have near : ∀ᶠ x : Fin n → Spacetime in 𝓝 y₀.ofLp,
      ‖H y₀ - H (WithLp.toLp 2 x)‖ < ‖H y₀‖ / 2 := by
    have c : Continuous fun x : Fin n → Spacetime => ‖H y₀ - H (WithLp.toLp 2 x)‖ :=
      (continuous_const.sub (Hc.comp (PiLp.continuous_toLp 2 _))).norm
    exact (c.tendsto y₀.ofLp).eventually_lt_const (by simpa using hne)
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp near
  let β : ∀ i, ContDiffBump (y₀.ofLp i) := fun i => ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let b : Points n → ℝ := fun x => ∏ i, β i (x.ofLp i)
  have b0 : ∀ x, 0 ≤ b x := fun x => Finset.prod_nonneg fun i _ => (β i).nonneg
  have bc : Continuous b := by
    have : ∀ i, Continuous (β i) := fun i => (β i).continuous
    fun_prop
  have bs : ∀ x, b x ≠ 0 → ‖H y₀ - H x‖ < ‖H y₀‖ / 2 := by
    intro x hx
    refine near (y := x.ofLp) ((dist_pi_lt_iff hδ).mpr fun i => ?_)
    have : β i (x.ofLp i) ≠ 0 := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
    have : x.ofLp i ∈ Metric.ball (y₀.ofLp i) (δ / 2) := by
      rw [← (β i).support_eq]; exact this
    linarith [Metric.mem_ball.mp this]
  have bcs : HasCompactSupport b := by
    refine HasCompactSupport.intro (K := (fun x => WithLp.toLp 2 x) ''
      (univ.pi fun i => tsupport (β i)))
      ((isCompact_univ_pi fun i => (β i).hasCompactSupport).image (PiLp.continuous_toLp 2 _)) ?_
    intro x hx
    by_contra hb
    refine hx ⟨x.ofLp, fun i _ => subset_tsupport _ ?_, rfl⟩
    exact Finset.prod_ne_zero_iff.mp hb i (Finset.mem_univ i)
  have bi : Integrable b := bc.integrable_of_hasCompactSupport bcs
  have by1 : b y₀ = 1 := Finset.prod_eq_one fun i _ =>
    (β i).one_of_mem_closedBall (Metric.mem_closedBall_self (β i).rIn_pos.le)
  have bpos : 0 < ∫ x, b x :=
    bc.integral_pos_of_hasCompactSupport_nonneg_nonzero bcs b0 (x := y₀) (by simp [by1])
  have zero : ∫ x, H x * (b x : ℂ) = 0 := by
    have := slice (fun i y => ((β i y : ℝ) : ℂ))
      (fun i => ofRealCLM.contDiff.comp (β i).contDiff)
      (fun i => (β i).hasCompactSupport.comp_left (g := fun t : ℝ => (t:ℂ)) ofReal_zero)
    simpa [H, b] using this
  have bC : Integrable fun x => (b x : ℂ) := bi.ofReal
  have HbC : Integrable fun x => H x * (b x : ℂ) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (bcs.comp_left (g := fun t : ℝ => (t:ℂ)) ofReal_zero).mul_left
  have eq : H y₀ * ((∫ x, b x : ℝ) : ℂ) = ∫ x, (H y₀ - H x) * (b x : ℂ) := by
    simp_rw [sub_mul]
    rw [integral_sub (bC.const_mul _) HbC, zero, sub_zero, integral_const_mul]
    congr 1
    exact integral_ofReal.symm
  have le : ‖H y₀‖ * ∫ x, b x ≤ ‖H y₀‖ / 2 * ∫ x, b x := by
    calc ‖H y₀‖ * ∫ x, b x = ‖H y₀ * ((∫ x, b x : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg bpos.le]
      _ ≤ ∫ x, ‖H y₀‖ / 2 * b x := by
          rw [eq]
          refine norm_integral_le_of_norm_le (bi.const_mul _) (ae_of_all _ fun x => ?_)
          rw [norm_mul, norm_real, Real.norm_of_nonneg (b0 x)]
          by_cases hb : b x = 0
          · simp [hb]
          · exact mul_le_mul_of_nonneg_right (bs x hb).le (b0 x)
      _ = _ := integral_const_mul _ _
  nlinarith

end Hierarchy
end YangMills

#print axioms YangMills.Hierarchy.eq_zero_of_boundary_zero
