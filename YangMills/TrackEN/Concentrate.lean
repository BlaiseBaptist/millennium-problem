import Mathlib

/-!
# Track EN, part 1: a Laplace limit on a compact group

`K` a compact group, `ι : T → K` a compact subgroup, `w : K → [0, 1]` continuous, invariant under left
translation by `T`, equal to 1 exactly on `T`. Then the probability laws `w ^ n dμ / ∫ w ^ n dμ`
converge to Haar measure of `T` (`tendsto_ratio`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace YangMills.TrackEN

theorem integrable_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section Peak

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {w g : X → ℝ}

theorem integral_pow_pos (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) (x₀ : X) (hx : w x₀ = 1) (n : ℕ) :
    0 < ∫ x, w x ^ n ∂μ := by
  refine (hw.pow n).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => pow_nonneg (h0 x) n) (x := x₀) ?_
  simp [hx]

/-- If `g` vanishes where `w = 1`, its mean for `w ^ n` tends to 0. -/
theorem tendsto_peak (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    (x₀ : X) (hx : w x₀ = 1) (hg : Continuous g) (hz : ∀ x, w x = 1 → g x = 0) :
    Tendsto (fun n : ℕ => (∫ x, g x * w x ^ n ∂μ) / ∫ x, w x ^ n ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hg.abs).bddAbove
    exact ⟨M, fun x => hM ⟨x, Set.mem_univ x, rfl⟩⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- far set
  let C : Set X := {x | ε / 2 ≤ |g x|}
  have hC : IsCompact C := (isClosed_le continuous_const hg.abs).isCompact
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ C, w x ≤ q := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun x hx => by simp [he] at hx⟩
    · obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hne hw.continuousOn
      refine ⟨w y, h0 y, lt_of_le_of_ne (h1 y) fun h => ?_, fun x hx => hmax hx⟩
      have : ε / 2 ≤ |g y| := hy
      rw [hz y h, abs_zero] at this
      linarith
  obtain ⟨r, hqr, hr1⟩ := exists_between hq1
  have hr0 : 0 < r := hq0.trans_lt hqr
  let V : Set X := {x | r < w x}
  have hV : IsOpen V := isOpen_lt continuous_const hw
  have hVpos : 0 < μ.real V := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨hV.measure_pos μ ⟨x₀, by simpa [V, hx] using hr1⟩, measure_lt_top _ _⟩
  have hlow : ∀ n : ℕ, r ^ n * μ.real V ≤ ∫ x, w x ^ n ∂μ := fun n => by
    have h2 : ∫ x in V, r ^ n ∂μ ≤ ∫ x in V, w x ^ n ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn (integrable_cont (hw.pow n)).integrableOn
        hV.measurableSet fun x hx => pow_le_pow_left₀ hr0.le (le_of_lt hx) n
    have h3 : ∫ x in V, w x ^ n ∂μ ≤ ∫ x, w x ^ n ∂μ :=
      setIntegral_le_integral (integrable_cont (hw.pow n))
        (Eventually.of_forall fun x => pow_nonneg (h0 x) n)
    rw [setIntegral_const, smul_eq_mul] at h2
    linarith [mul_comm (r ^ n) (μ.real V)]
  have hup : ∀ n : ℕ, |∫ x, g x * w x ^ n ∂μ| ≤ ε / 2 * ∫ x, w x ^ n ∂μ + M * q ^ n := fun n => by
    calc |∫ x, g x * w x ^ n ∂μ| ≤ ∫ x, |g x * w x ^ n| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 2 * w x ^ n + M * q ^ n) ∂μ := by
          refine integral_mono (integrable_cont (hg.mul (hw.pow n)).abs)
            (integrable_cont (by fun_prop)) fun x => ?_
          have hp := pow_nonneg (h0 x) n
          show |g x * w x ^ n| ≤ _
          rw [abs_mul, abs_of_nonneg hp]
          by_cases hc : x ∈ C
          · have h4 := pow_le_pow_left₀ (h0 x) (hq x hc) n
            have h5 := mul_le_mul (hM x) h4 hp M0
            have : 0 ≤ ε / 2 * w x ^ n := by positivity
            linarith
          · have h6 : |g x| < ε / 2 := not_le.1 hc
            have h7 := mul_le_mul_of_nonneg_right h6.le hp
            have : 0 ≤ M * q ^ n := by positivity
            linarith
      _ = _ := by
          rw [integral_add (integrable_cont (by fun_prop)) (integrable_const _), integral_const_mul]
          simp
  have hlim : Tendsto (fun n : ℕ => M / μ.real V * (q / r) ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 hr0.le) ((div_lt_one hr0).2 hqr)
    simpa using this.const_mul (M / μ.real V)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have hI := integral_pow_pos (μ := μ) hw h0 x₀ hx n
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hI, div_lt_iff₀ hI]
  have h8 := hN n hn
  have h9 : M * q ^ n = M / μ.real V * (q / r) ^ n * (r ^ n * μ.real V) := by
    rw [div_pow]; field_simp
  have h10 : M * q ^ n < ε / 2 * ∫ x, w x ^ n ∂μ := by
    rw [h9]
    have hpos : 0 < r ^ n * μ.real V := by positivity
    calc _ < ε / 2 * (r ^ n * μ.real V) := mul_lt_mul_of_pos_right h8 hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow n) (half_pos hε).le
  linarith [hup n]

end Peak

section Group

variable {K T : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (ν : Measure T) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

/-- **Concentration on a subgroup.** -/
theorem tendsto_ratio (ι : T →* K) (hι : Continuous ι) (w : K → ℝ) (hw : Continuous w)
    (h0 : ∀ k, 0 ≤ w k) (h1 : ∀ k, w k ≤ 1) (hinv : ∀ t k, w (ι t * k) = w k)
    (heq : ∀ k, w k = 1 ↔ k ∈ Set.range ι) (F : K → ℝ) (hF : Continuous F) :
    Tendsto (fun n : ℕ => (∫ k, F k * w k ^ n ∂μ) / ∫ k, w k ^ n ∂μ) atTop (𝓝 (∫ t, F (ι t) ∂ν)) := by
  set c := ∫ t, F (ι t) ∂ν with hc
  let A : K → ℝ := fun k => ∫ t, F (ι t * k) ∂ν
  have hA : Continuous A := by
    have h : Continuous (Function.uncurry fun (k : K) (t : T) => F (ι t * k)) :=
      hF.comp ((hι.comp continuous_snd).mul continuous_fst)
    have := continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
    simpa only [setIntegral_univ] using this
  have w1 : w 1 = 1 := (heq 1).2 ⟨1, map_one ι⟩
  have hAc : ∀ k, w k = 1 → A k - c = 0 := fun k hk => by
    obtain ⟨s, rfl⟩ := (heq k).1 hk
    have := integral_mul_right_eq_self (μ := ν) (fun t => F (ι t)) s
    simp only [map_mul] at this
    simp only [A, hc, this, sub_self]
  have hswap : ∀ n : ℕ, ∫ k, F k * w k ^ n ∂μ = ∫ k, A k * w k ^ n ∂μ := fun n => by
    have hint : Integrable (Function.uncurry fun (k : K) (t : T) => F (ι t * k) * w k ^ n)
        (μ.prod ν) := by
      refine integrable_cont ?_
      exact (hF.comp ((hι.comp continuous_snd).mul continuous_fst)).mul ((hw.comp continuous_fst).pow n)
    calc ∫ k, F k * w k ^ n ∂μ = ∫ _t : T, ∫ k, F k * w k ^ n ∂μ ∂ν := by simp
      _ = ∫ t, ∫ k, F (ι t * k) * w k ^ n ∂μ ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          have := integral_mul_left_eq_self (μ := μ) (fun k => F k * w k ^ n) (ι t)
          simp only [hinv] at this
          exact this.symm
      _ = ∫ k, ∫ t, F (ι t * k) * w k ^ n ∂ν ∂μ := (integral_integral_swap hint).symm
      _ = _ := by simp only [integral_mul_const, A]
  have key := tendsto_peak (μ := μ) hw h0 h1 1 w1 (hA.sub continuous_const) hAc
  have := key.add_const c
  rw [zero_add] at this
  refine this.congr fun n => ?_
  have hI := integral_pow_pos (μ := μ) hw h0 1 w1 n
  rw [hswap n]
  simp only [Pi.sub_apply, sub_mul]
  have hsub : ∫ k, (A k * w k ^ n - c * w k ^ n) ∂μ =
      ∫ k, A k * w k ^ n ∂μ - c * ∫ k, w k ^ n ∂μ := by
    rw [← integral_const_mul]
    exact integral_sub (integrable_cont (hA.mul (hw.pow n)))
      (integrable_cont (continuous_const.mul (hw.pow n)))
  rw [← hc, hsub]
  field_simp
  ring

end Group

end YangMills.TrackEN
