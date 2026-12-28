import DobSeed

/-!
# Track W: layered Wilson measures and the response to the outer coupling

For a set `In` of plaquettes of a finite lattice `X`, the layered measure has coupling `b` on the
plaquettes of `In` and coupling `s` on the others:
`ex In b s f = ∫ f e^{−(b A_in + s A_out)} dHaar / ∫ e^{−(b A_in + s A_out)} dHaar`.

* `ex_diag`: at `s = b` this is the Wilson expectation `∫ f d(ymMeasureG b)`.
* `hasDerivAt_ex`: `d/ds ex In b s f = −Σ_{q ∉ In} lcov In b s f (plaq q)`.
* `abs_ex_sub_le`: if `Σ_{q ∉ In} |lcov In b s f (plaq q)| ≤ ε` for `s ∈ [0, b]`, then
  `|ex In b b f − ex In b 0 f| ≤ ε b`.

Only covariances of `f` with single plaquettes enter. This is what a Poincaré inequality controls
(with locality); no density between the two measures appears.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom Dob.Seed

namespace YangMills.TrackW

variable {d : ℕ} {G : UGroup d}
variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]

/-- Sum of the plaquette terms over `In`. -/
noncomputable def actIn (In : Finset (Plaquette X)) (U : GaugeConfig G X) : ℝ :=
  ∑ p ∈ In, plaqTerm U p

/-- Sum of the plaquette terms outside `In`. -/
noncomputable def actOut (In : Finset (Plaquette X)) (U : GaugeConfig G X) : ℝ :=
  ∑ p ∈ Inᶜ, plaqTerm U p

theorem act_split (In : Finset (Plaquette X)) (U : GaugeConfig G X) :
    act U = actIn In U + actOut In U := (Finset.sum_add_sum_compl In _).symm

theorem continuous_actIn (In : Finset (Plaquette X)) : Continuous (actIn (G := G) In) :=
  continuous_finsetSum _ fun p _ => continuous_plaqTerm p

theorem continuous_actOut (In : Finset (Plaquette X)) : Continuous (actOut (G := G) In) :=
  continuous_finsetSum _ fun p _ => continuous_plaqTerm p

/-- Layered weight: coupling `b` on `In`, coupling `s` outside. -/
noncomputable def wt (In : Finset (Plaquette X)) (b s : ℝ) (U : GaugeConfig G X) : ℝ :=
  Real.exp (-(b * actIn In U + s * actOut In U))

theorem continuous_wt (In : Finset (Plaquette X)) (b s : ℝ) : Continuous (wt (G := G) In b s) :=
  (((continuous_actIn In).const_smul b).add ((continuous_actOut In).const_smul s)).neg.rexp

/-- Unnormalised layered expectation. -/
noncomputable def num (In : Finset (Plaquette X)) (b s : ℝ) (f : GaugeConfig G X → ℝ) : ℝ :=
  ∫ U, wt In b s U * f U ∂(haarConfigG G (Site := X))

/-- Layered expectation. -/
noncomputable def ex (In : Finset (Plaquette X)) (b s : ℝ) (f : GaugeConfig G X → ℝ) : ℝ :=
  num In b s f / num In b s fun _ : GaugeConfig G X => (1 : ℝ)

/-- Layered covariance. -/
noncomputable def lcov (In : Finset (Plaquette X)) (b s : ℝ) (f g : GaugeConfig G X → ℝ) : ℝ :=
  ex In b s (fun U => f U * g U) - ex In b s f * ex In b s g

theorem num_one_pos (In : Finset (Plaquette X)) (b s : ℝ) :
    0 < num (G := G) In b s fun _ => 1 := by
  simp only [num, mul_one, wt]
  exact integral_exp_pos (integrable_cont (continuous_wt In b s))

theorem num_add (In : Finset (Plaquette X)) (b s : ℝ) {f g : GaugeConfig G X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    num In b s (fun U => f U + g U) = num In b s f + num In b s g := by
  simp only [num, mul_add]
  exact integral_add (integrable_cont ((continuous_wt In b s).mul hf))
    (integrable_cont ((continuous_wt In b s).mul hg))

theorem num_sum (In : Finset (Plaquette X)) (b s : ℝ) {ι : Type*} (T : Finset ι)
    {f : ι → GaugeConfig G X → ℝ} (hf : ∀ i ∈ T, Continuous (f i)) :
    num In b s (fun U => ∑ i ∈ T, f i U) = ∑ i ∈ T, num In b s (f i) := by
  simp only [num, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => integrable_cont ((continuous_wt In b s).mul (hf i hi))

/-- At equal couplings the layered expectation is the Wilson expectation. -/
theorem ex_diag (In : Finset (Plaquette X)) {b : ℝ} (hb : 0 ≤ b) (f : GaugeConfig G X → ℝ) :
    ex In b b f = ∫ U, f U ∂(ymMeasureG G (Site := X) b) := by
  have hw : ∀ U : GaugeConfig G X, wt In b b U = Real.exp (-(b * act U)) := fun U => by
    rw [wt, act_split In U]; ring_nf
  rw [integral_ym hb, partition_eq, ex, num, num]
  simp only [hw, mul_one]
  rw [div_eq_inv_mul]

/-- Derivative of the unnormalised expectation in the outer coupling. -/
theorem hasDerivAt_num (In : Finset (Plaquette X)) (b s : ℝ) {f : GaugeConfig G X → ℝ}
    (hf : Continuous f) :
    HasDerivAt (fun t => num In b t f) (-num In b s fun U => actOut In U * f U) s := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ U, |f U| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun U => hM U (mem_univ U)⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ U : GaugeConfig G X, |actIn In U| ≤ A := by
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_actIn (G := G) In).continuousOn
    exact ⟨A, fun U => hA U (mem_univ U)⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ U : GaugeConfig G X, |actOut In U| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_actOut (G := G) In).continuousOn
    exact ⟨B, fun U => hB U (mem_univ U)⟩
  have hU₀ : Nonempty (GaugeConfig G X) := ⟨fun _ => 1⟩
  obtain ⟨U₀⟩ := hU₀
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA U₀)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB U₀)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM U₀)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X))
    (F := fun t U => wt In b t U * f U)
    (F' := fun t U => -(wt In b t U * (actOut In U * f U)))
    (x₀ := s) (s := Metric.ball s 1)
    (bound := fun _ => Real.exp (|b| * A + (|s| + 1) * B) * (B * M))
    (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun t => ((continuous_wt In b t).mul hf).aestronglyMeasurable)
    (integrable_cont ((continuous_wt In b s).mul hf))
    (((continuous_wt In b s).mul ((continuous_actOut In).mul hf)).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U t ht => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, wt, abs_of_pos (Real.exp_pos _), abs_mul]
      have ht' : |t| ≤ |s| + 1 := by
        have h1 := Metric.mem_ball.mp ht
        rw [Real.dist_eq] at h1
        have := abs_sub_abs_le_abs_sub t s
        linarith
      refine mul_le_mul (Real.exp_le_exp.mpr ?_)
        (mul_le_mul (hB U) (hM U) (abs_nonneg _) hB0) (by positivity) (Real.exp_pos _).le
      have h1 : -(b * actIn In U) ≤ |b| * A := by
        calc -(b * actIn In U) ≤ |b * actIn In U| := neg_le_abs _
          _ = |b| * |actIn In U| := abs_mul _ _
          _ ≤ |b| * A := mul_le_mul_of_nonneg_left (hA U) (abs_nonneg _)
      have h2 : -(t * actOut In U) ≤ (|s| + 1) * B := by
        calc -(t * actOut In U) ≤ |t * actOut In U| := neg_le_abs _
          _ = |t| * |actOut In U| := abs_mul _ _
          _ ≤ (|s| + 1) * B := mul_le_mul ht' (hB U) (abs_nonneg _) (by positivity)
      linarith)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U t _ => by
      have h0 : HasDerivAt (fun t : ℝ => -(b * actIn In U + t * actOut In U))
          (-(actOut In U)) t := by
        have := ((hasDerivAt_mul_const (actOut In U) (x := t)).const_add (b * actIn In U)).neg
        exact this
      have h := (h0.exp).mul_const (f U)
      exact h.congr_deriv (by simp only [wt]; ring))
  have h2 := key.2
  rw [integral_neg] at h2
  exact h2

/-- **Response formula**: `d/ds ⟨f⟩ = −Σ_{q ∉ In} Cov(f, plaq q)`. -/
theorem hasDerivAt_ex (In : Finset (Plaquette X)) (b s : ℝ) {f : GaugeConfig G X → ℝ}
    (hf : Continuous f) :
    HasDerivAt (fun t => ex In b t f)
      (-∑ q ∈ Inᶜ, lcov In b s f fun U => plaqTerm U q) s := by
  have hD := num_one_pos (G := G) In b s
  have h1 := hasDerivAt_num In b s hf
  have h2 := hasDerivAt_num (G := G) In b s (f := fun _ => 1) continuous_const
  have h : HasDerivAt (fun t => ex In b t f) _ s := h1.div h2 hD.ne'
  refine h.congr_deriv ?_
  have hsum : ∀ g : GaugeConfig G X → ℝ, Continuous g →
      num In b s (fun U => actOut In U * g U)
        = ∑ q ∈ Inᶜ, num In b s fun U => g U * plaqTerm U q := by
    intro g hg
    have := num_sum In b s Inᶜ (f := fun q U => g U * plaqTerm U q)
      fun q _ => hg.mul (continuous_plaqTerm q)
    rw [← this]
    congr 1; funext U
    rw [actOut, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hsum f hf, hsum (fun _ => 1) continuous_const]
  simp only [lcov, ex, one_mul]
  have hD' := hD.ne'
  have e : ∀ (a c : Plaquette X → ℝ) (N D : ℝ),
      ∑ q ∈ Inᶜ, (a q / D - N / D * (c q / D))
        = (∑ q ∈ Inᶜ, a q) / D - N / D * ((∑ q ∈ Inᶜ, c q) / D) := by
    intro a c N D
    rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  rw [e]
  field_simp
  ring

/-- **Interpolation bound.** Summed plaquette covariances outside `In` control the effect of
switching the outer coupling from `0` to `b`. -/
theorem abs_ex_sub_le (In : Finset (Plaquette X)) {b ε : ℝ} (hb : 0 ≤ b)
    {f : GaugeConfig G X → ℝ} (hf : Continuous f)
    (h : ∀ s ∈ Icc 0 b, ∑ q ∈ Inᶜ, |lcov In b s f fun U => plaqTerm U q| ≤ ε) :
    |ex In b b f - ex In b 0 f| ≤ ε * b := by
  have hder : ∀ s ∈ Icc (0 : ℝ) b, HasDerivWithinAt (fun t => ex In b t f)
      (-∑ q ∈ Inᶜ, lcov In b s f fun U => plaqTerm U q) (Icc 0 b) s :=
    fun s _ => (hasDerivAt_ex In b s hf).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) b,
      ‖-∑ q ∈ Inᶜ, lcov In b s f fun U => plaqTerm U q‖ ≤ ε := by
    intro s hs
    rw [norm_neg, Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h s ⟨hs.1, hs.2.le⟩)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd b ⟨hb, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero] at this
  exact this

end YangMills.TrackW
