import YangMills.Target
import YangMills.TrackY.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Track Y, step 1: the Wilson partition function is entire in `β`

`partitionC G β = ∫ exp(−β Σ_p plaq_p) dHaar` for complex `β`, and `ZqC G β N` on the box `N`.

* `partitionC_ofReal`, `ZqC_ofReal`: they restrict to `partitionG`, `ZqG` on the real axis.
* `differentiable_partitionC`, `differentiable_ZqC`: entire.
* `norm_partitionC_le`, `norm_ZqC_le`: `|Z(β)| ≤ exp(2 |P| max(0, −Re β))`, with
  `2 |P| = 12 · volume` (`volK`). In particular `|Z(β)| ≤ 1` for `Re β ≥ 0`.
* `pf_ZqC`: the three clauses of `PF` for `ZqC G · N`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackY

variable {d : ℕ} {G : UGroup d}

section Site

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

/-- The action without `β`: `Σ_p (1 − Re tr U_p / d)`. -/
def act (U : GaugeConfig G Site) : ℝ := ∑ p : Plaquette Site, plaqTerm U p

theorem act_nonneg (U : GaugeConfig G Site) : 0 ≤ act U :=
  Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p

theorem act_le (U : GaugeConfig G Site) : act U ≤ 2 * Fintype.card (Plaquette Site) := by
  have hs : ∑ p : Plaquette Site, plaqTerm U p ≤ ∑ _p : Plaquette Site, (2 : ℝ) :=
    Finset.sum_le_sum fun p _ => plaqTerm_le_two U p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold act; linarith

theorem continuous_act : Continuous fun U : GaugeConfig G Site => act U :=
  continuous_finsetSum _ fun p _ => continuous_plaqTerm p

variable (G Site) in
/-- The partition function at complex coupling. -/
def partitionC (β : ℂ) : ℂ :=
  ∫ U, Complex.exp (-(β * (act U : ℂ))) ∂(haarConfigG G (Site := Site))

theorem partitionC_ofReal (β : ℝ) :
    partitionC G Site (β : ℂ) = (partitionG G (Site := Site) β : ℂ) := by
  unfold partitionC partitionG
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [boltz, wilsonAction, act]
  push_cast; rfl

theorem continuous_integrand (β : ℂ) :
    Continuous fun U : GaugeConfig G Site => Complex.exp (-(β * (act U : ℂ))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_act)).neg

theorem norm_integrand (β : ℂ) (U : GaugeConfig G Site) :
    ‖Complex.exp (-(β * (act U : ℂ)))‖ = Real.exp (-(β.re * act U)) := by
  rw [Complex.norm_exp]; simp

theorem norm_integrand_le (β : ℂ) (U : GaugeConfig G Site) :
    ‖Complex.exp (-(β * (act U : ℂ)))‖
      ≤ Real.exp (2 * Fintype.card (Plaquette Site) * max 0 (-β.re)) := by
  rw [norm_integrand, Real.exp_le_exp]
  have h1 := act_nonneg U
  have h2 := act_le U
  have h3 : -β.re ≤ max 0 (-β.re) := le_max_right _ _
  have h4 : (0 : ℝ) ≤ max 0 (-β.re) := le_max_left _ _
  nlinarith

/-- **`|Z(β)| ≤ exp(2 |P| max(0, −Re β))`.** -/
theorem norm_partitionC_le (β : ℂ) :
    ‖partitionC G Site β‖ ≤ Real.exp (2 * Fintype.card (Plaquette Site) * max 0 (-β.re)) := by
  have h := norm_integral_le_of_norm_le_const (μ := haarConfigG G (Site := Site))
    (f := fun U => Complex.exp (-(β * (act U : ℂ)))) (Filter.Eventually.of_forall
      (norm_integrand_le β))
  simpa [partitionC] using h

/-- **The partition function is entire.** -/
theorem differentiable_partitionC : Differentiable ℂ (partitionC G Site) := by
  intro β₀
  set K : ℝ := 2 * Fintype.card (Plaquette Site) with hK
  have hK0 : 0 ≤ K := by positivity
  have hn : ∀ (β : ℂ) (U : GaugeConfig G Site),
      ‖Complex.exp (-(β * (act U : ℂ)))‖ ≤ Real.exp (‖β‖ * K) := fun β U => by
    rw [norm_integrand, Real.exp_le_exp]
    have h1 := act_nonneg U
    have h2 := act_le U
    have h3 : -β.re ≤ ‖β‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm β)
    have h4 := norm_nonneg β
    nlinarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := haarConfigG G (Site := Site)) (s := ball β₀ 1) (x₀ := β₀)
    (F := fun β U => Complex.exp (-(β * (act U : ℂ))))
    (F' := fun β U => Complex.exp (-(β * (act U : ℂ))) * -(act U : ℂ))
    (bound := fun _ => Real.exp ((‖β₀‖ + 1) * K) * K)
    (ball_mem_nhds β₀ one_pos)
    (Filter.Eventually.of_forall fun β => (continuous_integrand β).aestronglyMeasurable)
    (Integrable.of_bound (continuous_integrand β₀).aestronglyMeasurable (Real.exp (‖β₀‖ * K))
      (Filter.Eventually.of_forall fun U => hn β₀ U))
    (((continuous_integrand β₀).mul
      (Complex.continuous_ofReal.comp continuous_act).neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U β hβ => by
      have hβn : ‖β‖ ≤ ‖β₀‖ + 1 := by
        have h1 : ‖β - β₀‖ < 1 := by rwa [mem_ball_iff_norm] at hβ
        have h2 := norm_le_norm_add_norm_sub' β β₀
        linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (act_nonneg U)]
      refine mul_le_mul ((hn β U).trans (Real.exp_le_exp.2 ?_)) (act_le U) (act_nonneg U)
        (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hβn hK0)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U β _ => by
      have h := (((hasDerivAt_id β).mul_const (act U : ℂ)).neg).cexp
      simpa using h)
  exact key.2.differentiableAt

end Site

/-! ## Boxes -/

variable (G) in
/-- `ZqG` at complex coupling (`1` if a side vanishes, as for `ZqG`). -/
def ZqC (β : ℂ) (N : Fin 4 → ℕ) : ℂ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    partitionC G (QTorus N) β
  else 1

/-- `2 |P| = 12 · volume`. -/
def volK (N : Fin 4 → ℕ) : ℝ := 12 * ∏ μ, (N μ : ℝ)

theorem volK_nonneg (N : Fin 4 → ℕ) : 0 ≤ volK N := by unfold volK; positivity

theorem two_card_plaq (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    2 * (Fintype.card (Plaquette (QTorus N)) : ℝ) = volK N := by
  rw [card_plaquette]
  simp only [Fintype.card_pi, ZMod.card, volK]
  push_cast; ring

theorem ZqC_ofReal (β : ℝ) (N : Fin 4 → ℕ) : ZqC G (β : ℂ) N = (ZqG G β N : ℂ) := by
  unfold ZqC ZqG
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    exact partitionC_ofReal β
  · simp

theorem differentiable_ZqC (N : Fin 4 → ℕ) : Differentiable ℂ fun β => ZqC G β N := by
  unfold ZqC
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    exact differentiable_partitionC
  · exact differentiable_const _

theorem norm_ZqC_le (β : ℂ) (N : Fin 4 → ℕ) :
    ‖ZqC G β N‖ ≤ Real.exp (volK N * max 0 (-β.re)) := by
  unfold ZqC
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    rw [← two_card_plaq]
    exact norm_partitionC_le β
  · rw [norm_one]
    exact Real.one_le_exp (mul_nonneg (volK_nonneg N) (le_max_left _ _))

theorem ZqG_lower {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) :
    Real.exp (-(volK N * β)) ≤ ZqG G β N := by
  unfold ZqG
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    have := (partition_bounds (G := G) (Site := QTorus N) hβ).1
    rw [← two_card_plaq]
    convert this using 2; ring
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by have := volK_nonneg N; nlinarith)

/-- The complexified box partition function has the three properties `PF`. -/
theorem pf_ZqC (N : Fin 4 → ℕ) : PF (fun β => ZqC G β N) (volK N) :=
  ⟨differentiable_ZqC N, fun z => norm_ZqC_le z N,
    fun t ht => ⟨ZqG G t N, ZqC_ofReal t N, ZqG_lower ht N⟩⟩

end YangMills.TrackY

#print axioms YangMills.TrackY.differentiable_ZqC
#print axioms YangMills.TrackY.norm_ZqC_le
#print axioms YangMills.TrackY.ZqC_ofReal
#print axioms YangMills.TrackY.pf_ZqC
