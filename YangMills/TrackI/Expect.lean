import YangMills.Target

/-!
# Track I: expectations of the Wilson measure as functions of `β`

* `hasDerivAt_num`: derivative of `β ↦ ∫ e^{−βA} f`.
* `hasDerivWithinAt_expect`: `d/dβ ⟨f⟩_β = −(⟨A f⟩_β − ⟨A⟩_β ⟨f⟩_β)` on `[0, ∞)`.
* `continuousOn_expect`: `β ↦ ⟨f⟩_β` is continuous on `[0, ∞)`.
* `expect_pterm_iso`: invariance of the mean plaquette under lattice isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMillsMassGap.LSymm Dob.Seed

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}

section Deriv

variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]

/-- The unnormalised expectation `∫ e^{−βA} f dHaar`. -/
noncomputable def num (β : ℝ) (f : GaugeConfig G X → ℝ) : ℝ :=
  ∫ U, Real.exp (-(β * act U)) * f U ∂(haarConfigG G (Site := X))

theorem hasDerivAt_num (β : ℝ) {f : GaugeConfig G X → ℝ} (hf : Continuous f) :
    HasDerivAt (fun b => num b f) (-num β fun U => act U * f U) β := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ U, |f U| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun U => hM U (mem_univ U)⟩
  set C : ℝ := 2 * Fintype.card (Plaquette X)
  have hC0 : 0 ≤ C := by positivity
  have hA : ∀ U : GaugeConfig G X, |act U| ≤ C := fun U => by
    rw [abs_of_nonneg (act_nonneg U)]; exact act_le U
  have hexp : ∀ b : ℝ, Continuous fun U : GaugeConfig G X => Real.exp (-(b * act U)) :=
    fun b => (continuous_act.const_smul b).neg.rexp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X))
    (F := fun b U => Real.exp (-(b * act U)) * f U)
    (F' := fun b U => -(Real.exp (-(b * act U)) * (act U * f U)))
    (x₀ := β) (s := Metric.ball β 1)
    (bound := fun _ => Real.exp ((|β| + 1) * C) * (C * M))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b => ((hexp b).mul hf).aestronglyMeasurable)
    (integrable_cont ((hexp β).mul hf))
    (((hexp β).mul (continuous_act.mul hf)).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U b hb => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hb' : |b| ≤ |β| + 1 := by
        have h1 := Metric.mem_ball.mp hb
        rw [Real.dist_eq] at h1
        have := abs_sub_abs_le_abs_sub b β
        linarith
      refine mul_le_mul (Real.exp_le_exp.mpr ?_)
        (mul_le_mul (hA U) (hM U) (abs_nonneg _) hC0) (by positivity) (Real.exp_pos _).le
      calc -(b * act U) ≤ |b * act U| := neg_le_abs _
        _ = |b| * |act U| := abs_mul _ _
        _ ≤ (|β| + 1) * C := mul_le_mul hb' (hA U) (abs_nonneg _) (by positivity))
    (integrable_const _)
    (Filter.Eventually.of_forall fun U b _ => by
      have h := ((hasDerivAt_mul_const (act U) (x := b)).neg.exp).mul_const (f U)
      exact h.congr_deriv (by simp only [Pi.neg_apply]; ring_nf))
  have h2 := key.2
  rw [integral_neg] at h2
  exact h2

theorem expect_eq_num {β : ℝ} (hβ : 0 ≤ β) (f : GaugeConfig G X → ℝ) :
    ∫ U, f U ∂(ymMeasureG G (Site := X) β) = (partitionG G (Site := X) β)⁻¹ * num β f :=
  integral_ym hβ

theorem partition_eq_num (β : ℝ) :
    partitionG G (Site := X) β = num β (fun _ : GaugeConfig G X => (1 : ℝ)) := by
  simp only [num, mul_one]; rfl

/-- **Response formula**: `d/dβ ⟨f⟩_β = −Cov_β(A, f)`. -/
theorem hasDerivWithinAt_expect {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig G X → ℝ}
    (hf : Continuous f) :
    HasDerivWithinAt (fun b => ∫ U, f U ∂(ymMeasureG G (Site := X) b))
      (-(∫ U, act U * f U ∂(ymMeasureG G (Site := X) β)
        - (∫ U, act U ∂(ymMeasureG G (Site := X) β)) * ∫ U, f U ∂(ymMeasureG G (Site := X) β)))
      (Ici 0) β := by
  have hZ := (partition_pos (G := G) (Site := X) hβ).ne'
  have h1 : HasDerivAt (fun b => partitionG G (Site := X) b) (-num β (act (G := G) (X := X))) β := by
    have := hasDerivAt_num (G := G) (X := X) β (f := fun _ => 1) continuous_const
    simp only [mul_one, ← partition_eq_num] at this
    exact this
  have h2 := (h1.inv hZ).mul (hasDerivAt_num (G := G) (X := X) β hf)
  have h3 := h2.hasDerivWithinAt (s := Ici 0)
  refine (h3.congr (fun b hb => expect_eq_num hb f) (expect_eq_num hβ f)).congr_deriv ?_
  rw [expect_eq_num hβ, expect_eq_num hβ, expect_eq_num hβ]
  simp only [Pi.inv_apply]
  field_simp
  ring

theorem continuousOn_expect {f : GaugeConfig G X → ℝ} (hf : Continuous f) :
    ContinuousOn (fun b => ∫ U, f U ∂(ymMeasureG G (Site := X) b)) (Ici 0) :=
  fun _ hb => (hasDerivWithinAt_expect hb hf).continuousWithinAt

end Deriv

/-! ## Lattice isomorphisms -/

section Iso

variable {X Y : Type} [Lattice4D X] [Fintype X] [DecidableEq X]
  [Lattice4D Y] [Fintype Y] [DecidableEq Y]

/-- The Wilson expectation is carried along a lattice isomorphism `(φ, π)`. -/
theorem expect_iso (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) {β : ℝ} (hβ : 0 ≤ β)
    (f : GaugeConfig G X → ℝ) :
    ∫ U, f U ∂(ymMeasureG G (Site := X) β)
      = ∫ V, f (fun ℓ => V (linkMap φ π ℓ)) ∂(ymMeasureG G (Site := Y) β) := by
  rw [expect_eq_num hβ, expect_eq_num hβ, partition_eq_of_iso φ π hφ β]
  congr 1
  have hmp := measurePreserving_piCongrLeft (fun _ : Link Y => haarG G) (linkMap φ π)
  have h := hmp.integral_comp'
    (g := fun V : GaugeConfig G Y => boltz β V * f (fun ℓ => V (linkMap φ π ℓ)))
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have e : (fun ℓ => (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U)
      (linkMap φ π ℓ)) = U := funext fun ℓ =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (linkMap φ π) U ℓ
  show boltz β U * f U = boltz β _ * f _
  rw [e]
  congr 1
  unfold boltz
  rw [← wilsonAction_iso φ π hφ β, e]

/-- **The mean plaquette is invariant under lattice isomorphisms** (axis permutations included). -/
theorem expect_pterm_iso (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) {β : ℝ} (hβ : 0 ≤ β)
    (x : X) (μ ν : Fin 4) :
    ∫ U, pterm U x μ ν ∂(ymMeasureG G (Site := X) β)
      = ∫ V, pterm V (φ x) (π μ) (π ν) ∂(ymMeasureG G (Site := Y) β) := by
  rw [expect_iso φ π hφ hβ]
  simp only [pterm, linkMap, Equiv.coe_fn_mk, hφ]

end Iso

end YangMills.TrackI
