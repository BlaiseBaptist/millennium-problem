import YangMills.Target
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Track B, part 1: dependence of the finite-volume Wilson theory on `β`

For every gauge group and every torus, `β ↦ Z_β(N)` is real analytic and positive on all of `ℝ`,
and `log Z_β` is antitone and Lipschitz with constant `2 · #plaquettes`. Hence
`β ↦ defect G β L` is real analytic, with the explicit Lipschitz constant `192 L⁴`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace YangMills.TrackB

variable {d : ℕ} (G : G5A.UGroup d)

section Site

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

/-- The action per unit coupling, `Σ_p (1 − Re tr U_p / d)`. -/
def unitAction (U : GaugeConfig G Site) : ℝ := ∑ p : Plaquette Site, plaqTerm U p

theorem unitAction_nonneg (U : GaugeConfig G Site) : 0 ≤ unitAction G U :=
  Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p

theorem unitAction_le (U : GaugeConfig G Site) :
    unitAction G U ≤ 2 * Fintype.card (Plaquette Site) := by
  have h := wilsonAction_le (β := 1) zero_le_one U
  simpa [wilsonAction, unitAction] using h

theorem continuous_unitAction : Continuous (unitAction G (Site := Site)) :=
  continuous_finsetSum _ fun p _ => continuous_plaqTerm p

theorem boltz_eq (β : ℝ) (U : GaugeConfig G Site) :
    boltz β U = Real.exp (β * (-unitAction G U)) := by
  simp [boltz, wilsonAction, unitAction]

theorem integrable_boltz' (β : ℝ) :
    Integrable (boltz β) (haarConfigG G (Site := Site)) := by
  refine Integrable.of_bound (continuous_boltz β).aestronglyMeasurable
    (Real.exp (|β| * (2 * Fintype.card (Plaquette Site)))) (.of_forall fun U => ?_)
  rw [boltz_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_neg, abs_of_nonneg (unitAction_nonneg G U)]
  exact mul_le_mul_of_nonneg_left (unitAction_le G U) (abs_nonneg β)

theorem integrable_exp_unitAction (β : ℝ) :
    Integrable (fun U => Real.exp (β * (-unitAction G U))) (haarConfigG G (Site := Site)) :=
  (integrable_boltz' G β).congr (.of_forall fun U => boltz_eq G β U)

theorem partition_eq_mgf :
    partitionG G (Site := Site) = mgf (fun U : GaugeConfig G Site => -unitAction G U) (haarConfigG G) := by
  funext β
  simp only [partitionG, mgf, boltz_eq]

theorem partition_pos' (β : ℝ) : 0 < partitionG G (Site := Site) β := by
  rw [partition_eq_mgf]
  exact mgf_pos (integrable_exp_unitAction G β)

theorem analyticAt_partition (β : ℝ) : AnalyticAt ℝ (partitionG G (Site := Site)) β := by
  rw [partition_eq_mgf]
  refine analyticAt_mgf ?_
  have h : integrableExpSet (fun U : GaugeConfig G Site => -unitAction G U)
      (haarConfigG G) = Set.univ :=
    Set.eq_univ_of_forall fun t => integrable_exp_unitAction G t
  rw [h, interior_univ]
  exact Set.mem_univ _

/-- `e^{−2|P|(β'−β)} Z_β ≤ Z_β' ≤ Z_β` for `β ≤ β'`. -/
theorem partition_sandwich {β β' : ℝ} (h : β ≤ β') :
    Real.exp (-(2 * Fintype.card (Plaquette Site) * (β' - β))) * partitionG G (Site := Site) β
        ≤ partitionG G (Site := Site) β' ∧
      partitionG G (Site := Site) β' ≤ partitionG G (Site := Site) β := by
  constructor
  · unfold partitionG
    rw [← integral_const_mul]
    refine integral_mono ((integrable_boltz' G β).const_mul _) (integrable_boltz' G β')
      fun U => ?_
    simp only [boltz_eq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right (unitAction_le G U) (sub_nonneg.2 h)]
  · refine integral_mono (integrable_boltz' G β') (integrable_boltz' G β) fun U => ?_
    simp only [boltz_eq]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (unitAction_nonneg G U) (sub_nonneg.2 h)]

theorem log_partition_sandwich {β β' : ℝ} (h : β ≤ β') :
    Real.log (partitionG G (Site := Site) β) - 2 * Fintype.card (Plaquette Site) * (β' - β)
        ≤ Real.log (partitionG G (Site := Site) β') ∧
      Real.log (partitionG G (Site := Site) β') ≤ Real.log (partitionG G (Site := Site) β) := by
  obtain ⟨h1, h2⟩ := partition_sandwich G (Site := Site) h
  have p := partition_pos' G (Site := Site) β
  refine ⟨?_, Real.log_le_log (partition_pos' G β') h2⟩
  have := Real.log_le_log (mul_pos (Real.exp_pos _) p) h1
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at this
  linarith

end Site

/-- **Positivity** of the partition function at every real `β` and every side vector. -/
theorem ZqG_pos (β : ℝ) (N : Fin 4 → ℕ) : 0 < R5.ZqG G β N := by
  unfold R5.ZqG
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    exact partition_pos' G β
  · exact one_pos

/-- **Analyticity** in the coupling, at every real `β`. -/
theorem analyticAt_ZqG (N : Fin 4 → ℕ) (β : ℝ) : AnalyticAt ℝ (fun β => R5.ZqG G β N) β := by
  unfold R5.ZqG
  split_ifs with h
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    exact analyticAt_partition G β
  · exact analyticAt_const

theorem continuous_ZqG (N : Fin 4 → ℕ) : Continuous fun β => R5.ZqG G β N :=
  continuous_iff_continuousAt.2 fun β => (analyticAt_ZqG G N β).continuousAt

/-- The defect is real analytic in `β`, at every real `β` and every `L`. -/
theorem analyticAt_defect (L : ℕ) (β : ℝ) : AnalyticAt ℝ (fun β => defect G β L) β := by
  unfold defect E8.seed0 R5.FwG
  exact (analyticAt_const.mul ((analyticAt_ZqG G _ β).log (ZqG_pos G β _))).sub
    ((analyticAt_ZqG G _ β).log (ZqG_pos G β _))

theorem continuous_defect (L : ℕ) : Continuous fun β => defect G β L :=
  continuous_iff_continuousAt.2 fun β => (analyticAt_defect G L β).continuousAt

theorem log_ZqG_sandwich (N : Fin 4 → ℕ) {β β' : ℝ} (h : β ≤ β') :
    Real.log (R5.ZqG G β N) - 12 * (∏ μ, (N μ : ℝ)) * (β' - β) ≤ Real.log (R5.ZqG G β' N) ∧
      Real.log (R5.ZqG G β' N) ≤ Real.log (R5.ZqG G β N) := by
  by_cases hN : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    rw [R5.Zq_eq, R5.Zq_eq]
    have := log_partition_sandwich G (Site := R5.QTorus N) h
    rw [card_plaquette, Fintype.card_pi] at this
    simp only [ZMod.card] at this
    push_cast at this
    refine ⟨?_, this.2⟩
    linarith [this.1]
  · simp only [R5.ZqG, dif_neg hN, Real.log_one, le_refl, and_true, zero_sub, neg_nonpos]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h)

/-- **Explicit Lipschitz bound**: the defect at scale `L` moves by at most `192 L⁴ |β' − β|`. -/
theorem abs_defect_sub_le (L : ℕ) {β β' : ℝ} (h : β ≤ β') :
    |defect G β' L - defect G β L| ≤ 192 * (L : ℝ) ^ 4 * (β' - β) := by
  obtain ⟨a1, a2⟩ := log_ZqG_sandwich G ![L, 2 * L, 2 * L, 2 * L] h
  obtain ⟨b1, b2⟩ := log_ZqG_sandwich G ![2 * L, 2 * L, 2 * L, 2 * L] h
  have ea : ∏ μ, ((![L, 2 * L, 2 * L, 2 * L] μ : ℕ) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four]; ring
  have eb : ∏ μ, ((![2 * L, 2 * L, 2 * L, 2 * L] μ : ℕ) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four]; ring
  rw [ea] at a1
  rw [eb] at b1
  unfold defect E8.seed0 R5.FwG
  rw [abs_le]
  constructor <;> linarith

end YangMills.TrackB
