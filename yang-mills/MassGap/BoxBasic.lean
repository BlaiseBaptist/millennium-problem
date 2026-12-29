import MassGap.BoxTest

/-! Elementary bounds on `partitionFunction`: continuity of the box energy, `0 ≤ E ≤ 2 |P|`,
and `0 < Z ≤ 1` for `β ≥ 0`. Only a probability measure on the group is needed here;
invariance is not used. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory

variable {g : GaugeGroup} {L : Axis → ℕ+}

instance GaugeGroup.instSecondCountableImage (g : GaugeGroup) :
    SecondCountableTopology g.image := by
  haveI : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    inferInstanceAs (SecondCountableTopology
      (Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)))
  exact inferInstanceAs (SecondCountableTopology (g.image : Set (UnitaryRepresentation g.n)))

/-- The normalized trace of a group element lies in `[-1, 1]`. -/
theorem abs_re_trace_div_le_one (u : g.image) :
    |(u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)| ≤ 1 := by
  have hn : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  rw [abs_div, abs_of_pos hn, div_le_one hn]
  calc |(u.val.val.trace).re| ≤ ‖u.val.val.trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i, u.val.val i i‖ := rfl
    _ ≤ ∑ i, ‖u.val.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary u.val.property i i
    _ = _ := by simp

theorem boxEnergy_nonneg (U : BoxConfiguration g L) : 0 ≤ boxEnergy U :=
  Finset.sum_nonneg fun p _ => by
    have := (abs_le.1 (abs_re_trace_div_le_one (boxPlaquette U p.1 p.2.val.1 p.2.val.2))).2
    linarith

theorem boxEnergy_le (U : BoxConfiguration g L) :
    boxEnergy U ≤ 2 * Fintype.card (BoxSite L × Directions) := by
  have h : boxEnergy U ≤ ∑ _p : BoxSite L × Directions, (2 : ℝ) :=
    Finset.sum_le_sum fun p _ => by
      have := (abs_le.1 (abs_re_trace_div_le_one (boxPlaquette U p.1 p.2.val.1 p.2.val.2))).1
      linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem continuous_boxPlaquette (x : BoxSite L) (i j : Axis) :
    Continuous fun U : BoxConfiguration g L => boxPlaquette U x i j := by
  unfold boxPlaquette
  fun_prop

theorem continuous_boxEnergy : Continuous fun U : BoxConfiguration g L => boxEnergy U := by
  unfold boxEnergy
  refine continuous_finsetSum _ fun p _ => continuous_const.sub (Continuous.div_const ?_ _)
  exact Complex.continuous_re.comp ((continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_boxPlaquette p.1 _ _))).matrix_trace)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem integrable_boxWeight (hβ : 0 ≤ β) :
    Integrable (fun U : BoxConfiguration g L => Real.exp (-β * boxEnergy U))
      (Measure.pi fun _ => haar) := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul continuous_boxEnergy)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ (boxEnergy_nonneg U)])

/-- The explicit lower bound `exp (-2β |P|) ≤ Z`. -/
theorem exp_le_partitionFunction (hβ : 0 ≤ β) (L : Axis → ℕ+) :
    Real.exp (-β * (2 * Fintype.card (BoxSite L × Directions))) ≤
      partitionFunction g haar β L := by
  calc _ = ∫ _U : BoxConfiguration g L,
          Real.exp (-β * (2 * Fintype.card (BoxSite L × Directions)))
            ∂(Measure.pi fun _ => haar) := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_boxWeight haar hβ) fun U =>
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (boxEnergy_le U) hβ])

theorem partitionFunction_pos (hβ : 0 ≤ β) (L : Axis → ℕ+) :
    0 < partitionFunction g haar β L :=
  (Real.exp_pos _).trans_le (exp_le_partitionFunction haar hβ L)

theorem partitionFunction_le_one (hβ : 0 ≤ β) (L : Axis → ℕ+) :
    partitionFunction g haar β L ≤ 1 := by
  calc partitionFunction g haar β L
      ≤ ∫ _U : BoxConfiguration g L, (1 : ℝ) ∂(Measure.pi fun _ => haar) :=
        integral_mono (integrable_boxWeight haar hβ) (integrable_const _) fun U =>
          Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ (boxEnergy_nonneg U)])
    _ = 1 := by simp

end YangMills

#print axioms YangMills.partitionFunction_pos
#print axioms YangMills.partitionFunction_le_one
