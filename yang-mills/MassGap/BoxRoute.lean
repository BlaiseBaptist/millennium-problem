import MassGap.Cluster
import MassGap.Graded

/-! # The box route in its weakest form so far

**The mass gap is not proved.** `GradedCondition` replaces `BoxCondition` and `SlabGrowth` replaces `SmoothInBoxes`. Both are
**open** for every group at weak coupling. See `Graded.md` and `Cluster.md`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalBox

variable {g : GaugeGroup}

/-- **For one sector: the graded criterion and slow growth in slabs give `LocalDecay`.** Both clauses are **open**. -/
theorem localDecay_of_graded_slabs {C : WilsonFamily g} (real : Upstream.Realizes C) (graded : GradedCondition C (whole C))
    (grow : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → SlabGrowth C κ ε) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_gap_slabs real (gapCondition_of_graded (boxesPositive_whole C) graded) grow

/-- **SU(2)**, from the published existence theorem and two **open** clauses. -/
theorem su2_massGapStrong_of_graded_slabs (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      GradedCondition C (whole C) ∧ ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → SlabGrowth C κ ε) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_graded_slabs hC.upstream (openBox B C hC).1 (openBox B C hC).2

end YangMills.LocalBox
