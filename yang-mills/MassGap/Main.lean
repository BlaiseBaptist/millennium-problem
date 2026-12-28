import MassGap.GoalStrong

/-! The goal. This file holds the project's only `sorry`. The mass gap is NOT proved
until `check.sh --final` passes. -/

/-- Every property of the published existence theorem, and a mass gap in the selected phase, for
every connected simple group. It implies the earlier goal `YangMillsMassGap`
(`YangMillsMassGapStrong.weaken`). -/
theorem YangMills.existenceAndMassGap : YangMills.YangMillsMassGapStrong := by
  sorry
