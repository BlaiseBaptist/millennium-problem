import Translation.InsertionsWitness
import MassGap.FluxCoverGraded
import MassGap.FluxCoverSmooth

/-! # The strong goal from the graded criterion about one named family

**The mass gap is not proved.** `InsertionsWitness.lean` names the published family of every simple group and proves `PowerInsertions` for it.
`FluxCoverMain.lean` proves `RuleReached` and `PowerRare` for every group with a `FluxCover`. Two clauses are left, `GradedCore` and
`CoreGrowth`. Both are **open**. There is no published hypothesis: the compiled proof of the published theorem is used.

For a general group the covering data (`TextbookCover`) are assumed too. For `SO(3)` they are proved. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox FluxCover

/-- The `δ` of `FluxCover.massGapStrongFor_of_graded`. -/
noncomputable def coverDelta {g : GaugeGroup} (κ : YangMills.FluxCover g) : ℝ := (massGapStrongFor_of_graded κ).choose

/-- The `c` of `FluxCover.massGapStrongFor_of_graded`. -/
noncomputable def coverCount {g : GaugeGroup} (κ : YangMills.FluxCover g) : ℕ := (massGapStrongFor_of_graded κ).choose_spec.choose

/-- The flux sectors of the published family. -/
noncomputable def coverSectors (g : GaugeGroup) (hg : g.IsSimple) (κ : YangMills.FluxCover g) : ∀ N p, LocalSectors (family g hg) N p :=
  sectors (family g hg) κ (coverDelta κ) (coverCount κ)

/-- **The strong goal for a group with a `FluxCover`**, from two **open** clauses about its published family. -/
theorem massGapStrongFor_of_cover (g : GaugeGroup) (hg : g.IsSimple) (κ : YangMills.FluxCover g)
    (core : GradedCore (family g hg) (coverSectors g hg κ)) (growth : CoreGrowth (family g hg) (coverSectors g hg κ)) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨B, h⟩ := realizes g hg
  exact (massGapStrongFor_of_graded κ).choose_spec.choose_spec.2.2 B _ h core growth (family_powerInsertions g hg)

/-- The same with the covering data in textbook form. They are assumed. -/
theorem massGapStrongFor_of_textbook (g : GaugeGroup) (hg : g.IsSimple) (κ : TextbookCover g)
    (core : GradedCore (family g hg) (coverSectors g hg κ.toFluxCover))
    (growth : CoreGrowth (family g hg) (coverSectors g hg κ.toFluxCover)) : YangMillsMassGapStrongFor g :=
  massGapStrongFor_of_cover g hg κ.toFluxCover core growth

/-- **The strong goal for `SO(3)`**, from two **open** clauses about one named family. Nothing else is assumed. -/
theorem SO3.massGapStrong_of_graded
    (core : GradedCore SO3.family (coverSectors LocalBox.SO3.group LocalBox.SO3.isSimple FluxCover.SO3.fluxCover))
    (growth : CoreGrowth SO3.family (coverSectors LocalBox.SO3.group LocalBox.SO3.isSimple FluxCover.SO3.fluxCover)) :
    YangMillsMassGapStrongFor LocalBox.SO3.group :=
  massGapStrongFor_of_cover _ LocalBox.SO3.isSimple FluxCover.SO3.fluxCover core growth

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_cover
#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_textbook
#print axioms YangMills.PublishedInsertions.SO3.massGapStrong_of_graded
