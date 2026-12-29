import Translation.InsertionsWitness
import MassGap.GradedAll

/-! # The whole strong goal from the graded criterion about the named published families

**The mass gap is not proved.** The version of `MassGap/GradedAll.lean` with no published hypothesis: `published` is proved here (`publishedWithPowers`), from
the compiled proof of the published theorem, and the clauses are asked of one named family for each group, `family g hg`. What is left:

* `covers`: **assumed**, classical: covers of the groups that are not simply connected and not quotients of some `SU(N)`;
* `clauses`: **open**: `GradedCondition` for simply connected groups, `GradedAll.FluxClauses` for the others. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox GradedAll

/-- The published theorem with `PowerInsertions`, proved. -/
theorem publishedWithPowers : PublishedWithPowers := exists_powerInsertions

/-- **The strong goal for all connected simple groups**, from **open** clauses about the named published families and the **assumed** covers. -/
theorem yangMillsMassGapStrong_of_graded (covers : CoversAssumed)
    (clauses : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected), Clauses covers g hg hc (family g hg)) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, h⟩ := realizes g hg
  exact massGapStrongFor_of_clauses covers hg hc h (family_powerInsertions g hg) (clauses g hg hc)

/-- **One simply connected group**: one **open** clause about its named family, and nothing else. -/
theorem massGapStrongFor_of_simplyConnected (g : GaugeGroup) (hg : g.IsSimple)
    (graded : GradedCondition (family g hg) (whole (family g hg))) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, h⟩ := realizes g hg
  exact ⟨B, _, h.withMassGap (Ultra.localDecay_of_graded_only h.upstream graded)⟩

/-- **One quotient of `SU(N)`**, `SO(3)` among them: **open** clauses about its named family. The cover is proved. -/
theorem massGapStrongFor_of_quotient (g : GaugeGroup) (hg : g.IsSimple) (hq : FluxCover.SUn.IsSUQuotient g)
    (clauses : FluxClauses (family g hg) (fluxSectors (family g hg) (FluxCover.SUn.quotientCover hq))) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, h⟩ := realizes g hg
  exact ⟨B, _, h.withMassGap (localDecay_of_clauses _ h.upstream (family_powerInsertions g hg) clauses)⟩

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.publishedWithPowers
#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_graded
#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_simplyConnected
#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_quotient
