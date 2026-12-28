import Translation.InsertionsWitness
import MassGap.AnyUnitAll

/-! # The strong goal from the criteria with no unit of length, for the named published families

**The mass gap is not proved.** As `GradedAllWitness.lean`, with the clauses of `MassGap/AnyUnitAll.lean`. What is left:

* `covers`: **assumed**, classical;
* `clauses`: **open**: `Ultra.FreeUnit` for simply connected groups, `AnyUnitAll.FluxAnyUnit` for the others. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox GradedAll

/-- **The strong goal for all connected simple groups**, from **open** clauses about the named families and the **assumed** covers. -/
theorem yangMillsMassGapStrong_of_anyUnit (covers : CoversAssumed)
    (clauses : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected), AnyUnitAll.Clauses covers g hg hc (family g hg)) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, h⟩ := realizes g hg
  exact AnyUnitAll.massGapStrongFor_of_clauses covers hg hc h (family_powerInsertions g hg) (clauses g hg hc)

/-- **One simply connected group**: one **open** clause about its named family. -/
theorem massGapStrongFor_of_freeUnit (g : GaugeGroup) (hg : g.IsSimple) (h : Ultra.FreeUnit (family g hg)) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, r⟩ := realizes g hg
  exact ⟨B, _, r.withMassGap (Ultra.localDecay_of_freeUnit r.upstream h)⟩

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_anyUnit
#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_freeUnit
