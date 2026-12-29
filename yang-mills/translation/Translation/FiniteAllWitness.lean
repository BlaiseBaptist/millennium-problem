import Translation.InsertionsWitness
import MassGap.FiniteAll

/-! # The strong goal from the finite criterion and pair decay, for the named published families

**The mass gap is not proved.** As `AnyUnitWitness.lean`, with the clauses of `MassGap/FiniteAll.lean`. The published theorem is not a
hypothesis: its compiled proof is used. What is left is **open**, about the named families only:

* for simply connected groups, `Finite.FiniteCriterion`;
* for the other groups, `WilsonFamily.PairDecay`. No covers are assumed. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions

/-- **The strong goal for all connected simple groups**, from **open** clauses about the named families. -/
theorem yangMillsMassGapStrong_of_finite_or_pairDecay
    (clauses : ∀ (g : GaugeGroup) (hg : g.IsSimple), g.IsConnected → FiniteAll.Clauses g (family g hg)) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, h⟩ := realizes g hg
  exact FiniteAll.massGapStrongFor_of_clauses h (clauses g hg hc)

/-- **One group**: the **open** clauses about its named family. -/
theorem massGapStrongFor_of_finite_or_pairDecay (g : GaugeGroup) (hg : g.IsSimple) (h : FiniteAll.Clauses g (family g hg)) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨B, r⟩ := realizes g hg
  exact FiniteAll.massGapStrongFor_of_clauses r h

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_finite_or_pairDecay
#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_finite_or_pairDecay
