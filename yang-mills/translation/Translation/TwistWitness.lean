import Translation.InsertionsWitness
import MassGap.LocalClauseReferee

/-! # The strong goal from the box test with light centre fluxes, for the named published families

**The mass gap is not proved.** As `BoxesWitness.lean`, with the clauses of `MassGap/LocalClauseMain.lean`. The published theorem is not a
hypothesis: its compiled proof is used. The hypotheses left are **open** seeds, about the named families only:

* `seed`: simply connected groups: `LocalClause.TwistSeed` for some finite abelian group in the centre;
* `seed'`: the other groups: `LocalClause.TwistSeed`, or `CoverSeed.Neutral.ClassNeutralSeed` for some finite cover;
* `SU(2)`: `LocalClause.TwoSeed` for the centre `{1, -1}`. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox LocalClause
open YangMills.CoverSeed.Neutral (ClassNeutralSeed pairDecay_of_classNeutral)

/-- **The strong goal for all connected simple groups**, from one **open** seed for each named family. -/
theorem yangMillsMassGapStrong_of_twist
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple), g.IsConnected → SimplyConnectedSpace g.image →
      ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z (family g hg))
    (seed' : ∀ (g : GaugeGroup) (hg : g.IsSimple), g.IsConnected → ¬ SimplyConnectedSpace g.image →
      (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z (family g hg)) ∨
        ∃ κ : FiniteCover g, ClassNeutralSeed κ (family g hg)) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, real⟩ := realizes g hg
  by_cases hs : SimplyConnectedSpace g.image
  · obtain ⟨A, _, _, Z, h⟩ := seed g hg hc hs
    exact ⟨B, _, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z h)⟩
  · rcases seed' g hg hc hs with ⟨A, _, _, Z, h⟩ | ⟨κ, h⟩
    · exact ⟨B, _, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z h)⟩
    · exact ⟨B, _, real.withMassGap_of_pairDecay (pairDecay_of_classNeutral real.upstream (family_powerInsertions g hg) κ h)⟩

/-- **`SU(2)`**: one **open** seed with two alternatives for its named family. -/
theorem SU2.massGapStrong_of_two (seed : TwoSeed centreSU2 (family Sanity.SU2 Sanity.SU2_isSimple)) : YangMillsMassGapStrongFor Sanity.SU2 := by
  obtain ⟨B, real⟩ := realizes Sanity.SU2 Sanity.SU2_isSimple
  exact SU2_massGapStrong_of_two real seed

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_twist
#print axioms YangMills.PublishedInsertions.SU2.massGapStrong_of_two
