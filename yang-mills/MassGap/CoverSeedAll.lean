import MassGap.CoverSeedGap
import MassGap.ConversePair
import MassGap.GradedAll

/-! # The whole strong goal from one box for each group

**The mass gap is not proved.** `yangMillsMassGapStrong_of_boxes` gives the strong goal for all connected simple groups from:

* `published`: the published theorem with the published property `PowerInsertions` of its family. A hypothesis here;
* `covers`: **assumed**, classical: a cover for the groups that are neither simply connected nor quotients of some `SU(N)`;
* `pair`: **open**, simply connected groups: `Converse.OnePair`, one pair of typical slices on one torus of fixed physical size;
* `seed`: **open**, the other groups: `ClassSeed`, one inequality for the flux class zero on one torus of fixed physical size;
* `bridge`: **not proved**, the other groups: `ClassBridge`, structure without a gap. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.CoverSeed
open GradedAll LocalBox

/-- **The strong goal for all connected simple groups, from one box for each group.** -/
theorem yangMillsMassGapStrong_of_boxes (published : PublishedWithPowers) (covers : CoversAssumed)
    (pair : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → ∃ Q : ℕ+, Converse.OnePair C Q 0.01 0.001)
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → ClassSeed (coverOf covers g hg hc hs) C)
    (bridge : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → ClassBridge (coverOf covers g hg hc hs) C) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  by_cases hs : SimplyConnectedSpace g.image
  · exact ⟨B, C, real.withMassGap (real.localDecay_of_seed
      ((Converse.seedAlongCouplings_iff_onePair real.upstream.construction.1 (by norm_num) (by norm_num) (by norm_num)).2 (pair g hg hs B C real ins)))⟩
  · exact ⟨B, C, real.withMassGap_of_pairDecay
      (pairDecay_of_seed real.upstream ins _ (seed g hg hc hs B C real ins) (bridge g hg hc hs B C real ins))⟩

end YangMills.CoverSeed

#print axioms YangMills.CoverSeed.yangMillsMassGapStrong_of_boxes
