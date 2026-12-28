import Translation.InsertionsWitness
import MassGap.CoverSeedAll
import MassGap.FluxCoverSO3

/-! # The strong goal from one box for each group, for the named published families

**The mass gap is not proved.** As `FiniteAllWitness.lean`, with the clauses of `MassGap/CoverSeedAll.lean`. The published theorem is not a
hypothesis: its compiled proof is used. What is left, about the named families only:

* `covers`: **assumed**, classical: for the groups that are neither simply connected nor quotients of some `SU(N)`;
* `pair`: **open**, simply connected groups: `Converse.OnePair`;
* `seed`: **open**, the other groups: `CoverSeed.ClassSeed`;
* `bridge`: **unproved**, the other groups: `CoverSeed.ClassBridge`.

The versions for `SU(2)` and `SO(3)` assume no cover. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox GradedAll

/-- **The strong goal for all connected simple groups**, from one box for each named family and the **assumed** covers. -/
theorem yangMillsMassGapStrong_of_boxes (covers : CoversAssumed)
    (pair : ∀ (g : GaugeGroup) (hg : g.IsSimple), SimplyConnectedSpace g.image → ∃ Q : ℕ+, Converse.OnePair (family g hg) Q 0.01 0.001)
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image),
      CoverSeed.ClassSeed (coverOf covers g hg hc hs) (family g hg))
    (bridge : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image),
      CoverSeed.ClassBridge (coverOf covers g hg hc hs) (family g hg)) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, real⟩ := realizes g hg
  by_cases hs : SimplyConnectedSpace g.image
  · exact ⟨B, _, real.withMassGap (real.localDecay_of_seed
      ((Converse.seedAlongCouplings_iff_onePair real.upstream.construction.1 (by norm_num) (by norm_num) (by norm_num)).2 (pair g hg hs)))⟩
  · exact ⟨B, _, real.withMassGap_of_pairDecay
      (CoverSeed.pairDecay_of_seed real.upstream (family_powerInsertions g hg) _ (seed g hg hc hs) (bridge g hg hc hs))⟩

/-- **`SU(2)`**: one **open** box for its named family. -/
theorem SU2.massGapStrong_of_onePair
    (pair : ∃ Q : ℕ+, Converse.OnePair (family Sanity.SU2 Sanity.SU2_isSimple) Q 0.01 0.001) : YangMillsMassGapStrongFor Sanity.SU2 := by
  obtain ⟨B, real⟩ := realizes Sanity.SU2 Sanity.SU2_isSimple
  exact ⟨B, _, real.withMassGap (real.localDecay_of_seed
    ((Converse.seedAlongCouplings_iff_onePair real.upstream.construction.1 (by norm_num) (by norm_num) (by norm_num)).2 pair))⟩

/-- **`SO(3)`**: the **open** box in the flux class zero and the **unproved** bridge, for its named family. The cover is proved. -/
theorem SO3.massGapStrong_of_classSeed (seed : CoverSeed.ClassSeed FluxCover.SO3.fluxCover SO3.family)
    (bridge : CoverSeed.ClassBridge FluxCover.SO3.fluxCover SO3.family) : YangMillsMassGapStrongFor LocalBox.SO3.group := by
  obtain ⟨B, real⟩ := realizes LocalBox.SO3.group LocalBox.SO3.isSimple
  exact ⟨B, _, real.withMassGap_of_pairDecay
    (CoverSeed.pairDecay_of_seed real.upstream (family_powerInsertions _ _) _ seed bridge)⟩

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_boxes
#print axioms YangMills.PublishedInsertions.SU2.massGapStrong_of_onePair
#print axioms YangMills.PublishedInsertions.SO3.massGapStrong_of_classSeed
