import Translation.InsertionsWitness
import MassGap.CoverSeedMain
import MassGap.UniformReferee
import MassGap.FluxCoverSO3

/-! # The strong goal from one box for each group, for the named published families

**The mass gap is not proved.** As `FiniteAllWitness.lean`, with the clause of `MassGap/CoverSeedMain.lean`. The published theorem is not a
hypothesis: its compiled proof is used. One hypothesis is left, about the named families only:

* `seed`: **open**: `CoverSeed.ClassSeed` for a simply connected cover. Such a cover exists for every group here (`CoverSeed.exists_univCover`). The clause asks
  for one vacuum, and for confinement if the covering group has a centre. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox

/-- **The strong goal for all connected simple groups**, from one **open** box for each named family. -/
theorem yangMillsMassGapStrong_of_box
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple), g.IsConnected → ∃ κ : FiniteCover g, SimplyConnectedSpace κ.H.image ∧ CoverSeed.ClassSeed κ (family g hg)) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, real⟩ := realizes g hg
  obtain ⟨κ, -, h⟩ := seed g hg hc
  exact CoverSeed.massGapStrongFor_of_box real (family_powerInsertions g hg) κ h

/-- **`SU(2)`**: one **open** box for its named family. -/
theorem SU2.massGapStrong_of_onePair
    (pair : ∃ Q : ℕ+, Converse.OnePair (family Sanity.SU2 Sanity.SU2_isSimple) Q 0.01 0.001) : YangMillsMassGapStrongFor Sanity.SU2 := by
  obtain ⟨B, real⟩ := realizes Sanity.SU2 Sanity.SU2_isSimple
  exact CoverSeed.massGapStrongFor_of_box real (family_powerInsertions _ _) (FiniteCover.refl _)
    ((CoverSeed.Uniform.classSeed_iff_onePair _ real.upstream.construction.1).2 pair)

/-- **`SO(3)`**: the **open** box in the flux class zero, for its named family. The cover is explicit. -/
theorem SO3.massGapStrong_of_classSeed (seed : CoverSeed.ClassSeed FluxCover.SO3.fluxCover SO3.family) : YangMillsMassGapStrongFor LocalBox.SO3.group := by
  obtain ⟨B, real⟩ := realizes LocalBox.SO3.group LocalBox.SO3.isSimple
  exact CoverSeed.massGapStrongFor_of_box real (family_powerInsertions _ _) _ seed

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.yangMillsMassGapStrong_of_box
#print axioms YangMills.PublishedInsertions.SU2.massGapStrong_of_onePair
#print axioms YangMills.PublishedInsertions.SO3.massGapStrong_of_classSeed
