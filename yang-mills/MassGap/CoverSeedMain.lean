import MassGap.BridgeOperatorProof
import MassGap.CoversFundamental
import MassGap.GradedAll

/-! # The whole strong goal from one box for each group

**The mass gap is not proved.** `yangMillsMassGapStrong_of_box` gives the strong goal for all connected simple groups from two hypotheses:

* `published`: the published theorem with the published property `PowerInsertions` of its family. It is a hypothesis in this file;
* `seed`: **open**, and nothing else is: `ClassSeed` for a simply connected cover, one inequality for the flux class zero on one torus of fixed physical size.

Two former hypotheses are theorems now. `BridgeOp.classBridge` proves the structure `ClassBridge` for every finite central cover. `Covers.exists_simplyConnected_cover` proves that every
connected simple group has a finite central cover by a simply connected group. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.CoverSeed
open GradedAll LocalBox

variable {g : GaugeGroup}

/-! ## One group -/

/-- **`PairDecay` from the one-box clause alone**, for any finite central cover. `seed` is **open**. -/
theorem pairDecay_of_box_seed {C : WilsonFamily g} (real : Upstream.Realizes C) (ins : PowerInsertions C) (κ : FiniteCover g) (seed : ClassSeed κ C) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r :=
  pairDecay_of_seed real ins κ seed (BridgeOp.classBridge κ real.construction.1 fun p => even_iff_two_dvd.1 (Ultra.even_of_realizes real p))

/-- **One group and one family**, for any finite central cover. `seed` is **open**. -/
theorem massGapStrongFor_of_box {B : Strong.Maxwell.Reference g} {C : WilsonFamily g} (real : Strong.Realizes B C) (ins : PowerInsertions C) (κ : FiniteCover g)
    (seed : ClassSeed κ C) : YangMillsMassGapStrongFor g :=
  ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_box_seed real.upstream ins κ seed)⟩

/-! ## The simply connected cover -/

theorem exists_univCover (hg : g.IsSimple) (hc : g.IsConnected) : ∃ κ : FiniteCover g, SimplyConnectedSpace κ.H.image := by
  obtain ⟨K, π, sc, h1, h2, h3, h4, -⟩ := Covers.exists_simplyConnected_cover hg hc
  exact ⟨FiniteCover.ofHom π h1 h2 h3 h4, sc⟩

/-- **The simply connected cover of a connected simple group.** Nothing is assumed. -/
def univCover (hg : g.IsSimple) (hc : g.IsConnected) : FiniteCover g := (exists_univCover hg hc).choose

theorem univCover_simplyConnected (hg : g.IsSimple) (hc : g.IsConnected) : SimplyConnectedSpace (univCover hg hc).H.image := (exists_univCover hg hc).choose_spec

/-! ## The theorem -/

/-- **The strong goal for all connected simple groups, from one box for each group.** `published` is the published theorem. `seed` is **open**, and nothing else is.

`seed` hides no assumption about covers: a simply connected `κ` exists for every such group (`exists_univCover`). What it asks is sufficient for a gap, and it is more than a gap:

* one vacuum: `n` equal states have the defect `log n`, and the inequality fails;
* confinement, if the covering group has a centre: the states with electric flux must be heavy on the torus of the box;
* it is asked of every family that realizes the published statement, not of one.

If the kernel is trivial, `ClassSeed` is equivalent to the box test `SeedAlongCouplings` and to `OnePair` (`UniformReferee.lean`). -/
theorem yangMillsMassGapStrong_of_box (published : PublishedWithPowers)
    (seed : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C →
      ∃ κ : FiniteCover g, SimplyConnectedSpace κ.H.image ∧ ClassSeed κ C) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  obtain ⟨κ, -, h⟩ := seed g hg hc B C real ins
  exact massGapStrongFor_of_box real ins κ h

/-- The same with the cover `univCover`. `seed` is **open**. -/
theorem yangMillsMassGapStrong_of_univCover_box (published : PublishedWithPowers)
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      PowerInsertions C → ClassSeed (univCover hg hc) C) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_box published fun g hg hc B C real ins => ⟨univCover hg hc, univCover_simplyConnected hg hc, seed g hg hc B C real ins⟩

end YangMills.CoverSeed

#print axioms YangMills.CoverSeed.massGapStrongFor_of_box
#print axioms YangMills.CoverSeed.univCover_simplyConnected
#print axioms YangMills.CoverSeed.yangMillsMassGapStrong_of_box
#print axioms YangMills.CoverSeed.yangMillsMassGapStrong_of_univCover_box
