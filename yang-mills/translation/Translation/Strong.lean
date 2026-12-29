import Translation.Full
import MassGap.StrongAssembly

/-! # The strong goal from the published statement and the open lattice hypotheses

`PublishedMassGap` is the published statement for connected groups with a mass gap added to every
limit. Apart from `HasMassGap` it is written in the published definitions only, and it implies
`YangMillsMassGapStrong`. Nothing here proves it: each theorem has an **open** lattice hypothesis,
`openDecay` or `openSeed`, asked only of the published constructions `run.Realizes free`. -/

set_option autoImplicit false
namespace YangMills
open Filter Function

/-- The published statement for `g`, and every limit that the construction selects has a gap. -/
def PublishedMassGapFor (g : GaugeGroup) : Prop :=
  ∃ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free ∧
    ∀ (p : ℕ → ℕ) (increasing : StrictMono p),
      (run.refine p increasing).hierarchy.theory.HasMassGap

def PublishedMassGap : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  PublishedMassGapFor g

/-- The published form implies the form in our definitions. -/
theorem PublishedMassGapFor.strong {g : GaugeGroup} (h : PublishedMassGapFor g) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨free, run, ⟨tr, D, values, fixed, limits⟩, gap⟩ := h
  exact ⟨Translation.reference free, run.family, Translation.trajectory tr,
    Translation.wilsonData D, values, Translation.fixedPointReturns fixed, fun p hp =>
      ⟨(run.refine p hp).indices, (run.refine p hp).increasing,
        Translation.ours (run.refine p hp).hierarchy, Translation.stressData _,
        Translation.fullContinuumLimit (limits p hp), gap p hp⟩⟩

theorem PublishedMassGap.strong (h : PublishedMassGap) : YangMillsMassGapStrong :=
  fun g hg hc => (h g hg hc).strong

/-- One published construction: local decay gives the gap in every limit it selects. -/
theorem Translation.hasMassGap {g : GaugeGroup} {free : Maxwell.Reference g}
    {run : Wilson.Construction g} (h : run.Realizes free)
    (dec : ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) (p : ℕ → ℕ) (hp : StrictMono p) :
    (run.refine p hp).hierarchy.theory.HasMassGap := by
  obtain ⟨-, _, _, -, limits⟩ := h
  exact (Translation.fullContinuumLimit (limits p hp)).hasMassGap
    (hp.comp (run.refine p hp).increasing) dec

/-- **All connected simple groups.** `openDecay` is open. -/
theorem publishedMassGap_of_localDecay (published : PublishedStatement)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) : PublishedMassGap := by
  intro g hg hc
  obtain ⟨free, run, h⟩ := published g hg
  exact ⟨free, run, h, Translation.hasMassGap h (openDecay g hg hc free run h)⟩

/-- **The box test for simply connected groups, local decay for the others.** Both are open. -/
theorem publishedMassGap_of_seed_or_localDecay (published : PublishedStatement)
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        run.family.SeedAlongCouplings)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) : PublishedMassGap :=
  publishedMassGap_of_localDecay published fun g hg hc free run h => by
    by_cases hs : SimplyConnectedSpace g.image
    · exact (Translation.fullRealizes h).localDecay_of_seed (openSeed g hg hs free run h)
    · exact openDecay g hg hc hs free run h

/-- **SU(2).** `openSeed` is open. -/
theorem su2_publishedMassGap (published : PublishedStatement)
    (openSeed : ∀ (free : Maxwell.Reference Sanity.SU2) (run : Wilson.Construction Sanity.SU2),
      run.Realizes free → run.family.SeedAlongCouplings) :
    PublishedMassGapFor Sanity.SU2 := by
  obtain ⟨free, run, h⟩ := published Sanity.SU2 Sanity.SU2_isSimple
  exact ⟨free, run, h, Translation.hasMassGap h
    ((Translation.fullRealizes h).localDecay_of_seed (openSeed free run h))⟩

end YangMills
