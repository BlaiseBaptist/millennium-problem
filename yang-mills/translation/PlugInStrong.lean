import @PUBLISHED_THEOREM@
import Translation.Strong

/-! The strong goal with the published theorem itself plugged in. `translate-strong.sh` fills in
the import, as `translate.sh` does for `PlugIn.lean`. In each result the only hypotheses left are
the **open** lattice ones. With the statement-only import, `sorryAx` below is the published
theorem's own `sorry`. -/

set_option autoImplicit false
namespace YangMills

theorem publishedMassGap_of_openDecay
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) : PublishedMassGap :=
  publishedMassGap_of_localDecay jointExistence openDecay

theorem strongGoal_of_openDecay
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) : YangMillsMassGapStrong :=
  (publishedMassGap_of_openDecay openDecay).strong

theorem strongGoal_of_openSeed_or_openDecay
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        run.family.SeedAlongCouplings)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free →
        ∃ m : ℝ, 0 < m ∧ run.family.LocalDecay m) : YangMillsMassGapStrong :=
  (publishedMassGap_of_seed_or_localDecay jointExistence openSeed openDecay).strong

theorem su2_strongGoal_of_openSeed
    (openSeed : ∀ (free : Maxwell.Reference Sanity.SU2) (run : Wilson.Construction Sanity.SU2),
      run.Realizes free → run.family.SeedAlongCouplings) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  (su2_publishedMassGap jointExistence openSeed).strong

end YangMills

#print axioms YangMills.jointExistence
#print axioms YangMills.publishedMassGap_of_openDecay
#print axioms YangMills.strongGoal_of_openDecay
#print axioms YangMills.strongGoal_of_openSeed_or_openDecay
#print axioms YangMills.su2_strongGoal_of_openSeed
