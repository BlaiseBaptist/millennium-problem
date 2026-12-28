import MassGap.AssemblySU2
import MassGap.TransferMain

/-! # The whole goal from two hypotheses

Every connected simple group at once. Neither hypothesis is proved here: `published` is the
published existence theorem, which we have not verified, and `openGap` is the open problem. For
groups that are not simply connected the box test can fail because of flux sectors, so the open
part is stated as the lattice gap itself, not as a box test.

**Superseded for those groups.** `PhysicalGap` is expected to be false there, because of magnetic flux
sectors. Use `yangMillsMassGap_of_seed_or_localDecay` in `OtherGroups.lean`. -/

namespace YangMills

/-- A passing box gives a mass gap in the continuum theory. No hypothesis is left. -/
theorem boxTransferWithLaws : BoxTransferWithLaws :=
  boxTransferWithLaws_of_hamiltonian Spectrum.euclideanToHamiltonian

/-- **The goal for all groups.** `openGap` is open: correlations of the published lattice family
decay at a rate that is positive in physical units. -/
theorem yangMillsMassGap_of_physicalGap (published : UpstreamExistence)
    (openGap : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ∀ C : WilsonFamily g,
      Upstream.Realizes C → ∃ m : ℝ, 0 < m ∧ PhysicalGap C m) : YangMillsMassGap := by
  intro g hg hc
  obtain ⟨C, hC⟩ := published g hg
  exact massGap_of_realizes Spectrum.euclideanToHamiltonian hC (openGap g hg hc C hC)

/-- The same with the box test where it is expected to hold, and the gap itself elsewhere. -/
theorem yangMillsMassGap_of_seed (published : UpstreamExistence)
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ C : WilsonFamily g, Upstream.Realizes C → C.SeedAlongCouplings)
    (openGap : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ C : WilsonFamily g, Upstream.Realizes C → ∃ m : ℝ, 0 < m ∧ PhysicalGap C m) :
    YangMillsMassGap :=
  yangMillsMassGap_of_physicalGap published fun g hg hc C hC => by
    by_cases hs : SimplyConnectedSpace g.image
    · exact physicalGap_of_seedAlongCouplings hC.construction.1 (openSeed g hg hs C hC)
    · exact openGap g hg hc hs C hC

end YangMills
