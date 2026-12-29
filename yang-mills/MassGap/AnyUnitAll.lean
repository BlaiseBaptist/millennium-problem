import MassGap.AnyUnit
import MassGap.AnyUnitSector
import MassGap.GradedAll

/-! # The whole strong goal from the criteria with no unit of length

**The mass gap is not proved.** `yangMillsMassGapStrong_of_anyUnit` is `yangMillsMassGapStrong_of_graded` with both clauses in cells of any size:

* `one`: **open**, for simply connected groups: `Ultra.FreeUnit`;
* `flux`: **open**, for the other groups: `FluxAnyUnit` in the flux sectors, that is `CoreAnyUnit` and the weak ultraviolet clause.
  Not refuted, but **expected to be false**, whatever the size of the cells (`Averaged.md`, section 11).

`published` and `covers` are as in `GradedAll.lean`. `yangMillsMassGapStrong_of_method` leaves the clause for the flux sectors free. Another clause
is put in by proving its `use`. Nothing else changes. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.AnyUnitAll
open LocalBox FluxCover GradedAll
open YangMills.FluxReach (fluxCoreBy isOpen_sparseBy)

variable {g : GaugeGroup}

/-! ## The flux sectors -/

/-- The size of a small field in `FluxCover.ruleReached`. It depends on the cover only. -/
def small (κ : YangMills.FluxCover g) : ℝ := (ruleReached κ).choose

/-- The number of defects per block in `FluxCover.ruleReached`. It depends on the cover only. -/
def defects (κ : YangMills.FluxCover g) : ℕ := (ruleReached κ).choose_spec.choose

/-- The flux sectors of a family. -/
def fluxSectors (C : WilsonFamily g) (κ : YangMills.FluxCover g) : ∀ N p, LocalSectors C N p := sectors C κ (small κ) (defects κ)

/-- The weak ultraviolet clause. **Open.** -/
def SlowGrowth (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → CoreSlow C S r ε

/-- What is asked of the flux sectors. **Open.** Only the first part mentions the new cells. -/
def FluxAnyUnit (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop := CoreAnyUnit C S ∧ SlowGrowth C S

theorem fluxAnyUnit_of_graded {C : WilsonFamily g} {S : ∀ N p, LocalSectors C N p} (h : GradedCore C S) (h' : SlowGrowth C S) :
    FluxAnyUnit C S := ⟨coreAnyUnit_of_gradedCore h, h'⟩

/-- **`LocalDecay` for a group with a finite central cover**, from the two open clauses in the flux sectors. -/
theorem localDecay_of_fluxAnyUnit (κ : YangMills.FluxCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) (ins : PowerInsertions C)
    (h : FluxAnyUnit C (fluxSectors C κ)) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  have even := Ultra.even_period real
  obtain ⟨hδ, hc, hr⟩ := (ruleReached κ).choose_spec.choose_spec
  exact localDecay_of_coreAnyUnit real (S := fluxSectors C κ) (G := fluxCoreBy (defects κ) C (coverAt κ (small κ)))
    (fun N p => haveI := borel_configuration (g := g) (Transfer.side C N p)
      (isOpen_sparseBy (defects κ) (coverAt κ (small κ)) _ _ _).measurableSet)
    (fun N p Q hQ => CellRule.tiled _ _ hQ (even p)) (fun N p Q j Y U hU => glue_pos_rule _ _ _ Y j U hU) h.1 h.2
    (coreCovered_of_reached (coreReached_of_rule (hr C)))
    (coreRare_of_power ins (powerRare κ hc real.construction.1 (fun p => even_iff_two_dvd.2 (even p)) hδ))

/-! ## All groups -/

/-- **All connected simple groups, with any clause `Flux` for the flux sectors** that gives the gap (`use`). `one` and `flux` are **open**. -/
theorem yangMillsMassGapStrong_of_method (published : PublishedWithPowers) (covers : CoversAssumed)
    (Flux : ∀ {g : GaugeGroup}, YangMills.FluxCover g → WilsonFamily g → Prop)
    (use : ∀ {g : GaugeGroup} (κ : YangMills.FluxCover g) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      PowerInsertions C → Flux κ C → Strong.RealizesWith B C fun T => T.theory.HasMassGap)
    (one : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → Ultra.FreeUnit C)
    (flux : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → Flux (coverOf covers g hg hc hs) C) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  refine ⟨B, C, ?_⟩
  by_cases hs : SimplyConnectedSpace g.image
  · exact real.withMassGap (Ultra.localDecay_of_freeUnit real.upstream (one g hg hs B C real ins))
  · exact use _ B C real ins (flux g hg hc hs B C real ins)

/-- **The strong goal for all connected simple groups, with no unit of length.** `published` is the published theorem. `covers` is assumed
(classical). `one` and `flux` are **open**. -/
theorem yangMillsMassGapStrong_of_anyUnit (published : PublishedWithPowers) (covers : CoversAssumed)
    (one : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → Ultra.FreeUnit C)
    (flux : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → FluxAnyUnit C (fluxSectors C (coverOf covers g hg hc hs))) :
    YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_method published covers (fun κ C => FluxAnyUnit C (fluxSectors C κ))
    (fun κ _ _ real ins h => real.withMassGap (localDecay_of_fluxAnyUnit κ real.upstream ins h)) one flux

/-- What is asked of one family. **Open.** -/
def Clauses (covers : CoversAssumed) (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (C : WilsonFamily g) : Prop :=
  (SimplyConnectedSpace g.image → Ultra.FreeUnit C) ∧
    ∀ hs : ¬ SimplyConnectedSpace g.image, FluxAnyUnit C (fluxSectors C (coverOf covers g hg hc hs))

/-- One group and one family. -/
theorem massGapStrongFor_of_clauses (covers : CoversAssumed) (hg : g.IsSimple) (hc : g.IsConnected) {B : Strong.Maxwell.Reference g}
    {C : WilsonFamily g} (real : Strong.Realizes B C) (ins : PowerInsertions C) (h : Clauses covers g hg hc C) : YangMillsMassGapStrongFor g := by
  refine ⟨B, C, real.withMassGap ?_⟩
  by_cases hs : SimplyConnectedSpace g.image
  · exact Ultra.localDecay_of_freeUnit real.upstream (h.1 hs)
  · exact localDecay_of_fluxAnyUnit _ real.upstream ins (h.2 hs)

end YangMills.AnyUnitAll

#print axioms YangMills.AnyUnitAll.massGapStrongFor_of_clauses
#print axioms YangMills.AnyUnitAll.localDecay_of_fluxAnyUnit
#print axioms YangMills.AnyUnitAll.yangMillsMassGapStrong_of_method
#print axioms YangMills.AnyUnitAll.yangMillsMassGapStrong_of_anyUnit
