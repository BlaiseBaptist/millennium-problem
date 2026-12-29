import MassGap.FluxCoverSUQuot
import MassGap.UltraGraded

/-! # The whole strong goal from the graded criterion

**The mass gap is not proved.** `yangMillsMassGapStrong_of_graded` gives `YangMillsMassGapStrong`, all connected simple groups, from:

* `published`: the published theorem, together with the published property `PowerInsertions` of its family. In this project both are read off
  the compiled proof (`translation/Translation/InsertionsWitness.lean`, `exists_powerInsertions`). Here they are a hypothesis;
* `covers`: **assumed**, classical (`FluxCover.md`): a `TextbookCover` for every group that is not simply connected and is not a quotient of
  some `SU(N)`. For quotients of `SU(N)`, `SO(3)` among them, the cover is proved;
* `one`: **open**, for simply connected groups: the graded criterion for the measure as a whole;
* `flux`: for the other groups: `FluxClauses` in the flux sectors. Not refuted, but **expected to be false** (`Averaged.md`, section 11).

To drop `CoreGrowth`, change `FluxClauses` and the proof of `localDecay_of_clauses`. Nothing else mentions it. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.GradedAll
open LocalBox FluxCover

variable {g : GaugeGroup}

/-! ## The clauses -/

/-- The published theorem, with the published property `PowerInsertions` of the family it constructs. -/
def PublishedWithPowers : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C

/-- What is asked of the flux sectors. **Open.** -/
def FluxClauses (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop := GradedCore C S ∧ CoreGrowth C S

/-- The size of a small field, from `FluxCover.ruleReached`. It depends on the cover only. -/
def delta (κ : YangMills.FluxCover g) : ℝ := (exists_localDecay_of_graded κ).choose

/-- The number of defects per block, from `FluxCover.ruleReached`. It depends on the cover only. -/
def count (κ : YangMills.FluxCover g) : ℕ := (exists_localDecay_of_graded κ).choose_spec.choose

/-- The flux sectors of a family. -/
def fluxSectors (C : WilsonFamily g) (κ : YangMills.FluxCover g) : ∀ N p, LocalSectors C N p := sectors C κ (delta κ) (count κ)

theorem localDecay_of_clauses (κ : YangMills.FluxCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) (ins : PowerInsertions C)
    (h : FluxClauses C (fluxSectors C κ)) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  (exists_localDecay_of_graded κ).choose_spec.choose_spec.2.2 C real h.1 h.2 ins

/-! ## The covers -/

/-- The covers that are still **assumed**: groups that are not simply connected and not quotients of some `SU(N)`. -/
def CoversAssumed : Type 1 := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image → ¬ SUn.IsSUQuotient g → TextbookCover g

open Classical in
/-- The proved cover for a quotient of `SU(N)`, the assumed one otherwise. -/
def coverOf (covers : CoversAssumed) (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) :
    YangMills.FluxCover g :=
  if h : SUn.IsSUQuotient g then SUn.quotientCover h else (covers g hg hc hs h).toFluxCover

/-! ## The theorem -/

/-- What is asked of one family. **Open.** -/
def Clauses (covers : CoversAssumed) (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (C : WilsonFamily g) : Prop :=
  (SimplyConnectedSpace g.image → GradedCondition C (whole C)) ∧
    ∀ hs : ¬ SimplyConnectedSpace g.image, FluxClauses C (fluxSectors C (coverOf covers g hg hc hs))

/-- One group and one family. -/
theorem massGapStrongFor_of_clauses (covers : CoversAssumed) (hg : g.IsSimple) (hc : g.IsConnected) {B : Strong.Maxwell.Reference g}
    {C : WilsonFamily g} (real : Strong.Realizes B C) (ins : PowerInsertions C) (h : Clauses covers g hg hc C) : YangMillsMassGapStrongFor g := by
  refine ⟨B, C, real.withMassGap ?_⟩
  by_cases hs : SimplyConnectedSpace g.image
  · exact Ultra.localDecay_of_graded_only real.upstream (h.1 hs)
  · exact localDecay_of_clauses _ real.upstream ins (h.2 hs)

/-- **The strong goal for all connected simple groups.** `published` is the published theorem. `covers` is assumed (classical). `one` and `flux` are
**open**. They are asked only of families with the published properties. -/
theorem yangMillsMassGapStrong_of_graded (published : PublishedWithPowers) (covers : CoversAssumed)
    (one : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → GradedCondition C (whole C))
    (flux : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → FluxClauses C (fluxSectors C (coverOf covers g hg hc hs))) :
    YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  exact massGapStrongFor_of_clauses covers hg hc real ins ⟨fun hs => one g hg hs B C real ins, fun hs => flux g hg hc hs B C real ins⟩

/-- The same from `UpstreamFullExistence`, which does not mention `PowerInsertions`. The property is then asked of every family that realizes the
published statement, which is more than is proved for the published one. -/
theorem yangMillsMassGapStrong_of_graded' (published : UpstreamFullExistence)
    (powers : ∀ (g : GaugeGroup) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), g.IsSimple → Strong.Realizes B C → PowerInsertions C)
    (covers : CoversAssumed)
    (one : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → GradedCondition C (whole C))
    (flux : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → FluxClauses C (fluxSectors C (coverOf covers g hg hc hs))) :
    YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_graded (fun g hg => by obtain ⟨B, C, h⟩ := published g hg; exact ⟨B, C, h, powers g B C hg h⟩) covers one flux

end YangMills.GradedAll

#print axioms YangMills.GradedAll.yangMillsMassGapStrong_of_graded
#print axioms YangMills.GradedAll.yangMillsMassGapStrong_of_graded'
