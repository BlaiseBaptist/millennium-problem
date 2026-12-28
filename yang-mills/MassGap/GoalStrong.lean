import MassGap.GoalStrongLaws

/-! # The goal

Approved by Blaise on 2026-12-28 as the project's goal. It replaces `YangMillsMassGap`
(`Goal.lean`), called "the approved goal" below, and implies it.
Nothing here is proved about Yang–Mills theory: `YangMillsMassGapStrong` is a statement, and
the mass gap is not proved. See `GoalStrong.md` for the comparison with `Review.md`.

`YangMillsMassGapStrong` is the whole final statement of `YangMills.jointExistence` of
`yang-mills-group/OpenAI-YM-20261104` at `c1bb5a5566b2bad9d593980d470439f815895317`
(Apache-2.0), restated in our definitions, for connected groups, with `HasMassGap` of the
selected theory added to each continuum limit. `ContinuumLimit` and `RealizesWith` copy
upstream's `Wilson.ContinuumLimit` and `Wilson.Construction.Realizes` (`Existence.lean` there),
with the changes listed in `GoalStrongLaws.lean` and these:

* upstream's `Construction` holds a function `refine` from volume sequences to a refinement
  and a hierarchy; here the refinement `q` and the hierarchy are existentially quantified, as in
  `Goal.lean`. The two forms are equivalent by the axiom of choice;
* upstream's `TraceTest` is our vendored `TraceTest` and `UnitLaws` together;
* `RealizesWith` takes a predicate on the hierarchies, so that one definition gives upstream's
  statement (`Realizes`) and the goal.

## Clauses of upstream left out

None of `Construction.Realizes`. Outside it, not carried: the separate theorem
`YangMills.perturbativeMatching` (agreement with an MS-bar scheme to all orders; its statement
fixes one Wilson family and an independent MS-bar reference, was not read in full, and would need
its own audit), and upstream's *construction* of the
free reference (`maxwellReference`), which is not needed because the statement quantifies over
references and `Maxwell.Reference` determines its data up to the choice of bases.

Proved here: the strong goal implies the approved one (`YangMillsMassGapStrong.weaken`); the
reduction carries over with the two existence inputs strengthened and the transfer input
unchanged (`yangMillsMassGapStrong_of_inputs`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter Set Function
open scoped Topology

namespace Strong
variable {g : GaugeGroup}

/-- Upstream `Wilson.ContinuumLimit` (`Existence.lean:20`), all fields. All continuum assertions
refer to the hierarchy obtained from these volumes and to the same microscopic insertions. -/
structure ContinuumLimit {B : Maxwell.Reference g} {C : WilsonFamily g}
    (lattice : WilsonData B C) (values : PeriodPointTable C)
    (volumes : ℕ → ℕ) (T : Hierarchy C) (S : Upstream.StressData T) : Prop where
  smeared : C.Converges volumes (fun v => T.correlation none (T.project ∘ v))
  pointwise (n : ℕ) (v : Fin n → C.Token) (K : Set (Points n)) :
    IsCompact K → K ⊆ WilsonFamily.separated n → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
      dist (periodValue values (volumes k) v z) (T.correlation none (T.project ∘ v) z) < ε
  reconstruction : T.Reconstructed
  fieldSpace : TableLaws S
  vacuumSectors : Nonempty (Phases S)
  adjoints : AdjointOn lattice S
  phaseCorrelations : ObservablePhases.Law lattice T
  ope : T.OperatorProductExpansion
  coefficients : CoefficientLaws S
  fusionTrees : PowerTreeExpansion T
  ward : Nonempty (StressWardLaws S)
  trace : T.TraceTest
  unit : UnitLaws S
  ultraviolet : ∃ coordinates : ShortDistance.Coordinates B T,
    ShortDistance.MaxwellLimit B S coordinates

/-- Upstream `Construction.Realizes` (`Existence.lean:41`) for the family `C`, with an extra
requirement `P` on each continuum limit. The lattice fields and their finite-volume point values
are fixed before the sequence of volumes. -/
def RealizesWith (B : Maxwell.Reference g) (C : WilsonFamily g) (P : Hierarchy C → Prop) : Prop :=
  Upstream.Trajectory B.frame C ∧
  ∃ (lattice : WilsonData B C) (values : PeriodPointTable C),
    FixedPointReturns C values ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (T : Hierarchy C) (S : Upstream.StressData T),
        ContinuumLimit lattice values (p ∘ q) T S ∧ P T

/-- Upstream's statement for one family, with nothing added. -/
def Realizes (B : Maxwell.Reference g) (C : WilsonFamily g) : Prop :=
  RealizesWith B C fun _ => True

end Strong

/-- **Upstream's final theorem** `YangMills.jointExistence` in full, in our definitions.
A statement. Its proof upstream was not built or checked here. -/
def UpstreamFullExistence : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C

/-- **THE GOAL.** For every connected compact group with simple nonabelian Lie algebra
there are a free reference theory and a Wilson family, with one trajectory of couplings and one
set of lattice fields, such that every sequence of volumes has a refinement with a continuum
limit that has every property of the published existence theorem, and whose selected theory has
a mass gap. Unfolded:

```
∀ g, g.IsSimple → g.IsConnected → ∃ (B : Maxwell.Reference g) (C : WilsonFamily g),
  Upstream.Trajectory B.frame C ∧ ∃ (lattice : WilsonData B C) (values : PeriodPointTable C),
    FixedPointReturns C values ∧ ∀ p, StrictMono p → ∃ q, StrictMono q ∧
      ∃ (T : Hierarchy C) (S : Upstream.StressData T),
        ContinuumLimit lattice values (p ∘ q) T S ∧ T.theory.HasMassGap
```

Not proved. -/
def YangMillsMassGapStrong : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
    Strong.RealizesWith B C fun T => T.theory.HasMassGap

/-! ## It implies the approved goal -/

namespace Strong
variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- The full continuum limit contains the part restated in `Existence.lean`. -/
theorem ContinuumLimit.toUpstream {lattice : WilsonData B C} {values : PeriodPointTable C}
    {volumes : ℕ → ℕ} {T : Hierarchy C} {S : Upstream.StressData T}
    (L : ContinuumLimit lattice values volumes T S) :
    Upstream.ContinuumLimit lattice.toLatticeData volumes T where
  smeared := L.smeared
  reconstruction := L.reconstruction
  vacuumSectors := ⟨S, ⟨L.vacuumSectors.some.toPhases⟩⟩
  adjoints := L.adjoints.toAdjointOn
  ope := L.ope
  trace := L.trace

theorem ContinuumLimit.properties {lattice : WilsonData B C} {values : PeriodPointTable C}
    {volumes : ℕ → ℕ} {T : Hierarchy C} {S : Upstream.StressData T}
    (L : ContinuumLimit lattice values volumes T S) : T.Properties volumes :=
  L.toUpstream.properties

theorem ContinuumLimit.constructionLaws {lattice : WilsonData B C} {values : PeriodPointTable C}
    {volumes : ℕ → ℕ} {T : Hierarchy C} {S : Upstream.StressData T}
    (L : ContinuumLimit lattice values volumes T S) : Nonempty T.ConstructionLaws :=
  L.toUpstream.constructionLaws

theorem RealizesWith.mono {P Q : Hierarchy C → Prop} (h : RealizesWith B C P)
    (hPQ : ∀ T, P T → Q T) : RealizesWith B C Q := by
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, hP⟩ := limits p hp
  exact ⟨q, hq, T, S, L, hPQ T hP⟩

/-- The full statement gives the partial statement of `Existence.lean`. -/
theorem RealizesWith.upstream {P : Hierarchy C → Prop} (h : RealizesWith B C P) :
    Upstream.Realizes C := by
  obtain ⟨tr, lattice, values, -, limits⟩ := h
  refine ⟨B.frame, tr, lattice.toLatticeData, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  exact ⟨q, hq, T, L.toUpstream⟩

/-- What the approved goal asks of one group. -/
theorem RealizesWith.goal (h : RealizesWith B C fun T => T.theory.HasMassGap) :
    WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws ∧
        T.theory.HasMassGap := by
  obtain ⟨-, lattice, values, -, limits⟩ := h
  refine ⟨lattice.regular, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, gap⟩ := limits p hp
  exact ⟨q, hq, T, L.properties, L.constructionLaws, gap⟩

end Strong

theorem UpstreamFullExistence.partial (h : UpstreamFullExistence) : UpstreamExistence := by
  intro g hg
  obtain ⟨B, C, hC⟩ := h g hg
  exact ⟨C, hC.upstream⟩

/-- **The proposed goal implies the approved goal.** -/
theorem YangMillsMassGapStrong.weaken (h : YangMillsMassGapStrong) : YangMillsMassGap := by
  intro g hg hc
  obtain ⟨B, C, hC⟩ := h g hg hc
  exact ⟨C, hC.goal⟩

/-! ## The reduction carries over

`yangMillsMassGap_of_inputs` has three inputs. The transfer `BoxTransferWithLaws` is used
unchanged. The two existence inputs must be strengthened, because the approved inputs say
nothing about the clauses added here; the strengthened inputs imply the approved ones. For
simply connected groups the strengthened input is: upstream's full statement for some family,
and the box test for that family. -/

/-- The full construction for one group, and a passing box for the same family. -/
def StrongPassingConstruction (g : GaugeGroup) : Prop :=
  ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), C.BoxPasses ∧ Strong.Realizes B C

/-- INPUT 1, strengthened (open problem), for simply connected groups only. -/
def StrongSimplyConnectedInput : Prop := ∀ g : GaugeGroup, g.IsSimple →
  SimplyConnectedSpace g.image → StrongPassingConstruction g

/-- INPUT 1', strengthened (open problem): the proposed goal itself for groups such as `SO(3)`. -/
def StrongOtherGroupsInput : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  ¬ SimplyConnectedSpace g.image → ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
    Strong.RealizesWith B C fun T => T.theory.HasMassGap

theorem StrongPassingConstruction.passing {g : GaugeGroup} (h : StrongPassingConstruction g) :
    PassingConstruction g := by
  obtain ⟨B, C, pass, hC⟩ := h
  exact passingConstruction_of_realizes hC.upstream pass

/-- The strengthened input 1 implies the approved input 1. -/
theorem StrongSimplyConnectedInput.weaken (h : StrongSimplyConnectedInput) :
    SimplyConnectedInput := fun g hg hs => (h g hg hs).passing

/-- The strengthened input 1' implies the approved input 1'. -/
theorem StrongOtherGroupsInput.weaken (h : StrongOtherGroupsInput) : OtherGroupsInput := by
  intro g hg hc hs
  obtain ⟨B, C, hC⟩ := h g hg hc hs
  exact ⟨C, hC.goal⟩

/-- One group: the full construction with a passing box, and the transfer, give the proposed
goal for it. The finiteness of the gap needs no input, as before. -/
theorem strongMassGap_of_passing (transfer : BoxTransferWithLaws) {g : GaugeGroup}
    (hg : g.IsSimple) (box : StrongPassingConstruction g) :
    ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.RealizesWith B C fun T => T.theory.HasMassGap := by
  obtain ⟨B, C, pass, tr, lattice, values, fixed, limits⟩ := box
  refine ⟨B, C, tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  have props := L.properties
  have laws := L.constructionLaws
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws.some
  exact ⟨q, hq, T, S, L, transfer g C hg lattice.regular pass _ T (hp.comp hq) props laws,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

/-- **The reduction for the proposed goal.** The same transfer input as
`yangMillsMassGap_of_inputs`; the two existence inputs are the strengthened ones. -/
theorem yangMillsMassGapStrong_of_inputs (box : StrongSimplyConnectedInput)
    (others : StrongOtherGroupsInput) (transfer : BoxTransferWithLaws) :
    YangMillsMassGapStrong := by
  intro g hg hc
  by_cases hs : SimplyConnectedSpace g.image
  · exact strongMassGap_of_passing transfer hg (box g hg hs)
  · exact others g hg hc hs

/-- The same with the extra input named separately: upstream's full theorem, the box test for
each family it realizes on a simply connected group, the other groups, and the transfer. -/
theorem yangMillsMassGapStrong_of_upstream (existence : UpstreamFullExistence)
    (box : ∀ (g : GaugeGroup) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      g.IsSimple → SimplyConnectedSpace g.image → Strong.Realizes B C → C.BoxPasses)
    (others : StrongOtherGroupsInput) (transfer : BoxTransferWithLaws) :
    YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_inputs (fun g hg hs => by
    obtain ⟨B, C, hC⟩ := existence g hg
    exact ⟨B, C, box g B C hg hs hC, hC⟩) others transfer

end YangMills

#print axioms YangMills.YangMillsMassGapStrong.weaken
#print axioms YangMills.yangMillsMassGapStrong_of_inputs
#print axioms YangMills.yangMillsMassGapStrong_of_upstream
#print axioms YangMills.UpstreamFullExistence.partial
