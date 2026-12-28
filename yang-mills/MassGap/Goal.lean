import MassGap.TransferPlan
import MassGap.Excited

/-! The repaired goal. Approved by Blaise on 2026-12-28.

`ExistenceAndMassGap` (Target.lean) has two defects, both shown in `Sanity.lean`:

* only the average over phases is tied to the lattice, and the other phases are unconstrained,
  so a theory unrelated to the lattice can be installed as the selected phase;
* `IsSimple` sees only the Lie algebra, so it admits groups such as `SU(2) × {1, -1}`.

`YangMillsMassGap` asks more of the construction and restricts the groups to connected ones.
`GoalSanity.lean` checks that the first counterexample no longer applies, that `SU(2)` is
still covered and that `SU(2) × {1, -1}` is not. This does not show that no other defect
remains. The goal is not proved. -/

noncomputable section
namespace YangMills
open Function

/-- The gauge group is connected, as a compact simple gauge group is usually understood. -/
def GaugeGroup.IsConnected (g : GaugeGroup) : Prop := ConnectedSpace g.image

/-- **The goal.** For every connected compact group with simple nonabelian Lie algebra, there
is a scaling limit of 4D Wilson lattice gauge theory with these properties:

* it has all the published properties (`Properties`);
* every phase of the limit is a Wightman theory, and the insertions are translates of one
  observable with a reflection adjoint (`ConstructionLaws`);
* the selected phase has a mass gap. -/
def YangMillsMassGap : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ,
    StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws ∧
      T.theory.HasMassGap

/-- For connected groups the repaired goal implies what the old one said. -/
theorem YangMillsMassGap.old (h : YangMillsMassGap) (g : GaugeGroup) (hg : g.IsSimple)
    (hc : g.IsConnected) : ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∀ p : ℕ → ℕ,
      StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.theory.HasMassGap := by
  obtain ⟨C, reg, orders⟩ := h g hg hc
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, _, gap⟩ := orders p hp
  exact ⟨q, hq, T, props, gap⟩

/-! ## The reduction -/

/-- The construction for one group, with its laws and a passing box. -/
def PassingConstruction (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ C.BoxPasses ∧ ∀ p : ℕ → ℕ, StrictMono p →
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧
      Nonempty T.ConstructionLaws

/-- INPUT 1 (open problem), for simply connected groups only. -/
def SimplyConnectedInput : Prop := ∀ g : GaugeGroup, g.IsSimple →
  SimplyConnectedSpace g.image → PassingConstruction g

/-- INPUT 1' (open problem): the goal itself for groups such as `SO(3)`. There the box test
may fail because of magnetic flux sectors, so it is not used. -/
def OtherGroupsInput : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  ¬ SimplyConnectedSpace g.image → ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C,
      T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws ∧ T.theory.HasMassGap

/-- The laws contain the continuity that the excited state needs, so there is no third input. -/
theorem exists_excited_of_laws {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (props : T.Properties order) (laws : T.ConstructionLaws) :
    ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ :=
  Hierarchy.exists_excited_of_continuous props.reconstruction props.nonfree
    (laws.selected.continuous T.tracePair)

/-- One group: a passing construction and the transfer give the goal for it. -/
theorem massGap_of_passing (transfer : BoxTransferWithLaws) {g : GaugeGroup} (hg : g.IsSimple)
    (box : PassingConstruction g) : ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C,
        T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws ∧ T.theory.HasMassGap := by
  obtain ⟨C, reg, pass, orders⟩ := box
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, laws⟩ := orders p hp
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws.some
  exact ⟨q, hq, T, props, laws, transfer g C hg reg pass _ T (hp.comp hq) props laws,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

theorem yangMillsMassGap_of_inputs (box : SimplyConnectedInput) (others : OtherGroupsInput)
    (transfer : BoxTransferWithLaws) : YangMillsMassGap := by
  intro g hg hc
  by_cases hs : SimplyConnectedSpace g.image
  · exact massGap_of_passing transfer hg (box g hg hs)
  · exact others g hg hc hs

end YangMills
