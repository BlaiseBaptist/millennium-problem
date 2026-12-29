import MassGap.GoalStrong
import MassGap.OtherGroups

/-! # The proposed strong goal from the published theorem and the open lattice hypotheses

`YangMillsMassGapStrong` (`GoalStrong.lean`) is a proposal, not the approved goal. It is **not
proved** here. Each theorem below lists what it assumes:

* `UpstreamFullExistence`: the full published existence theorem, not verified by us;
* `LocalDecay` (`OtherGroups.lean`) or `SeedAlongCouplings` (`AssemblyGap.lean`): **open**.

The open hypotheses are asked only of pairs `B`, `C` that satisfy the full published statement
`Strong.Realizes B C`. The couplings, lattice fields, point values and limits in the conclusion are
the published ones; only the mass gap is added to them. See `StrongAssembly.md`. -/

set_option autoImplicit false
namespace YangMills
open Filter Function

/-- What `YangMillsMassGapStrong` says about one gauge group. -/
def YangMillsMassGapStrongFor (g : GaugeGroup) : Prop :=
  ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
    Strong.RealizesWith B C fun T => T.theory.HasMassGap

theorem yangMillsMassGapStrong_iff_forall : YangMillsMassGapStrong ↔
    ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → YangMillsMassGapStrongFor g := Iff.rfl

theorem YangMillsMassGapStrongFor.weaken {g : GaugeGroup} (h : YangMillsMassGapStrongFor g) :
    YangMillsMassGapFor g := by
  obtain ⟨B, C, hC⟩ := h
  exact ⟨C, hC.goal⟩

/-! ## One published family -/

/-- One published limit: if its family has local decay at rate `m`, it has the mass gap. -/
theorem Strong.ContinuumLimit.hasMassGap {g : GaugeGroup} {B : Strong.Maxwell.Reference g}
    {C : WilsonFamily g} {lattice : Strong.WilsonData B C} {values : Strong.PeriodPointTable C}
    {volumes : ℕ → ℕ} {T : Hierarchy C} {S : Upstream.StressData T}
    (L : Strong.ContinuumLimit lattice values volumes T S) (hv : StrictMono volumes)
    (dec : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : T.theory.HasMassGap := by
  obtain ⟨m, hm, dec⟩ := dec
  have props := L.properties
  obtain ⟨laws⟩ := L.constructionLaws
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws
  exact ⟨⟨m, hm, energyGap_of_decays props laws hm (dec.decays laws.tokens hv props.wilson)⟩,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

/-- **Local decay adds the mass gap to every published limit**, for the same reference, family,
lattice fields and point values. -/
theorem Strong.Realizes.withMassGap {g : GaugeGroup} {B : Strong.Maxwell.Reference g}
    {C : WilsonFamily g} (h : Strong.Realizes B C) (dec : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) :
    Strong.RealizesWith B C fun T => T.theory.HasMassGap := by
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  exact ⟨q, hq, T, S, L, L.hasMassGap (hp.comp hq) dec⟩

/-- For a published family the box test along its couplings gives local decay at some rate. -/
theorem Strong.Realizes.localDecay_of_seed {g : GaugeGroup} {B : Strong.Maxwell.Reference g}
    {C : WilsonFamily g} (h : Strong.Realizes B C) (seed : C.SeedAlongCouplings) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨m, hm, gap⟩ := physicalGap_of_seedAlongCouplings h.upstream.construction.1 seed
  exact ⟨m, hm, localDecay_of_physicalGap h.upstream hm gap⟩

/-! ## The strong goal -/

/-- **The strong goal, all connected simple groups, one open hypothesis.** `published` is the full
published existence theorem, not verified here. `openDecay` is open for every group. -/
theorem yangMillsMassGapStrong_of_localDecay (published : UpstreamFullExistence)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, hC⟩ := published g hg
  exact ⟨B, C, hC.withMassGap (openDecay g hg hc B C hC)⟩

/-- **The strong goal with the box test for simply connected groups** and local decay for the
others. `openSeed` and `openDecay` are both open. -/
theorem yangMillsMassGapStrong_of_seed_or_localDecay (published : UpstreamFullExistence)
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        C.SeedAlongCouplings)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_localDecay published fun g hg hc B C hC => by
    by_cases hs : SimplyConnectedSpace g.image
    · exact hC.localDecay_of_seed (openSeed g hg hs B C hC)
    · exact openDecay g hg hc hs B C hC

/-! ## SU(2) -/

/-- **The strong goal for SU(2) from local decay.** `openDecay` is open. -/
theorem su2_massGapStrong_of_localDecay (published : UpstreamFullExistence)
    (openDecay : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) :
    YangMillsMassGapStrongFor Sanity.SU2 := by
  obtain ⟨B, C, hC⟩ := published Sanity.SU2 Sanity.SU2_isSimple
  exact ⟨B, C, hC.withMassGap (openDecay B C hC)⟩

/-- **The strong goal for SU(2) from the box test.** `openSeed` is open. -/
theorem su2_massGapStrong (published : UpstreamFullExistence)
    (openSeed : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → C.SeedAlongCouplings) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => hC.localDecay_of_seed (openSeed B C hC)

end YangMills

#print axioms YangMills.yangMillsMassGapStrong_of_localDecay
#print axioms YangMills.yangMillsMassGapStrong_of_seed_or_localDecay
#print axioms YangMills.su2_massGapStrong_of_localDecay
#print axioms YangMills.su2_massGapStrong
