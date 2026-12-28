import MassGap.FiniteCriterion
import MassGap.GradedDefectPhase

/-! # The whole strong goal from the finite criterion and the settling of pair moments

**The mass gap is not proved.** Both clauses below are **open**:

* for simply connected groups: `Finite.FiniteCriterion`, contraction between typical boundaries at one fixed physical size;
* for the other groups: `WilsonFamily.PairDecay`, the lattice pair moments settle exponentially.

Each clause concerns one family at a time. `LocalDecay` implies `PairDecay` is **not** proved here. In both statements the good periods `N`
are only frequent (`∃ᶠ N`) and depend on the separation. So the bounds at two separations `s ≤ s'` cannot be taken at the same `N`, and the
one-point term of `LocalDecay` does not cancel. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FiniteAll

variable {g : GaugeGroup}

/-- What is asked of one family. **Open.** -/
def Clauses (g : GaugeGroup) (C : WilsonFamily g) : Prop :=
  (SimplyConnectedSpace g.image → ∃ (R : ℕ) (δ : ℝ) (ℓ : ℕ+), 0 < δ ∧ δ ≤ 1 ∧ Finite.FiniteCriterion C R δ ℓ) ∧
    (¬ SimplyConnectedSpace g.image → ∃ m : ℝ, 0 < m ∧ C.PairDecay m)

/-- One group and one family that realizes the published statement. The clauses are **open**. -/
theorem massGapStrongFor_of_clauses {B : Strong.Maxwell.Reference g} {C : WilsonFamily g} (real : Strong.Realizes B C)
    (h : Clauses g C) : YangMillsMassGapStrongFor g := by
  refine ⟨B, C, ?_⟩
  by_cases hs : SimplyConnectedSpace g.image
  · obtain ⟨R, δ, ℓ, h0, h1, crit⟩ := h.1 hs
    exact real.withMassGap (real.localDecay_of_seed
      (Finite.seedAlongCouplings_of_finiteCriterion real.upstream.construction.1 h0 h1 crit))
  · exact real.withMassGap_of_pairDecay (h.2 hs)

/-- **The strong goal for all connected simple groups.** `published` is the full published existence theorem, not verified here.
`openBlocks` and `openDecay` are **open**, and are asked of every family that realizes the published statement. -/
theorem yangMillsMassGapStrong_of_finite_or_pairDecay (published : UpstreamFullExistence)
    (openBlocks : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ (R : ℕ) (δ : ℝ) (ℓ : ℕ+), 0 < δ ∧ δ ≤ 1 ∧ Finite.FiniteCriterion C R δ ℓ)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.PairDecay m) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real⟩ := published g hg
  exact massGapStrongFor_of_clauses real ⟨fun hs => openBlocks g hg hs B C real, fun hs => openDecay g hg hc hs B C real⟩

end YangMills.FiniteAll

#print axioms YangMills.FiniteAll.massGapStrongFor_of_clauses
#print axioms YangMills.FiniteAll.yangMillsMassGapStrong_of_finite_or_pairDecay
