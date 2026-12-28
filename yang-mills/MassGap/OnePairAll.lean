import MassGap.ConversePair
import MassGap.FiniteCriterion
import MassGap.PairReferee

/-! # The whole strong goal from one pair of slices and the settling of pair moments

**The mass gap is not proved.** Both clauses below are **open**:

* for simply connected groups: `Converse.OnePair` with `ε = 0.01`, `θ = 0.001`, at some physical size. It is equivalent to the seed of the box test
  (`Converse.seedAlongCouplings_iff_onePair`), so it asks no more than any clause that acts through the seed. `Finite.FiniteCriterion` implies it;
* for the other groups: `WilsonFamily.PairDecayAlong`. For a published family it says **exactly** that every sequence of volumes has a refinement with a
  published limit in which every phase has a gap (`Strong.Realizes.pairDecayAlong_iff`). So for these groups the clause is the gap itself, in all phases.
  It is a restatement and not a step towards a proof. `WilsonFamily.PairDecay` implies it. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.OnePairAll

variable {g : GaugeGroup}

/-- `FiniteCriterion` implies the clause used here. -/
theorem onePair_of_finiteCriterion {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {ℓ : ℕ+}
    (h : Finite.FiniteCriterion C R δ ℓ) : ∃ Q : ℕ+, Converse.OnePair C Q 0.01 0.001 :=
  (Converse.seedAlongCouplings_iff_onePair reg (by norm_num) (by norm_num) (by norm_num)).1
    (Finite.seedAlongCouplings_of_finiteCriterion reg h0 h1 h)

/-- **The strong goal for all connected simple groups.** `published` is the full published existence theorem, not verified here. `openPair` and `openDecay`
are **open**, and are asked of every family that realizes the published statement. -/
theorem yangMillsMassGapStrong_of_onePair_or_pairDecay (published : UpstreamFullExistence)
    (openPair : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → ∃ Q : ℕ+, Converse.OnePair C Q 0.01 0.001)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → C.PairDecayAlong) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real⟩ := published g hg
  refine ⟨B, C, ?_⟩
  by_cases hs : SimplyConnectedSpace g.image
  · exact real.withMassGap (real.localDecay_of_seed
      ((Converse.seedAlongCouplings_iff_onePair real.upstream.construction.1 (by norm_num) (by norm_num) (by norm_num)).2 (openPair g hg hs B C real)))
  · exact real.withMassGap_of_pairDecayAlong (openDecay g hg hc hs B C real)

end YangMills.OnePairAll

#print axioms YangMills.OnePairAll.onePair_of_finiteCriterion
#print axioms YangMills.OnePairAll.yangMillsMassGapStrong_of_onePair_or_pairDecay
