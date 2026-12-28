import MassGap.TransferPlan
import MassGap.Decay

/-! # Interface L: decay of truncated heat functions gives the energy gap

W1 supplies the normalized vacuum and W2 its invariance, so `DecayToGap` is the integer-time
case of `WightmanTheory.Axioms.energyGap_of_connected_decay`. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set

/-- **Interface L, proved.** -/
theorem decayToGap : DecayToGap := by
  intro H L A ax m _ S hS h
  refine ax.energyGap_of_connected_decay (S := S) ?_ fun φ hφ => ?_
  · rw [(Submodule.dense_iff_topologicalClosure_eq_top).mp hS]; exact le_top
  · obtain ⟨K, hK⟩ := h φ hφ
    refine ⟨K, {t | ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) = t}, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_Ioi.mpr (by exact_mod_cast hs)
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := exists_nat_gt b
      have := hb ⟨n + 1, Nat.le_add_left 1 n, rfl⟩
      push_cast at this
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      exact hK s hs

end YangMills

#print axioms YangMills.decayToGap
