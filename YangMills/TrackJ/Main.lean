import YangMills.TrackJ.Wilson
import YangMills.TrackJ.FirstOrder
import YangMills.TrackJ.Ring

/-!
# Track J: headline obstructions

`WilsonLike` holds for Wilson's theory with any gauge group (`wilson_wilsonLike`), yet it implies
neither T2, nor T3 from T2. So a proof of `SU2AllCouplings` or `SU2ScalingSeed` must use a property
of SU(2) lattice gauge theory that is not a consequence of `WilsonLike`.
-/

set_option autoImplicit false

namespace YangMills.TrackJ

open YangMillsMassGap.G5A

/-- **`WilsonLike` does not imply T2**, even together with the seed up to an arbitrary `B`. -/
theorem wilsonLike_not_imp_allCouplings (B : ℝ) :
    ¬ ∀ Z : Family, WilsonLike Z →
      (∀ β, 0 ≤ β → β ≤ B → ∀ L, 256 ≤ L → SeedAtOf Z β L) → AllCouplingsOf Z := by
  intro h
  obtain ⟨Z, hZ, hB, β, -, hβ, hlog⟩ := FirstOrder.exists_wilsonLike_not_allCouplings B
  obtain ⟨L, hL, hD⟩ := h Z hZ hB β hβ
  rw [hlog L (by omega)] at hD
  have := Real.log_two_gt_d9
  norm_num at hD this; linarith

/-- **`WilsonLike` and T2 together do not imply T3.** -/
theorem wilsonLike_allCouplings_not_imp_scaling :
    ¬ ∀ Z : Family, WilsonLike Z → AllCouplingsOf Z → ScalingSeedOf Z :=
  fun h => Ring.fam_not_scaling (h _ Ring.fam_wilsonLike Ring.fam_allCouplings)

/-- The three facts in one statement: Wilson's SU(2) theory lies in a class that contains a family
violating T2 and a family satisfying T2 whose seeded scales outgrow `K · twoLoopLength` for
every `K`. -/
theorem obstruction :
    WilsonLike (wilsonZ UGroup.su2) ∧
    (∃ Z : Family, WilsonLike Z ∧ ∃ β, 0 ≤ β ∧ ∀ L, 0 < L → defectOf Z β L = Real.log 2) ∧
    (∃ Z : Family, WilsonLike Z ∧ AllCouplingsOf Z ∧ ∀ K : ℝ, ∃ β₁ : ℝ, ∀ β, β₁ ≤ β →
      ∀ L : ℕ, SeedAtOf Z β L → K * twoLoopLength β < L) := by
  refine ⟨wilson_wilsonLike _, ?_, Ring.fam, Ring.fam_wilsonLike, Ring.fam_allCouplings,
    Ring.fam_late⟩
  obtain ⟨Z, hZ, -, β, -, hβ, hlog⟩ := FirstOrder.exists_wilsonLike_not_allCouplings 0
  exact ⟨Z, hZ, β, hβ, hlog⟩

end YangMills.TrackJ

#print axioms YangMills.TrackJ.wilson_wilsonLike
#print axioms YangMills.TrackJ.WilsonLike.elementary
#print axioms YangMills.TrackJ.FirstOrder.exists_wilsonLike_not_allCouplings
#print axioms YangMills.TrackJ.wilsonLike_not_imp_allCouplings
#print axioms YangMills.TrackJ.wilsonLike_allCouplings_not_imp_scaling
#print axioms YangMills.TrackJ.obstruction
