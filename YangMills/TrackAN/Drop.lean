import YangMills.TrackZ.Plaquette

/-!
# Track AN: the drop of the defect per change of size, as a coupling shift times an action excess

`TrackI.hasDerivAt_defect`: `∂_β defect(β, L) = 16 L⁴ plaqDiff(L, β)`, the difference of the mean actions of two tori. It is a derivative in the coupling at a fixed box.
To turn it into a change of size one needs the coupling `β'` at which the box `L` has the defect that the box `L'` has at `β`.

* `drop_eq`: then `defect(β, L) - defect(β, L') = ∫ from β' to β of 16 L⁴ plaqDiff(L, ·)`;
* `exists_matched`: such a `β'` in `[0, β]` exists whenever the defect does not grow from `L` to `L'`.

Both hold for every gauge group. So the identity gives the integrand, and says nothing about the length `β - β'` of the interval. The mass gap is not proved.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set

namespace YangMills.TrackAN

variable {d : ℕ} (G : G5A.UGroup d)

/-- **The exact drop.** -/
theorem drop_eq (L L' : ℕ) [NeZero L] {β β' : ℝ} (h0 : 0 ≤ β') (h : β' ≤ β) (m : defect G β L' = defect G β' L) :
    defect G β L - defect G β L' = ∫ t in β'..β, 16 * (L : ℝ) ^ 4 * TrackI.plaqDiff G L t := by
  have s : uIcc β' β ⊆ Ici (0 : ℝ) := by rw [uIcc_of_le h]; exact fun t ht => h0.trans ht.1
  rw [m, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => TrackI.hasDerivAt_defect (G := G) (L := L) (s ht))
    (((TrackI.continuousOn_plaqDiff (G := G) (L := L)).mono s).intervalIntegrable.const_mul _)]

/-- **The matched coupling exists** when the defect does not grow. -/
theorem exists_matched (L L' : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hL : 1 < L') (h : defect G β L' ≤ defect G β L) :
    ∃ β' ∈ Icc 0 β, defect G β L' = defect G β' L := by
  have c : ContinuousOn (fun b => defect G b L) (Icc 0 β) := fun b hb => (TrackI.hasDerivAt_defect (G := G) (L := L) hb.1).continuousAt.continuousWithinAt
  have z : defect G 0 L = 0 := TrackI.defect_zero_beta G L
  obtain ⟨b, hb, e⟩ := intermediate_value_Icc hβ c (show defect G β L' ∈ Icc (defect G 0 L) (defect G β L) from ⟨z.le.trans (TrackB.defect_nonneg G hβ hL), h⟩)
  exact ⟨b, hb, e.symm⟩

end YangMills.TrackAN

#print axioms YangMills.TrackAN.drop_eq
#print axioms YangMills.TrackAN.exists_matched
