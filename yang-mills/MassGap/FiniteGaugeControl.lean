import MassGap.FiniteGaugeCriterion
import MassGap.FiniteRefereeControl

/-! # The criterion up to gauge still sees a conserved flux

**The mass gap is not proved.** The trap of `Averaged.md` section 11: if differences are counted up to gauge, a conserved quantity might become
invisible. It does not. The holonomy of a slice around the torus is gauge invariant (`hol_gauge`), so it is one of the tested observables.
A centre transformation changes it, so it is **not** a gauge transformation of the torus (`flip_ne_gauge`), and the cells of the wall are counted.

* `not_blocksGoodGauge_Z2`: for `ℤ₂` at large `β` the criterion up to gauge is false, for every `R`, `δ`, cell side and choice of good sets. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra YangMills.Finite YangMills.FiniteReferee

section Torus
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The holonomy of a slice is gauge invariant. -/
theorem hol_gauge (h : SSite S → ZG.carrier) (x : SConfigG ZG S) : hol (sliceGauge h x) = hol x := by
  have e : ∀ j : ZMod (S 0), sig (sliceGauge h x (pt j, 0)) = sig (h (pt j)) * sig (x (pt j, 0)) * sig (h (pt (j + 1))) := fun j => by
    show sig (h (pt j) * x (pt j, 0) * (h (YangMillsMassGap.R5.sshift (pt j) 0))⁻¹) = _
    rw [sig_mul, sig_mul, sig_inv, sshift_pt]
  have sh : ∏ j : ZMod (S 0), sig (h (pt (j + 1))) = ∏ j : ZMod (S 0), sig (h (pt j)) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (S 0))) fun j => sig (h (pt j))
  have sq : (∏ j : ZMod (S 0), sig (h (pt j))) * ∏ j : ZMod (S 0), sig (h (pt j)) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => sig_sq _
  unfold hol
  simp_rw [e]
  rw [prod_mul_distrib, prod_mul_distrib, sh]
  linear_combination (∏ j : ZMod (S 0), sig (x (pt j, 0))) * sq

/-- **A centre transformation is not a gauge transformation of the torus.** -/
theorem flip_ne_gauge {n : ℕ} [NeZero n] (U : GaugeConfig ZG (RTorus n S)) (g : GaugeTransformation ZG (RTorus n S)) :
    flip U ≠ gaugeAction g U := fun h => by
  have h1 := hol_flip U 0
  rw [h, sliceV_gauge, hol_gauge] at h1
  have h2 := hol_sq (sliceV U 0)
  have h3 : hol (sliceV U 0) = 0 := by linarith
  rw [h3] at h2; norm_num at h2

end Torus

/-- **Negative control.** No choice of the good sets helps, also up to gauge. The bound `β₀` depends on the torus. -/
theorem not_blocksGoodGauge_Z2 (D : ℕ+) (R : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ hβ : 0 ≤ β,
    ¬ BlocksGoodGauge Sanity.Z2 (cellsP R δ) D hβ R δ (badBlock R δ) := by
  obtain ⟨β₀, -, h⟩ := not_slabIndep_Z2 (Sl (2 * (2 * (cellsP R δ * D)))) (((cellsP R δ * D : ℕ+) : ℕ) - 1)
  exact ⟨β₀, fun β hb hβ good => h β hb (boxIndep_of_criterion hβ h0 h1 good)⟩

end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.hol_gauge
#print axioms YangMills.FiniteGauge.flip_ne_gauge
#print axioms YangMills.FiniteGauge.not_blocksGoodGauge_Z2
