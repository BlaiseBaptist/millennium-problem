import PublicTheory

/-! The mass gap of a Wightman theory, and its elementary properties.

Following Jaffe–Witten: the energy has no spectrum in `(0, Δ)` for some `Δ > 0`,
and the supremum of such `Δ` is finite. Everything in this file is proved. -/

noncomputable section
namespace YangMills
open MeasureTheory Set
open scoped InnerProductSpace

theorem continuous_time : Continuous time := by
  unfold time; fun_prop

theorem continuous_spatial : Continuous spatial := by
  unfold spatial; fun_prop

/-- Momenta with energy strictly between `0` and `Δ`. -/
def energyWindow (Δ : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < Δ}

/-- Nonzero momenta of invariant mass squared below `m²`. -/
def lightMomenta (m : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < m ^ 2}

theorem measurableSet_energyWindow (Δ : ℝ) : MeasurableSet (energyWindow Δ) :=
  ((isOpen_lt continuous_const continuous_time).inter
    (isOpen_lt continuous_time continuous_const)).measurableSet

theorem measurableSet_lightMomenta (m : ℝ) : MeasurableSet (lightMomenta m) := by
  have h : Continuous minkowskiSquare :=
    (continuous_time.pow 2).sub (continuous_spatial.norm.pow 2)
  exact (isOpen_ne.inter (isOpen_lt h continuous_const)).measurableSet

theorem measurableSet_forwardCone : MeasurableSet forwardCone :=
  (isClosed_le continuous_spatial.norm continuous_time).measurableSet

/-- The only momentum of nonpositive energy in the closed forward cone is zero. -/
theorem eq_zero_of_mem_forwardCone {p : Spacetime} (hp : p ∈ forwardCone)
    (ht : ¬ 0 < time p) : p = 0 := by
  have hs : ‖spatial p‖ ≤ time p := hp
  have h0 : time p = 0 := le_antisymm (not_lt.mp ht) ((norm_nonneg _).trans hs)
  have h1 : spatial p = 0 := norm_le_zero_iff.mp (h0 ▸ hs)
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h0
  · exact congrArg (fun v : Space => v j) h1

theorem EnergyMomentumMeasure.projection_eq_zero_of_subset {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) {A B : Set Spacetime} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (h : E.projection B = 0) :
    E.projection A = 0 := by
  have := E.intersection hA hB
  rw [h, ContinuousLinearMap.comp_zero, inter_eq_left.mpr hAB] at this
  exact this.symm

theorem EnergyMomentumMeasure.diagonal_eq_zero {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) {A : Set Spacetime} (hA : MeasurableSet A)
    (h : E.projection A = 0) (ψ : H.carrier) : E.diagonal ψ A = 0 := by
  have := E.diagonalIdentity hA ψ
  rw [h] at this
  have h0 : (E.diagonal ψ).real A = 0 := by simpa using this
  exact (measureReal_eq_zero_iff).mp h0

namespace WightmanTheory
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The Hamiltonian has no spectrum in `(0, Δ)`. -/
def EnergyGap (Δ : ℝ) : Prop := T.energyMomentum.projection (energyWindow Δ) = 0

/-- A positive mass gap with finite supremum. -/
structure HasMassGap : Prop where
  positive : ∃ Δ : ℝ, 0 < Δ ∧ T.EnergyGap Δ
  finite : BddAbove {Δ : ℝ | T.EnergyGap Δ}

variable {T}

theorem EnergyGap.mono {Δ Δ' : ℝ} (h : T.EnergyGap Δ) (hle : Δ' ≤ Δ) : T.EnergyGap Δ' :=
  T.energyMomentum.projection_eq_zero_of_subset (measurableSet_energyWindow _)
    (measurableSet_energyWindow _) (fun _ hp => ⟨hp.1, hp.2.trans_le hle⟩) h

/-- Absence of nonzero momenta of mass below `m` gives an energy gap `m`. -/
theorem energyGap_of_lightMomenta {m : ℝ}
    (h : T.energyMomentum.projection (lightMomenta m) = 0) : T.EnergyGap m := by
  refine T.energyMomentum.projection_eq_zero_of_subset (measurableSet_energyWindow _)
    (measurableSet_lightMomenta _) (fun p hp => ⟨?_, ?_⟩) h
  · rintro rfl
    exact lt_irrefl (0 : ℝ) (by simpa [time] using hp.1)
  · have h1 : time p ^ 2 < m ^ 2 := pow_lt_pow_left₀ hp.2 hp.1.le two_ne_zero
    have h2 : 0 ≤ ‖spatial p‖ ^ 2 := by positivity
    unfold minkowskiSquare; linarith

/-- If every `Δ` were a gap, every state would be a multiple of the vacuum. So one
state outside the vacuum line bounds the gap. -/
theorem bddAbove_energyGap (w : T.W0) {ψ : H.carrier}
    (hψ : ∀ c : ℂ, c • T.fields.vacuum.1 ≠ ψ) : BddAbove {Δ : ℝ | T.EnergyGap Δ} := by
  by_contra hb
  have all : ∀ Δ, T.EnergyGap Δ := fun Δ => by
    obtain ⟨Δ', h', hlt⟩ := not_bddAbove_iff.mp hb Δ
    exact EnergyGap.mono h' hlt.le
  set μ := T.energyMomentum.diagonal ψ with hμ
  have hwin : μ (⋃ n : ℕ, energyWindow n) = 0 := measure_iUnion_null fun n =>
    T.energyMomentum.diagonal_eq_zero (measurableSet_energyWindow _) (all n) ψ
  have hcone : μ forwardConeᶜ = 0 :=
    T.energyMomentum.diagonal_eq_zero measurableSet_forwardCone.compl w.positiveEnergy ψ
  have hae : ∀ᵐ p ∂μ, p = 0 := by
    refine measure_mono_null (fun p hp => ?_) (measure_union_null hwin hcone)
    by_contra hn
    simp only [mem_union, mem_iUnion, mem_compl_iff, not_or, not_not, not_exists] at hn
    refine hp (eq_zero_of_mem_forwardCone hn.2 fun ht => ?_)
    obtain ⟨n, h⟩ := exists_nat_gt (time p)
    exact hn.1 n ⟨ht, h⟩
  have hchar : ∀ x, charFun μ x = charFun μ 0 := fun x => by
    rw [charFun_apply, charFun_apply]
    exact integral_congr_ae (hae.mono fun p hp => by simp [hp])
  have hinv : ∀ x, T.translations.operator x ψ = ψ := fun x => by
    have h1 : ⟪ψ, T.translations.operator x ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← w.spectralRepresentation, ← hμ, hchar, hμ, w.spectralRepresentation,
        T.translations.identity]
      rfl
    have h2 := @norm_sub_sq ℂ _ _ _ _ (T.translations.operator x ψ) ψ
    have h3 : RCLike.re ⟪T.translations.operator x ψ, ψ⟫_ℂ = ‖ψ‖ ^ 2 := by
      rw [inner_re_symm, h1]
      exact (norm_sq_eq_re_inner ψ).symm
    have h4 : ‖T.translations.operator x ψ - ψ‖ ^ 2 = 0 := by
      rw [h2, h3, T.translations.unitary]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  obtain ⟨c, hc⟩ := w.uniqueVacuum ψ hinv
  exact hψ c hc

end WightmanTheory
end YangMills
