import MassGap.RoughSeen
import MassGap.UltraGraded

/-! # The open clause with an explicit roughness

**Warning.** `RuleGradedCore` and `RuleRoughCondition` are **false** (`AveragedSector.lean`). `RoughCondition` (`SU(2)`) is not affected.

**The mass gap is not proved.** `GradedCondition` and `RuleGradedCore` ask for some roughness. Here it is the function `rough q` of
`RoughCore.lean`. What stays **open** are two inequalities about it:

* `Contracts`: two boundary conditions can be coupled inside a box, up to an error linear in `rough q`;
* `HealsUp`: resampling a box brings `rough q` back to a typical value `B`.

`RoughCondition` (`SU(2)`, one sector) and `RuleRoughCondition` (groups doubly covered by `SU(2)`) say that both hold with constants that
fit together. `gradedCondition_of_rough` and `ruleGradedCore_of_rough` derive the old clauses. The bound on flat fields is a theorem, so it is
not a hypothesis. Notes: `Roughness.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox.Roughness
open MeasureTheory Filter Finset
open YangMills.LocalBox YangMills.Transfer YangMills.FluxReach YangMills.FluxReach.RefereeGraded

variable {g : GaugeGroup}

/-- **OPEN, inequality 1.** Boxes of radius `R` contract with relative margin `δ`, up to an error linear in `rough q` near the box, with mean
coefficient `φ₀`. `w` is the density. -/
def Contracts (C : WilsonFamily g) (N p : ℕ) (w : Configuration g (side C N p) → ℝ) (q R : ℕ) (δ φ₀ : ℝ) : Prop :=
  GradedContracts C.haar (linkCell (C.period p) (C.denominator N)) w (fun i : Site (C.period p) => ball i R)
    (fun i => thick (ball i R)) (fun i => ball i (R + 2)) (rough q) δ φ₀

/-- **OPEN, inequality 2.** After resampling a box, on average over its positions, `rough q` is at most `B` plus `c₀` times what it was
nearby. -/
def HealsUp (C : WilsonFamily g) (N p : ℕ) (w : Configuration g (side C N p) → ℝ) (q R : ℕ) (B c₀ : ℝ) : Prop :=
  Heals C.haar (linkCell (C.period p) (C.denominator N)) w (fun i : Site (C.period p) => ball i R) (touching R) (Reaches R)
    (rough q) B c₀

/-- Both inequalities, with constants that do not depend on the period or the spacing and satisfy the smallness condition. -/
def Holds (C : WilsonFamily g) (w : ∀ N p, Configuration g (side C N p) → ℝ) : Prop :=
  ∃ (q R : ℕ) (δ c₀ B φ₀ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Contracts C N p (w N p) q R δ φ₀ ∧ HealsUp C N p (w N p) q R B c₀

/-- **OPEN.** The two inequalities for the Wilson law. -/
def RoughCondition (C : WilsonFamily g) : Prop := Holds C fun N p => (wholeSector C N p).density

/-- **OPEN.** The two inequalities for the Wilson law on the configurations that the rule allows. -/
def RuleRoughCondition (C : WilsonFamily g) (κ : DoubleCover g) : Prop :=
  Holds C fun N p => ruleDensity (fluxRule C κ.toCover N p)

/-- **The two inequalities give the graded criterion** for one sector. -/
theorem gradedCondition_of_rough {C : WilsonFamily g} (h : RoughCondition C) : GradedCondition C (whole C) := by
  obtain ⟨q, R, δ, c₀, B, φ₀, h1, h2, h3, h4, h5, h6, h⟩ := h
  exact ⟨R, δ, c₀, B, φ₀, h1, h2, h3, h4, h5, h6, h.mono fun p hp => hp.mono fun N hN _ =>
    ⟨rough q, rough_rough q, rough_near q, hN.1, hN.2⟩⟩

/-- **The two inequalities give the graded criterion for the rule**, with the bound on flat fields. -/
theorem ruleGradedCore_of_rough {C : WilsonFamily g} (κ : DoubleCover g) (h : RuleRoughCondition C κ) : RuleGradedCore C κ := by
  obtain ⟨q, R, δ, c₀, B, φ₀, h1, h2, h3, h4, h5, h6, h⟩ := h
  obtain ⟨L, -, flat⟩ := rough_flat κ q
  obtain ⟨K, hK⟩ := exists_nat_ge L
  refine ⟨R, δ, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, h.mono fun p hp => hp.mono fun N hN =>
    ⟨rough q, ⟨rough_rough q, rough_near q, hN.1, hN.2⟩, fun U hU y => (flat _ _ U hU y).trans ?_⟩⟩
  have hP : (1 : ℝ) ≤ ((C.period p : ℕ) : ℝ) := by exact_mod_cast (C.period p).pos
  calc L ≤ K * 1 := by rw [mul_one]; exact hK
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hP) (Nat.cast_nonneg _)

/-- **`LocalDecay` for one sector** from the two inequalities alone. Both are **open**. -/
theorem localDecay_of_rough {C : WilsonFamily g} (real : Upstream.Realizes C) (h : RoughCondition C) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  Ultra.localDecay_of_graded_only real (gradedCondition_of_rough h)

/-- **SU(2)**, from the published theorem (not verified here) and the two **open** inequalities. -/
theorem su2_massGapStrong_of_rough (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → RoughCondition C) : YangMillsMassGapStrongFor Sanity.SU2 :=
  Ultra.su2_massGapStrong_of_graded_only published fun B C hC => gradedCondition_of_rough (openBox B C hC)

/-- **Necessary for `HealsUp` with `q = 1`**: the action per cell, times `(1 + log₂ D) / (D ^ 4 + log₂ D)`, is at most the roughness. The mean
of the roughness is at most `B / (1 - c₀)` (`Heals.mean_le`). So the mean action per site must fall like `1 / log D`, as asymptotic
freedom predicts. -/
theorem action_le_rough {P D : ℕ+} (U : Configuration g (P * D)) (x : Site (P * D)) :
    rate D 0 ((D : ℕ) ^ 4) * action (fun _ => D) x U ≤ rough 1 (cellOf P D x) U := by
  have := le_level U (x := x) (j := 0) (s := fun _ => D) rfl (fun _ => D.pos) (by simp)
  simpa [rough, cost] using this

end YangMills.LocalBox.Roughness

#print axioms YangMills.LocalBox.Roughness.rough_rough
#print axioms YangMills.LocalBox.Roughness.rough_near
#print axioms YangMills.LocalBox.Roughness.rough_flat
#print axioms YangMills.LocalBox.Roughness.rough_line
#print axioms YangMills.LocalBox.Roughness.rough_wall
#print axioms YangMills.LocalBox.Roughness.gradedCondition_of_rough
#print axioms YangMills.LocalBox.Roughness.ruleGradedCore_of_rough
#print axioms YangMills.LocalBox.Roughness.localDecay_of_rough
#print axioms YangMills.LocalBox.Roughness.su2_massGapStrong_of_rough
#print axioms YangMills.LocalBox.Roughness.action_le_rough
