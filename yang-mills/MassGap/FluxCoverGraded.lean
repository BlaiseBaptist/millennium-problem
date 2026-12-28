import MassGap.FluxCoverMain
import MassGap.FluxCoverSO3
import MassGap.GradedFlux

/-! # `LocalDecay` from the graded criterion, for any finite central cover

**The mass gap is not proved.** As the end of `GradedFlux.lean`, for a `FluxCover g`. The fields of `FluxCover g` are assumed; `GradedCore` and
`CoreGrowth` are **open**.

`SO3.ruleReached` is the test case. Its core is that of `FluxReach.SO3_ruleReached` (`core_ofDouble`). Its rule is not the same: a cube is clean if the
plaquettes of a lift are within `sep` of `1`, there if their traces are positive. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover
open Filter Function
open YangMills.LocalBox YangMills.Transfer
open YangMills.FluxReach (sparseBy fluxCoreBy isOpen_sparseBy SU)

attribute [local instance] imageMetric

variable {g : GaugeGroup}

/-- The flux sectors with the core of small fields. -/
def sectors (C : WilsonFamily g) (κ : YangMills.FluxCover g) (δ : ℝ) (c : ℕ) (N p : ℕ) : LocalSectors C N p :=
  (fluxRule C (cov κ) N p).sectors (fluxCoreBy c C (coverAt κ δ) N p)

/-- **`LocalDecay` from the graded criterion in the flux sectors.** `δ` and `c` are those of `ruleReached`. `GradedCore` and `CoreGrowth` are
**open**. -/
theorem exists_localDecay_of_graded (κ : YangMills.FluxCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ C : WilsonFamily g, Upstream.Realizes C → GradedCore C (sectors C κ δ c) → CoreGrowth C (sectors C κ δ c) →
      PowerInsertions C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨δ, c, hδ, hc, hr⟩ := ruleReached κ
  refine ⟨δ, c, hδ, hc, fun C real box grow ins => ?_⟩
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  have hG : ∀ N p, MeasurableSet (fluxCoreBy c C (coverAt κ δ) N p) := fun N p =>
    haveI := borel_configuration (g := g) (Transfer.side C N p)
    (isOpen_sparseBy c (coverAt κ δ) _ _ _).measurableSet
  have pos : CorePositive C (sectors C κ δ c) := corePositive_rule _ _
  have cv := coreCovered_of_reached (coreReached_of_rule (hr C))
  have rare := coreRare_of_power ins (powerRare κ hc real.construction.1 even hδ)
  rcases grow with smooth | slow
  · exact localDecay_of_gradedCore real hG pos box smooth cv rare
  · exact localDecay_of_gradedCore_slow real hG pos box slow cv rare

/-- **The strong goal for a group with a `FluxCover`, from one family.** `GradedCore` and `CoreGrowth` are **open**. -/
theorem massGapStrongFor_of_graded (κ : YangMills.FluxCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      GradedCore C (sectors C κ δ c) → CoreGrowth C (sectors C κ δ c) → PowerInsertions C → YangMillsMassGapStrongFor g := by
  obtain ⟨δ, c, hδ, hc, h⟩ := exists_localDecay_of_graded κ
  exact ⟨δ, c, hδ, hc, fun B C hC box grow ins => ⟨B, C, hC.withMassGap (h C hC.upstream box grow ins)⟩⟩

/-! ## The case of `SO(3)` -/

theorem dist_one_trace (u : SU) : dist u 1 ^ 2 = 2 * (2 - u.val.val.trace.re) := by
  rw [dist_quat, mul_pow, Real.sq_sqrt zero_le_two, FluxReach.quat_one, FluxReach.dist_one_sq, FluxReach.trace_eq]

/-- **The cores are those of the double cover.** -/
theorem core_ofDouble (d : DoubleCover g) {δ : ℝ} (c : ℕ) (P D : ℕ+) (L : ℕ) :
    sparseBy c (coverAt (ofDouble d) (√(2 * δ))) P D L = sparseBy c (d.coverAt δ) P D L := by
  have h : ∀ u : SU, dist u 1 < √(2 * δ) ↔ 2 - δ < u.val.val.trace.re := fun u => by
    rw [Real.lt_sqrt dist_nonneg, dist_one_trace]; constructor <;> intro h <;> linarith
  have hc : ∀ e, clean (l := P * D) (coverAt (ofDouble d) (√(2 * δ))) e = clean (d.coverAt δ) e := fun e => by
    ext U
    exact exists_congr fun u => and_congr Iff.rfl (forall₂_congr fun p _ => h _)
  simp only [sparseBy, hc]

/-- **The general theorem in the case of `SO(3)`**, where nothing is assumed. -/
theorem SO3.ruleReached : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily LocalBox.SO3.group,
    RuleReached C (fluxRule C (cov SO3.fluxCover)) (fluxCoreBy c C (LocalBox.SO3.cover.coverAt δ)) := by
  obtain ⟨δ, c, hδ, hc, h⟩ := FluxCover.ruleReached SO3.fluxCover
  refine ⟨δ ^ 2 / 2, c, by positivity, hc, fun C => ?_⟩
  have e : fluxCoreBy c C (LocalBox.SO3.cover.coverAt (δ ^ 2 / 2)) = fluxCoreBy c C (coverAt SO3.fluxCover δ) := by
    funext N p
    have := core_ofDouble LocalBox.SO3.cover (δ := δ ^ 2 / 2) c (C.period p) (C.denominator N)
      (Nat.log 2 (C.denominator N) ^ 2)
    rw [show 2 * (δ ^ 2 / 2) = δ ^ 2 by ring, Real.sqrt_sq hδ.le] at this
    exact this.symm
  rw [e]; exact h C

end YangMills.FluxCover

#print axioms YangMills.FluxCover.massGapStrongFor_of_graded
#print axioms YangMills.FluxCover.SO3.ruleReached
