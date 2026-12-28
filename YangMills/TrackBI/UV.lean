import YangMills.TrackBI.Kernel
import YangMills.TrackBI.Sharp
import YangMills.TrackBI.Defect

/-!
# Track BI, part 14: ultraviolet control from the averaging kernel

`SmallClose` and `LargeSmall` are **unproved inputs** about the exact blocked densities. Together they
give Track G's `TerminalClose` for the averaging kernel (`terminalClose_avg`), and this gives the
statement `UV U K β₀` of Track BH with an explicit `U` (`uv_of_split`). The reference coupling is any
`βr ≥ 1`: no strong coupling is used, and `ε` need not be small.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackG

noncomputable section

namespace YangMills.TrackBI

/-- Configurations with every plaquette term below `t`. -/
def Small (t : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Set (Conf N) := {V | ∀ p, plaqTerm V p < t}

theorem measurableSet_Small (t : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    MeasurableSet (Small t N) := by
  rw [Small, Set.setOf_forall]
  exact MeasurableSet.iInter fun p =>
    (isOpen_lt (continuous_plaqTerm p) continuous_const).measurableSet

/-- **Small-field input.** On `Small t N` the two blocked densities have log-ratio within `ε` of `c`. -/
def SmallClose (a : ℝ → ℕ → ℝ) (t β βr : ℝ) (R Rr : ℕ) [NeZero R] [NeZero Rr] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (c ε : ℝ) : Prop :=
  ∀ V ∈ Small t N,
    |Real.log (avgDensity (a β R) β R N V) - Real.log (avgDensity (a βr Rr) βr Rr N V) - c| ≤ ε

/-- **Large-field input.** The blocked density has at most a fraction `η` of its mass off `Small`. -/
def LargeSmall (a : ℝ → ℕ → ℝ) (t β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (η : ℝ) : Prop :=
  ∫ V in (Small t N)ᶜ, avgDensity (a β R) β R N V ∂haarConfigG UGroup.su2 ≤
    η * ∫ V, avgDensity (a β R) β R N V ∂haarConfigG UGroup.su2 (Site := QTorus N)

theorem blockedClose_avg {a : ℝ → ℕ → ℝ} {t β βr : ℝ} {R Rr : ℕ} [NeZero R] [NeZero Rr]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c ε η : ℝ} (h1 : SmallClose a t β βr R Rr N c ε)
    (h2 : LargeSmall a t β R N η) (h3 : LargeSmall a t βr Rr N η) :
    BlockedClose (avgKernel a) β βr R Rr N c ε η :=
  ⟨_, _, isBlocked_avg a β R N, isBlocked_avg a βr Rr N, Small t N, measurableSet_Small t N, h1, h2,
    h3⟩

/-- **H2 for the averaging kernel, split.** `Rb β` is the block size at bare coupling `β`. -/
structure SplitH2 (a : ℝ → ℕ → ℝ) (t βr : ℝ) (Rr M : ℕ) [NeZero Rr] [NeZero M] (s ε η β₀ : ℝ)
    (Rb : ℝ → ℕ) [∀ β, NeZero (Rb β)] (v : ℝ → ℝ) : Prop where
  scale : ∀ β, β₀ ≤ β → Rr ≤ Rb β ∧ (Rb β : ℝ) ≤ s * twoLoopLength β
  small_tall : ∀ β, β₀ ≤ β → SmallClose a t β βr (Rb β) Rr (tall M) (v β * (8 * (M : ℝ) ^ 4)) ε
  small_cube : ∀ β, β₀ ≤ β → SmallClose a t β βr (Rb β) Rr (cube M) (v β * (16 * (M : ℝ) ^ 4)) ε
  large_tall : ∀ β, β₀ ≤ β → LargeSmall a t β (Rb β) (tall M) η
  large_cube : ∀ β, β₀ ≤ β → LargeSmall a t β (Rb β) (cube M) η
  ref_tall : LargeSmall a t βr Rr (tall M) η
  ref_cube : LargeSmall a t βr Rr (cube M) η

theorem terminalClose_avg {a : ℝ → ℕ → ℝ} {t βr : ℝ} {Rr M : ℕ} [NeZero Rr] [NeZero M]
    {s ε η β₀ : ℝ} {Rb : ℝ → ℕ} [∀ β, NeZero (Rb β)] {v : ℝ → ℝ} (h0 : 0 < β₀)
    (h : SplitH2 a t βr Rr M s ε η β₀ Rb v) : TerminalClose (avgKernel a) βr Rr M s ε η :=
  ⟨β₀, h0, fun β hβ => ⟨Rb β, inferInstance, v β, (h.scale β hβ).1, (h.scale β hβ).2,
    blockedClose_avg (h.small_tall β hβ) (h.large_tall β hβ) h.ref_tall,
    blockedClose_avg (h.small_cube β hβ) (h.large_cube β hβ) h.ref_cube⟩⟩

/-- **UV from closeness to any reference**, for any Markov family. The conclusion is
`TrackBH.UV U (s * M) β₀` with `U = defect at the reference + 3 (ε + 2 η)`. -/
theorem uv_of_terminalClose {κ : KernelFamily} (hκ : κ.Markov) {βr : ℝ} (hβr : 0 ≤ βr) {Rr M : ℕ}
    [NeZero Rr] [NeZero M] (hL : 2 ≤ Rr * M) {s ε η : ℝ} (hη : η ≤ 1 / 2)
    (H : TerminalClose κ βr Rr M s ε η) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧
      defect UGroup.su2 β L ≤ defect UGroup.su2 βr (Rr * M) + 3 * (ε + 2 * η) ∧
      (L : ℝ) ≤ s * M * twoLoopLength β := by
  obtain ⟨β₀, h0, H⟩ := H
  refine ⟨β₀, h0, fun β hβ => ?_⟩
  obtain ⟨R, _, v, hRR, hR, h1, h2⟩ := H β hβ
  refine ⟨R * M, hL.trans (Nat.mul_le_mul_right M hRR), ?_, ?_⟩
  · linarith [(abs_le.1 (defect_transfer hκ (h0.le.trans hβ) hβr hη h1 h2)).2]
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- **UV from the split inputs**, with an explicit bound. -/
theorem uv_of_split : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ → ℕ → ℝ) (t βr : ℝ) (Rr M : ℕ) [NeZero Rr]
    [NeZero M] (s ε η β₀ : ℝ) (Rb : ℝ → ℕ) [∀ β, NeZero (Rb β)] (v : ℝ → ℝ),
    1 ≤ βr → 2 ≤ Rr * M → η ≤ 1 / 2 → 0 < β₀ → SplitH2 a t βr Rr M s ε η β₀ Rb v →
    ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ defect UGroup.su2 β L ≤
      C * ((Rr * M : ℕ) : ℝ) ^ 3 + 36 * ((Rr * M : ℕ) : ℝ) ^ 2 * Real.log βr + 3 * (ε + 2 * η) ∧
      (L : ℝ) ≤ s * M * twoLoopLength β := by
  obtain ⟨C, hC, hd⟩ := su2_defect_upper
  refine ⟨C, hC, fun a t βr Rr M _ _ s ε η β₀ Rb _ v h1 hL hη h0 h β hβ => ?_⟩
  have hsc := h.scale β hβ
  have ht := defect_transfer (avgKernel_markov a) (h0.le.trans hβ) (zero_le_one.trans h1) hη
    (blockedClose_avg (h.small_tall β hβ) (h.large_tall β hβ) h.ref_tall)
    (blockedClose_avg (h.small_cube β hβ) (h.large_cube β hβ) h.ref_cube)
  refine ⟨Rb β * M, hL.trans (Nat.mul_le_mul_right M hsc.1), ?_, ?_⟩
  · linarith [(abs_le.1 ht).2, hd βr h1 (Rr * M) hL]
  · push_cast
    nlinarith [hsc.2, Nat.cast_nonneg (α := ℝ) M]

/-- **Large fields of the fine measure, all plaquettes at once.** Useful only while the number of
plaquettes is below `exp (β t / 2)`, so not up to the two-loop length. -/
theorem large_field_union : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)], (∀ μ, Even (N μ)) → Real.log β ≤ N 0 * N 1 → ∀ t : ℝ,
      (ymMeasureG UGroup.su2 (Site := QTorus N) β).real (Small t N)ᶜ ≤
        Fintype.card (Plaquette (QTorus N)) * (C * Real.exp (-(β * t / 2))) := by
  obtain ⟨C, hC, h⟩ := large_field_sharp_large
  refine ⟨C, hC, fun β hβ N _ he hl t => ?_⟩
  have e : (Small t N)ᶜ = ⋃ p : Plaquette (QTorus N), {U : Conf N | t ≤ plaqTerm U p} := by
    ext U; simp [Small]
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_).trans_eq (nsmul_eq_mul _ _)
  simpa using h β hβ N he hl {p} t

end YangMills.TrackBI

#print axioms YangMills.TrackBI.terminalClose_avg
#print axioms YangMills.TrackBI.uv_of_terminalClose
#print axioms YangMills.TrackBI.uv_of_split
#print axioms YangMills.TrackBI.large_field_union
