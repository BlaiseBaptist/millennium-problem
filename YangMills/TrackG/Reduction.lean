import YangMills.TrackG.PathBlocking
import YangMills.Target

/-!
# Track G, part 4: a conditional reduction of `SU2ScalingSeed`

**This is a reduction, not a solution.** Both hypotheses below are about the actual SU(2) Wilson
measure, and neither is proved here at weak coupling.

* `RefBox βr Rr M δ` (H1): at ONE coupling `βr` and ONE box `L = Rr * M`, the defect is `≤ δ`.
* `TerminalClose κ βr Rr M s ε η` (H2): for every `β ≥ β₀` there is a block size `R`, between `Rr`
  and `s` two-loop lengths, such that the exact density of the Wilson measure at `β` blocked by `R`
  agrees with that of the Wilson measure at `βr` blocked by `Rr`, on the same block torus. Agreement:
  log-ratio within `ε` of a volume term `v · #sites`, off a set carrying at most a fraction `η` of
  either mass. The same `v` serves the box and its double. The bound is uniform in `β`.

`κ` is the family of blocking kernels: any probability kernels from fine to block configurations.
"Equal terminal coupling" is encoded by the choice of `R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackG

/-- SU(2) configurations on the torus with sides `N`. -/
abbrev Conf (N : Fin 4 → ℕ) := GaugeConfig UGroup.su2 (QTorus N)

/-- A family of blocking kernels. -/
abbrev KernelFamily := ∀ (_β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
  Kernel (Conf (fine R N)) (Conf N)

/-- Every member is a probability kernel. -/
def KernelFamily.Markov (κ : KernelFamily) : Prop :=
  ∀ (β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], IsMarkovKernel (κ β R N)

/-- Straight-path blocking. -/
def pathKernel : KernelFamily := fun _ R _ N _ =>
  Kernel.deterministic (hol (G := UGroup.su2) (R := R) (N := N)) measurable_hol

theorem pathKernel_markov : pathKernel.Markov := fun _ _ _ _ _ => by
  unfold pathKernel; infer_instance

/-- The exact blocked densities of the Wilson weights at `(β, R)` and `(β', R')` on the block torus
`N` are close, up to the constant `c`. -/
def BlockedClose (κ : KernelFamily) (β β' : ℝ) (R R' : ℕ) [NeZero R] [NeZero R'] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (c ε η : ℝ) : Prop :=
  ∃ ρ ρ' : Conf N → ℝ,
    IsBlocked (haarConfigG UGroup.su2 (Site := QTorus (fine R N)))
      (haarConfigG UGroup.su2 (Site := QTorus N)) (κ β R N) (boltz β) ρ ∧
    IsBlocked (haarConfigG UGroup.su2 (Site := QTorus (fine R' N)))
      (haarConfigG UGroup.su2 (Site := QTorus N)) (κ β' R' N) (boltz β') ρ' ∧
    DensityClose (haarConfigG UGroup.su2 (Site := QTorus N)) ρ ρ' c ε η

/-- Block torus `M × (2M)³`. -/
def tall (M : ℕ) : Fin 4 → ℕ := ![M, 2 * M, 2 * M, 2 * M]
/-- Block torus `(2M)⁴`. -/
def cube (M : ℕ) : Fin 4 → ℕ := ![2 * M, 2 * M, 2 * M, 2 * M]

instance (M : ℕ) [NeZero M] : ∀ μ, NeZero (tall M μ) := fun μ => by
  have h := NeZero.ne M
  fin_cases μ <;> exact ⟨by simp [tall, h]⟩
instance (M : ℕ) [NeZero M] : ∀ μ, NeZero (cube M μ) := fun μ => by
  have h := NeZero.ne M
  fin_cases μ <;> exact ⟨by simp [cube, h]⟩

/-- **H1**, the reference-box estimate: one coupling, one box. -/
def RefBox (βr : ℝ) (Rr M : ℕ) (δ : ℝ) : Prop :=
  0 ≤ βr ∧ 256 ≤ Rr * M ∧ defect UGroup.su2 βr (Rr * M) ≤ δ

/-- **H2**, closeness of the exact blocked densities, uniformly in the cutoff. -/
def TerminalClose (κ : KernelFamily) (βr : ℝ) (Rr M : ℕ) [NeZero Rr] [NeZero M]
    (s ε η : ℝ) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ (R : ℕ) (_ : NeZero R) (v : ℝ),
    Rr ≤ R ∧ (R : ℝ) ≤ s * twoLoopLength β ∧
    BlockedClose κ β βr R Rr (tall M) (v * (8 * (M : ℝ) ^ 4)) ε η ∧
    BlockedClose κ β βr R Rr (cube M) (v * (16 * (M : ℝ) ^ 4)) ε η

theorem defect_eq (β : ℝ) (R M : ℕ) [NeZero R] [NeZero M] :
    defect UGroup.su2 β (R * M) =
      2 * Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (tall M))) β) -
        Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (cube M))) β) := by
  have e1 : (![R * M, 2 * (R * M), 2 * (R * M), 2 * (R * M)] : Fin 4 → ℕ) = fine R (tall M) := by
    funext μ; fin_cases μ <;> simp [fine, tall] <;> ring
  have e2 : (![2 * (R * M), 2 * (R * M), 2 * (R * M), 2 * (R * M)] : Fin 4 → ℕ) =
      fine R (cube M) := by
    funext μ; fin_cases μ <;> simp [fine, cube] <;> ring
  unfold defect E8.seed0 FwG
  rw [e1, e2, Zq_eq, Zq_eq]

/-- Closeness of the blocked densities compares the partition functions of the two cutoffs. -/
theorem BlockedClose.log_partition {κ : KernelFamily} (hκ : κ.Markov) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') {R R' : ℕ} [NeZero R] [NeZero R'] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {c ε η : ℝ} (hη : η ≤ 1 / 2) (h : BlockedClose κ β β' R R' N c ε η) :
    |Real.log (partitionG UGroup.su2 (Site := QTorus (fine R N)) β) -
      Real.log (partitionG UGroup.su2 (Site := QTorus (fine R' N)) β') - c| ≤ ε + 2 * η := by
  haveI := hκ β R N
  haveI := hκ β' R' N
  obtain ⟨ρ, ρ', h1, h2, h3⟩ := h
  have z1 := h1.integral_eq (integrable_boltz hβ) fun _ => (Real.exp_pos _).le
  have z2 := h2.integral_eq (integrable_boltz hβ') fun _ => (Real.exp_pos _).le
  have p1 : 0 < ∫ V, ρ V ∂haarConfigG UGroup.su2 (Site := QTorus N) := by
    rw [z1]; exact partition_pos hβ
  have p2 : 0 < ∫ V, ρ' V ∂haarConfigG UGroup.su2 (Site := QTorus N) := by
    rw [z2]; exact partition_pos hβ'
  have := h3.log_integral h1.pos h2.pos h1.integrable h2.integrable p1 p2 hη
  rwa [z1, z2] at this

/-- **Transfer of the defect.** If the blocked densities on `M × (2M)³` and on `(2M)⁴` are close,
with volume terms `8 M⁴ v` and `16 M⁴ v`, the defects differ by at most `3 (ε + 2η)`. -/
theorem defect_transfer {κ : KernelFamily} (hκ : κ.Markov) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') {R R' M : ℕ} [NeZero R] [NeZero R'] [NeZero M] {v ε η : ℝ} (hη : η ≤ 1 / 2)
    (h1 : BlockedClose κ β β' R R' (tall M) (v * (8 * (M : ℝ) ^ 4)) ε η)
    (h2 : BlockedClose κ β β' R R' (cube M) (v * (16 * (M : ℝ) ^ 4)) ε η) :
    |defect UGroup.su2 β (R * M) - defect UGroup.su2 β' (R' * M)| ≤ 3 * (ε + 2 * η) := by
  have a1 := abs_le.1 (h1.log_partition hκ hβ hβ' hη)
  have a2 := abs_le.1 (h2.log_partition hκ hβ hβ' hη)
  rw [defect_eq, defect_eq]
  exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-- **Conditional reduction: H1 and H2 imply `SU2ScalingSeed`.** -/
theorem scalingSeed_of_refBox_of_terminalClose {κ : KernelFamily} (hκ : κ.Markov) {βr : ℝ}
    {Rr M : ℕ} [NeZero Rr] [NeZero M] {s δ ε η : ℝ} (hs : 0 < s) (hη : η ≤ 1 / 2)
    (hsum : δ + 3 * (ε + 2 * η) ≤ 0.058)
    (H1 : RefBox βr Rr M δ) (H2 : TerminalClose κ βr Rr M s ε η) : SU2ScalingSeed := by
  obtain ⟨hβr, hL, hδ⟩ := H1
  obtain ⟨β₀, hβ₀, H⟩ := H2
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨s * M, β₀, mul_pos hs hM, hβ₀, fun β hβ => ?_⟩
  obtain ⟨R, _, v, hRR, hR, h1, h2⟩ := H β hβ
  refine ⟨R * M, ⟨hL.trans (Nat.mul_le_mul_right M hRR), ?_⟩, ?_⟩
  · have := (abs_le.1 (defect_transfer hκ (hβ₀.le.trans hβ) hβr hη h1 h2)).2
    linarith
  · push_cast
    nlinarith

end YangMills.TrackG

#print axioms YangMills.TrackG.isBlocked_pathDensity
#print axioms YangMills.TrackG.partition_eq_integral_pathDensity
#print axioms YangMills.TrackG.defect_transfer
#print axioms YangMills.TrackG.scalingSeed_of_refBox_of_terminalClose
