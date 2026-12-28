import YangMills.TrackG.Reduction

/-!
# Track G, part 5: what H1 and H2 do and do not say

* `refBox_strong`: H1 is a theorem at `βr = 1/100`, `L = 512`. So H1 alone carries no weight; what
  matters is H1 at a coupling where H2 can hold. `scalingSeed_of_strongReference` is the reduction
  with that reference: H2 alone, from a strong-coupling reference, implies the target.
* `TerminalClose.toConst`: H2 for any kernels implies H2 for the kernels that forget the fine
  configuration. Only the comparison of partition functions is used by the reduction.
* `terminalClose_const_of_seed`: for those kernels H2 FOLLOWS from the seed along the trajectory.
  So for them H2 is the conclusion again, up to constants. The hypothesis has content of its own only
  for kernels that keep the block variables, such as `pathKernel` or an averaging kernel.
* `blockedClose_refl_path`: `BlockedClose` is satisfiable, with zero error, at equal parameters.
* `scalingSeed_of_cubic`: the same reduction using only the two cubic boxes `M⁴` and `(2M)⁴`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackG

/-- **H1 holds at strong coupling.** -/
theorem refBox_strong : RefBox (1 / 100) 256 2 (8 / 1000) :=
  ⟨by norm_num, by norm_num,
    (le_abs_self _).trans (Dob.Seed.seed0_strong (by norm_num) le_rfl)⟩

/-- With the strong-coupling reference, H2 alone implies the target. -/
theorem scalingSeed_of_strongReference {κ : KernelFamily} (hκ : κ.Markov) {s ε η : ℝ}
    (hs : 0 < s) (hη : η ≤ 1 / 2) (hsum : 3 * (ε + 2 * η) ≤ 0.05)
    (H2 : TerminalClose κ (1 / 100) 256 2 s ε η) : SU2ScalingSeed :=
  scalingSeed_of_refBox_of_terminalClose hκ hs hη (by linarith) refBox_strong H2

/-- The kernels that forget the fine configuration. -/
def constKernel : KernelFamily := fun _ _ _ N _ =>
  Kernel.const _ (haarConfigG UGroup.su2 (Site := QTorus N))

theorem constKernel_markov : constKernel.Markov := fun _ _ _ _ _ => by
  unfold constKernel; infer_instance

theorem isBlocked_const {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    IsBlocked (haarConfigG UGroup.su2 (Site := QTorus (fine R N)))
      (haarConfigG UGroup.su2 (Site := QTorus N)) (constKernel β R N) (boltz β)
      (fun _ => partitionG UGroup.su2 (Site := QTorus (fine R N)) β) where
  pos _ := partition_pos hβ
  integrable := integrable_const _
  push := by
    have e : ⇑(constKernel β R N) = fun _ => haarConfigG UGroup.su2 (Site := QTorus N) := by
      funext U; exact Kernel.const_apply _ _
    rw [e, Measure.bind_const, withDensity_const, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_boltz hβ)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    rfl

theorem blockedClose_const {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') {R R' : ℕ} [NeZero R]
    [NeZero R'] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c ε : ℝ}
    (h : |Real.log (partitionG UGroup.su2 (Site := QTorus (fine R N)) β) -
      Real.log (partitionG UGroup.su2 (Site := QTorus (fine R' N)) β') - c| ≤ ε) :
    BlockedClose constKernel β β' R R' N c ε 0 :=
  ⟨_, _, isBlocked_const hβ R N, isBlocked_const hβ' R' N, Set.univ, MeasurableSet.univ,
    fun _ _ => h, by simp, by simp⟩

/-- H2 for any kernels implies H2 for the constant kernels. -/
theorem TerminalClose.toConst {κ : KernelFamily} (hκ : κ.Markov) {βr : ℝ} (hβr : 0 ≤ βr)
    {Rr M : ℕ} [NeZero Rr] [NeZero M] {s ε η : ℝ} (hη : η ≤ 1 / 2)
    (H : TerminalClose κ βr Rr M s ε η) :
    TerminalClose constKernel βr Rr M s (ε + 2 * η) 0 := by
  obtain ⟨β₀, h0, H⟩ := H
  refine ⟨β₀, h0, fun β hβ => ?_⟩
  obtain ⟨R, i, v, h1, h2, h3, h4⟩ := H β hβ
  have hβ' := h0.le.trans hβ
  exact ⟨R, i, v, h1, h2, blockedClose_const hβ' hβr (h3.log_partition hκ hβ' hβr hη),
    blockedClose_const hβ' hβr (h4.log_partition hκ hβ' hβr hη)⟩

theorem defect_nonneg {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    0 ≤ defect UGroup.su2 β L := by
  have := (RPrime.hyp_of_ordSpectral (ordSpectralRep_wilson (G := UGroup.su2) hβ)).sub0
    L (2 * L) (2 * L) (2 * L) hL (by omega) (by omega) (by omega)
  unfold defect E8.seed0
  linarith

/-- **For constant kernels H2 is the conclusion again**: it follows from the seed at scales that
are multiples of `M` along the trajectory, for any reference with defect `≤ τ`. -/
theorem terminalClose_const_of_seed {βr : ℝ} (hβr : 0 ≤ βr) {Rr M : ℕ} [NeZero Rr] [NeZero M]
    (hL : 2 ≤ Rr * M) {τ : ℝ} (href : defect UGroup.su2 βr (Rr * M) ≤ τ) {s β₀ : ℝ} (h0 : 0 < β₀)
    (H : ∀ β, β₀ ≤ β → ∃ (R : ℕ) (_ : NeZero R), Rr ≤ R ∧ (R : ℝ) ≤ s * twoLoopLength β ∧
      defect UGroup.su2 β (R * M) ≤ τ) :
    TerminalClose constKernel βr Rr M s (τ / 2) 0 := by
  refine ⟨β₀, h0, fun β hβ => ?_⟩
  obtain ⟨R, i, h1, h2, h3⟩ := H β hβ
  have hβ' := h0.le.trans hβ
  have hM : (0 : ℝ) < (M : ℝ) ^ 4 := by
    have : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
    positivity
  have n1 := defect_nonneg hβ' (hL.trans (Nat.mul_le_mul_right M h1))
  have n2 := defect_nonneg hβr hL
  rw [defect_eq] at h3 n1 href n2
  set a := Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (tall M))) β)
  set b := Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (cube M))) β)
  set a' := Real.log (partitionG UGroup.su2 (Site := QTorus (fine Rr (tall M))) βr)
  set b' := Real.log (partitionG UGroup.su2 (Site := QTorus (fine Rr (cube M))) βr)
  have e2 : (b - b') / (16 * (M : ℝ) ^ 4) * (16 * (M : ℝ) ^ 4) = b - b' :=
    div_mul_cancel₀ _ (by positivity)
  have e1 : (b - b') / (16 * (M : ℝ) ^ 4) * (8 * (M : ℝ) ^ 4) = (b - b') / 2 := by linarith
  refine ⟨R, i, (b - b') / (16 * (M : ℝ) ^ 4), h1, h2, blockedClose_const hβ' hβr ?_,
    blockedClose_const hβ' hβr ?_⟩
  · rw [e1]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [e2, sub_self, abs_zero]
    linarith

/-- The round trip with the strong reference: the seed with threshold `0.033` at even scales `2R`
gives H2 for constant kernels with exactly the error that `scalingSeed_of_strongReference` accepts. -/
theorem terminalClose_const_strong_of_seed {s β₀ : ℝ} (h0 : 0 < β₀)
    (H : ∀ β, β₀ ≤ β → ∃ (R : ℕ) (_ : NeZero R), 256 ≤ R ∧ (R : ℝ) ≤ s * twoLoopLength β ∧
      defect UGroup.su2 β (R * 2) ≤ 0.033) :
    TerminalClose constKernel (1 / 100) 256 2 s (0.033 / 2) 0 ∧
      3 * ((0.033 / 2 : ℝ) + 2 * 0) ≤ 0.05 :=
  ⟨terminalClose_const_of_seed (by norm_num) (by norm_num)
    (refBox_strong.2.2.trans (by norm_num)) h0 H, by norm_num⟩

/-- `BlockedClose` holds with zero error at equal parameters, for the path kernels. -/
theorem blockedClose_refl_path {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] : BlockedClose pathKernel β β R R N 0 0 0 :=
  ⟨_, _, isBlocked_pathDensity hβ, isBlocked_pathDensity hβ, DensityClose.refl _ _⟩

/-! ## Cubic boxes only -/

/-- Block torus `M⁴`. -/
def small (M : ℕ) : Fin 4 → ℕ := ![M, M, M, M]

instance (M : ℕ) [NeZero M] : ∀ μ, NeZero (small M μ) := fun μ => by
  have h := NeZero.ne M
  fin_cases μ <;> exact ⟨by simp [small, h]⟩

/-- The four-direction defect `16 log Z(L⁴) − log Z((2L)⁴)`. -/
def cubicDefect (β : ℝ) (L : ℕ) : ℝ := E8.Ddef (FwG UGroup.su2 β) L

/-- H2 on the cubic boxes `M⁴` and `(2M)⁴`. -/
def TerminalCloseCubic (κ : KernelFamily) (βr : ℝ) (Rr M : ℕ) [NeZero Rr] [NeZero M]
    (s ε η : ℝ) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ (R : ℕ) (_ : NeZero R) (v : ℝ),
    Rr ≤ R ∧ (R : ℝ) ≤ s * twoLoopLength β ∧
    BlockedClose κ β βr R Rr (small M) (v * (M : ℝ) ^ 4) ε η ∧
    BlockedClose κ β βr R Rr (cube M) (v * (16 * (M : ℝ) ^ 4)) ε η

theorem cubicDefect_eq (β : ℝ) (R M : ℕ) [NeZero R] [NeZero M] :
    cubicDefect β (R * M) =
      16 * Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (small M))) β) -
        Real.log (partitionG UGroup.su2 (Site := QTorus (fine R (cube M))) β) := by
  have e1 : (![R * M, R * M, R * M, R * M] : Fin 4 → ℕ) = fine R (small M) := by
    funext μ; fin_cases μ <;> simp [fine, small]
  have e2 : (![2 * (R * M), 2 * (R * M), 2 * (R * M), 2 * (R * M)] : Fin 4 → ℕ) =
      fine R (cube M) := by
    funext μ; fin_cases μ <;> simp [fine, cube] <;> ring
  unfold cubicDefect E8.Ddef FwG
  rw [e1, e2, Zq_eq, Zq_eq]

/-- **Cubic form of the conditional reduction.** -/
theorem scalingSeed_of_cubic {κ : KernelFamily} (hκ : κ.Markov) {βr : ℝ} (hβr : 0 ≤ βr)
    {Rr M : ℕ} [NeZero Rr] [NeZero M] {s δ ε η : ℝ} (hs : 0 < s) (hη : η ≤ 1 / 2)
    (hsum : δ + 17 * (ε + 2 * η) ≤ 0.058) (hL : 256 ≤ Rr * M)
    (H1 : cubicDefect βr (Rr * M) ≤ δ) (H2 : TerminalCloseCubic κ βr Rr M s ε η) :
    SU2ScalingSeed := by
  obtain ⟨β₀, hβ₀, H⟩ := H2
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨s * M, β₀, mul_pos hs hM, hβ₀, fun β hβ => ?_⟩
  obtain ⟨R, _, v, hRR, hR, h1, h2⟩ := H β hβ
  have hβ' := hβ₀.le.trans hβ
  have hL' : 256 ≤ R * M := hL.trans (Nat.mul_le_mul_right M hRR)
  have a1 := abs_le.1 (h1.log_partition hκ hβ' hβr hη)
  have a2 := abs_le.1 (h2.log_partition hκ hβ' hβr hη)
  have hD := (E8.seed_le_D2 (RPrime.hyp_of_ordSpectral
    (ordSpectralRep_wilson (G := UGroup.su2) hβ')) (R * M) (by omega)).1
  refine ⟨R * M, ⟨hL', ?_⟩, ?_⟩
  · rw [cubicDefect_eq] at H1
    have hD' : defect UGroup.su2 β (R * M) ≤ cubicDefect β (R * M) := hD
    rw [cubicDefect_eq] at hD'
    linarith [a1.2, a2.1]
  · push_cast
    nlinarith

end YangMills.TrackG

#print axioms YangMills.TrackG.refBox_strong
#print axioms YangMills.TrackG.scalingSeed_of_strongReference
#print axioms YangMills.TrackG.TerminalClose.toConst
#print axioms YangMills.TrackG.terminalClose_const_of_seed
#print axioms YangMills.TrackG.terminalClose_const_strong_of_seed
#print axioms YangMills.TrackG.blockedClose_refl_path
#print axioms YangMills.TrackG.scalingSeed_of_cubic
