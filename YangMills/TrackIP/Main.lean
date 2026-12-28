import YangMills.TrackIP.Interp
import YangMills.TrackTD.Main
import YangMills.TrackOS.Loss

/-!
# Track IP, part 4: what a sign would give, and why no soft argument gives it

* `SlopeIntegral` (**open**) is the integrated sign along the SU(2) orbit; `oneStep_iff`: it is `OneStep`, exactly.
* `SlopeSign` (pointwise in `s`) is sufficient (`oneStep_of_slopeSign`). It is refuted numerically (`docs/tracks/IP.md`), not in Lean:
  by `slope_neg_of_dip` any `s` with `D_s < D_0` breaks it.
* `stepLoss_iff`: at `b = 2`, `StepLoss` is a lower bound on the same integral. A loss of `k` doublings allows it to be negative by
  the descent `D(T f, L) - D(T f, 2^k L)` of the decimated theory, and by nothing else.
* `slope_lt_of_dip`: a dip of depth `c` at `s` forces a slope below `-c/s`; a margin at `s = 1` does not enter.
* `noSeed_slope_neg`, `z2_slope_neg`: in a theory without a seed the slope is negative somewhere. So a positivity proof valid
  for every group is impossible.
* `trace_sign_neg`, `trace_sign_pos`: for a positive transfer matrix and a symmetric insertion the second-order term can have
  either sign. Reflection positivity alone does not decide it.
-/

set_option autoImplicit false

open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackF YangMills.TrackTD YangMills.TrackME

noncomputable section

namespace YangMills.TrackIP

variable {d : ℕ} {G : UGroup d}

theorem cls_wilson (G : UGroup d) (β : ℝ) : Cls (wilsonW G β) := fun k u => by
  unfold wilsonW
  have : ((k * u * k⁻¹ : G.carrier) : Matrix (Fin d) (Fin d) ℂ).trace = (u : Matrix (Fin d) (Fin d) ℂ).trace := by
    have h : ((k * u * k⁻¹ : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = (k : Matrix (Fin d) (Fin d) ℂ) * u *
      ((k⁻¹ : G.carrier) : Matrix (Fin d) (Fin d) ℂ) := rfl
    rw [h, Matrix.trace_mul_cycle]
    have h2 : ((k⁻¹ : G.carrier) : Matrix (Fin d) (Fin d) ℂ) * (k : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      have : ((k⁻¹ * k : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = 1 := by rw [inv_mul_cancel]; rfl
      exact this
    rw [h2, one_mul]
  rw [this]

theorem cls_rstep {f : G.carrier → ℝ} (cf : Cls f) (ζ : ℝ) : Cls (rstep (haarG G) ζ f) := fun k u => by
  unfold rstep
  rw [Cls.convPow (haarG G) (g := fun y => f y ^ ζ) (fun k u => by simp only [cf k u]) 3]

/-- One Migdal-Kadanoff step is `rstep 4`. -/
theorem decW_succ (β : ℝ) (n : ℕ) : decW G 2 β (n + 1) = rstep (haarG G) 4 (decW G 2 β n) := by
  rw [rstep_four]; rfl

theorem cls_decW (β : ℝ) (n : ℕ) : Cls (decW G 2 β n) := by
  induction n with
  | zero => exact cls_wilson G β
  | succ n ih => rw [decW_succ]; exact cls_rstep ih 4

/-! ## The sign and the step inequality -/

/-- **OPEN.** The integrated sign: whenever the defect is above `δ`, the finite-size effect integrates to `≥ 0`. -/
def SlopeIntegral (δ : ℝ) (L₀ : ℕ) [NeZero L₀] (A : ℝ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, ((n + m + 1 : ℕ) : ℝ) ≤ A * β →
    δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 * (2 ^ m * L₀)) →
      0 ≤ ∫ s in (0 : ℝ)..1, slope (2 ^ m * L₀) (decW UGroup.su2 2 β n) 4 s

/-- The pointwise sign. Sufficient; refuted numerically. -/
def SlopeSign (δ : ℝ) (L₀ : ℕ) [NeZero L₀] (A : ℝ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, ((n + m + 1 : ℕ) : ℝ) ≤ A * β →
    δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 * (2 ^ m * L₀)) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ slope (2 ^ m * L₀) (decW UGroup.su2 2 β n) 4 s

/-- **The integrated sign is the one-step inequality, exactly.** -/
theorem oneStep_iff {δ A : ℝ} {L₀ : ℕ} [NeZero L₀] : OneStep δ L₀ A ↔ SlopeIntegral δ L₀ A := by
  have key : ∀ (β : ℝ) (n m : ℕ), (defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀)) δ) ↔
      (δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 * (2 ^ m * L₀)) →
        0 ≤ ∫ s in (0 : ℝ)..1, slope (2 ^ m * L₀) (decW UGroup.su2 2 β n) 4 s) := fun β n m => by
    have h := decW_cont_pos UGroup.su2 2 β n
    rw [← defect_sub h.1 h.2 (cls_decW β n), ← decW_succ, show 2 ^ (m + 1) * L₀ = 2 * (2 ^ m * L₀) by ring,
      sub_nonneg, le_max_iff]
    constructor
    · rintro (h | h) h'
      · exact h
      · exact absurd h (not_le.2 h')
    · intro h
      by_cases h' : δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 * (2 ^ m * L₀))
      · exact Or.inl (h h')
      · exact Or.inr (not_lt.1 h')
  unfold OneStep SlopeIntegral
  simp only [key]

theorem oneStep_of_slopeSign {δ A : ℝ} {L₀ : ℕ} [NeZero L₀] (h : SlopeSign δ L₀ A) : OneStep δ L₀ A :=
  oneStep_iff.2 (h.mono fun _ h n m h1 h2 => intervalIntegral.integral_nonneg zero_le_one (h n m h1 h2))

section general
variable {f : G.carrier → ℝ} {L : ℕ} [NeZero L]

/-- With the pointwise sign up to `s`, every intermediate theory has at least the defect of the true one. -/
theorem defect_le_DI (hf : Continuous f) (hf0 : ∀ x, 0 < f x) {ζ s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, 0 ≤ slope L f ζ t) : defectW G f (2 * L) ≤ DI L f ζ s := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hasDerivAt_DI (L := L) hf hf0 ζ t) ((continuous_slope hf hf0 ζ).intervalIntegrable _ _)
  have := intervalIntegral.integral_nonneg (μ := volume) hs h
  rw [e, DI_zero] at this
  linarith

/-- **A dip breaks the sign.** -/
theorem slope_neg_of_dip (hf : Continuous f) (hf0 : ∀ x, 0 < f x) {ζ s : ℝ} (hs : 0 ≤ s)
    (h : DI L f ζ s < defectW G f (2 * L)) : ∃ t ∈ Set.Icc 0 s, slope L f ζ t < 0 := by
  by_contra! h'
  exact absurd (defect_le_DI hf hf0 hs h') (not_le.2 h)

/-- The step inequality for one weight fails only if the slope is negative somewhere. -/
theorem slope_neg_of_step_fails (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : Cls f) {ζ : ℝ}
    (h : defectW G (rstep (haarG G) ζ f) L < defectW G f (2 * L)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, slope L f ζ t < 0 :=
  slope_neg_of_dip hf hf0 zero_le_one (by rwa [DI_one hf hf0 cf])

/-- **A dip of depth `c` at `s` forces a slope below `-c/s`**, whatever happens at `s = 1`. -/
theorem slope_lt_of_dip (hf : Continuous f) (hf0 : ∀ x, 0 < f x) {ζ s c : ℝ} (hs : 0 < s)
    (h : DI L f ζ s < defectW G f (2 * L) - c) : ∃ t ∈ Set.Icc 0 s, slope L f ζ t < -(c / s) := by
  by_contra! h'
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hasDerivAt_DI (L := L) hf hf0 ζ t) ((continuous_slope hf hf0 ζ).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hs.le intervalIntegrable_const
    ((continuous_slope (L := L) hf hf0 ζ).intervalIntegrable 0 s) h'
  rw [e, DI_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg,
    mul_div_cancel₀ _ hs.ne'] at h2
  linarith

end general

/-! ## Bounded loss -/

/-- **What a loss of `k` doublings buys**, for one weight and one box. -/
theorem lossStep_iff {β δ : ℝ} {n m k L₀ : ℕ} [NeZero L₀] :
    (defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1 + k) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀)) δ) ↔
    (δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1 + k) * L₀) →
      -(defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) -
          defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ (m + k) * L₀)) ≤
        ∫ s in (0 : ℝ)..1, slope (2 ^ (m + k) * L₀) (decW UGroup.su2 2 β n) 4 s) := by
  have h := decW_cont_pos UGroup.su2 2 β n
  rw [← defect_sub h.1 h.2 (cls_decW β n), ← decW_succ,
    show 2 ^ (m + 1 + k) * L₀ = 2 * (2 ^ (m + k) * L₀) by ring, le_max_iff]
  constructor
  · rintro (h | h) h'
    · linarith
    · exact absurd h (not_le.2 h')
  · intro h
    by_cases h' : δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 * (2 ^ (m + k) * L₀))
    · exact Or.inl (by linarith [h h'])
    · exact Or.inr (not_lt.1 h')

/-- **`StepLoss` at scale factor 2 is a lower bound on the slope integral, exactly.** Open. -/
theorem stepLoss_iff {δ A : ℝ} {L₀ J : ℕ} [NeZero L₀] : TrackOS.StepLoss 2 δ L₀ A J ↔
    ∀ᶠ β in atTop, ∃ k : ℕ → ℕ, (∑ i ∈ Finset.range ⌊A * β⌋₊, k i) ≤ J ∧
      ∀ n m : ℕ, n + 1 ≤ ⌊A * β⌋₊ → n + m + 1 ≤ ⌊A * β⌋₊ + J →
        δ < defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1 + k n) * L₀) →
          -(defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) -
              defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ (m + k n) * L₀)) ≤
            ∫ s in (0 : ℝ)..1, slope (2 ^ (m + k n) * L₀) (decW UGroup.su2 2 β n) 4 s := by
  unfold TrackOS.StepLoss
  simp only [lossStep_iff]


/-! ## Controls -/

/-- **No seed, no sign.** Decimate the Wilson weight with any powers `ζ n` until strong coupling. If the group has no seed at
`β`, then at some step, box and `s` the slope is negative, while the defect is above `δ`. -/
theorem noSeed_slope_neg {β δ : ℝ} (hβ : 0 ≤ β) (hno : ∀ L, ¬ SeedAt G β L) {f : ℕ → G.carrier → ℝ} {ζ : ℕ → ℝ}
    {M L₀ : ℕ} [NeZero L₀] (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385) (h0 : f 0 = wilsonW G β)
    (hs : ∀ n, f (n + 1) = rstep (haarG G) (ζ n) (f n)) (hM : defectW G (f M) L₀ ≤ 0.0385) :
    ∃ n m, n + m + 1 ≤ M ∧ δ < defectW G (f n) (2 * (2 ^ m * L₀)) ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1, slope (2 ^ m * L₀) (f n) (ζ n) s < 0 := by
  have hp : ∀ n, Continuous (f n) ∧ (∀ x, 0 < f n x) ∧ Cls (f n) := fun n => by
    induction n with
    | zero => rw [h0]; exact ⟨continuous_wilsonW G β, wilsonW_pos G β, cls_wilson G β⟩
    | succ n ih =>
      rw [hs]
      have := rstep_cont_pos (haarG G) ih.1 ih.2.1 (ζ n)
      exact ⟨this.1, this.2, cls_rstep ih.2.2 _⟩
  obtain ⟨n, m, h1, h2⟩ := step_fails_of_noSeed hβ hno hL₀ hδ h0 hM
  rw [hs] at h2
  exact ⟨n, m, h1, (le_max_right _ _).trans_lt h2,
    slope_neg_of_step_fails (hp n).1 (hp n).2.1 (hp n).2.2 ((le_max_left _ _).trans_lt h2)⟩

/-- **ℤ₂ at every `β ≥ 1`**: the sign fails. -/
theorem z2_slope_neg {β δ : ℝ} (hβ : 1 ≤ β) {f : ℕ → TrackE.z2.carrier → ℝ} {ζ : ℕ → ℝ}
    {M L₀ : ℕ} [NeZero L₀] (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385) (h0 : f 0 = wilsonW TrackE.z2 β)
    (hs : ∀ n, f (n + 1) = rstep (haarG TrackE.z2) (ζ n) (f n)) (hM : defectW TrackE.z2 (f M) L₀ ≤ 0.0385) :
    ∃ n m, n + m + 1 ≤ M ∧ δ < defectW TrackE.z2 (f n) (2 * (2 ^ m * L₀)) ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1, slope (2 ^ m * L₀) (f n) (ζ n) s < 0 :=
  noSeed_slope_neg (by linarith) (TrackBF.z2_no_seed hβ) hL₀ hδ h0 hs hM

/-! ## The trace form of the second-order term -/

/-- Variance of `Σ_t O_t` on a circle of `n` slices with transfer matrix `T`. -/
def trVar (T O : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) : ℝ :=
  n * (∑ t ∈ Finset.range n, (O * T ^ t * O * T ^ (n - t)).trace) / (T ^ n).trace -
    (n * (O * T ^ n).trace / (T ^ n).trace) ^ 2

theorem two_pow (q : ℝ) (n : ℕ) : (!![1, 0; 0, q] : Matrix (Fin 2) (Fin 2) ℝ) ^ n = !![1, 0; 0, q ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, Matrix.mul_fin_two]; simp [pow_succ]

theorem two_posDef {q : ℝ} (hq : 0 < q) : (!![1, 0; 0, q] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have : (!![1, 0; 0, q] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, q] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact one_pos
  · exact hq

/-- A two-level system with a transition operator: `2 Var(n) - Var(2n) < 0`, and the mean of `O` is zero. -/
theorem trace_sign_neg : ∃ T O : Matrix (Fin 2) (Fin 2) ℝ, T.PosDef ∧ O.IsSymm ∧
    (∀ n, (O * T ^ n).trace = 0) ∧ 2 * trVar T O 1 - trVar T O 2 < 0 := by
  refine ⟨!![1, 0; 0, 1 / 2], !![0, 1; 1, 0], two_posDef (by norm_num), ?_, fun n => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [two_pow, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; ring
  · simp only [trVar, two_pow, Finset.sum_range_succ, Finset.sum_range_zero, Matrix.mul_fin_two,
      Matrix.trace_fin_two_of]
    norm_num

/-- The same kind of system with a diagonal operator: `2 Var(n) - Var(2n) > 0`. -/
theorem trace_sign_pos : ∃ T O : Matrix (Fin 2) (Fin 2) ℝ, T.PosDef ∧ O.IsSymm ∧
    0 < 2 * trVar T O 1 - trVar T O 2 := by
  refine ⟨!![1, 0; 0, 1 / 4], !![0, 0; 0, 1], two_posDef (by norm_num), ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [trVar, two_pow, Finset.sum_range_succ, Finset.sum_range_zero, Matrix.mul_fin_two,
      Matrix.trace_fin_two_of]
    norm_num

end YangMills.TrackIP

#print axioms YangMills.TrackIP.oneStep_iff
#print axioms YangMills.TrackIP.stepLoss_iff
#print axioms YangMills.TrackIP.slope_lt_of_dip
#print axioms YangMills.TrackIP.z2_slope_neg
#print axioms YangMills.TrackIP.trace_sign_neg
