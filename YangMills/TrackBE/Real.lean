import YangMills.TrackBE.Linear
import YangMills.TrackF.Comparison

/-!
# Track BE: what the hierarchical rate would give for the real theory

* `inv_step`: the one-step inequality for `1/κ`.
* `LinearComparison b`: Track F's comparison for SU(2) at one step count `n ≤ A β + B` beyond the
  hierarchical threshold. **Unproved.** `seed_exp_of_comparison`: it gives the SU(2) seed at a scale
  at most `C e^{cβ}`. This is weaker than T3, whose exponent is `3π²/11`.
* `uv_of_potential`: the inequality the real theory would need, in the form of Track BH's `UV`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B Filter

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

/-- `1/κ_new ≥ 1/κ + 3/(κ (120 + 80 b² κ))`; for large `κ` the gain is about `3/(80 b² κ²)`. -/
theorem inv_step (b : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    1 / κ + 3 / (κ * (120 + 80 * (b : ℝ) ^ 2 * κ)) ≤ 1 / next b κ := by
  have hD : (0 : ℝ) < 120 + 80 * (b : ℝ) ^ 2 * κ := by positivity
  have hn := next_pos b hκ
  rw [le_div_iff₀ hn]
  have e : (1 / κ + 3 / (κ * (120 + 80 * (b : ℝ) ^ 2 * κ))) * next b κ =
      1 - (3 / (120 + 80 * (b : ℝ) ^ 2 * κ)) ^ 2 := by unfold next; field_simp; ring
  rw [e]
  linarith [sq_nonneg (3 / (120 + 80 * (b : ℝ) ^ 2 * κ))]

/-- Plaquettes entering the defect on the torus of size 256. -/
def vol : ℝ := 2 * nP ![256, 2 * 256, 2 * 256, 2 * 256] + nP ![2 * 256, 2 * 256, 2 * 256, 2 * 256]

theorem vol_nonneg : 0 ≤ vol := by
  unfold vol; have := nP_nonneg ![256, 2 * 256, 2 * 256, 2 * 256]
  have := nP_nonneg ![2 * 256, 2 * 256, 2 * 256, 2 * 256]; linarith

/-- The precision at which the decimated defect is at most `0.008`. -/
def prec : ℝ := 0.008 / (vol + 1)

theorem prec_pos : 0 < prec := by have := vol_nonneg; unfold prec; positivity

theorem defectW_le {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (h : ∀ x, |Real.log (f x)| ≤ prec) : defectW UGroup.su2 f 256 ≤ 0.008 := by
  have hp := prec_pos
  have h1 := abs_le.1 (abs_log_ZW_le hf hf0 hp.le h 1 ![256, 2 * 256, 2 * 256, 2 * 256])
  have h2 := abs_le.1 (abs_log_ZW_le hf hf0 hp.le h 1 ![2 * 256, 2 * 256, 2 * 256, 2 * 256])
  have h3 : vol * prec ≤ 0.008 := by
    have := vol_nonneg
    unfold prec; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  unfold vol at h3
  unfold defectW E8.seed0
  linarith [h1.2, h2.1]

/-- The step count beyond which the decimated SU(2) defect is at most `0.008`. -/
def threshold (b : ℕ) (β : ℝ) : ℝ :=
  (40 + 80 / 3 * (b : ℝ) ^ 2) * β + 80 / 3 * (b : ℝ) ^ 2 + 40 * Real.log (Real.pi ^ 2 / prec)

/-- **UNPROVED INPUT.** Track F's comparison for SU(2) at some step between the threshold and
`A β + B`. -/
def LinearComparison (b : ℕ) (A B : ℝ) : Prop :=
  ∀ β, 0 ≤ β → ∃ n : ℕ, 1 ≤ n ∧ threshold b β ≤ n ∧ (n : ℝ) ≤ A * β + B ∧
    defect UGroup.su2 β (b ^ n * 256) ≤ defectW UGroup.su2 (decW UGroup.su2 b β n) 256 + 1 / 20

/-- **The rate-restricted comparison gives T2 with a scale exponential in `β`.** -/
theorem seed_exp_of_comparison {b : ℕ} (hb : 2 ≤ b) {A B : ℝ} (h : LinearComparison b A B) :
    ∀ β, 0 ≤ β → ∃ L : ℕ, SeedAt UGroup.su2 β L ∧
      (L : ℝ) ≤ 256 * Real.exp (B * Real.log b) * Real.exp (A * Real.log b * β) := by
  intro β hβ
  obtain ⟨n, hn1, hn2, hn3, hle⟩ := h β hβ
  have hc := decW_cont_pos UGroup.su2 b β n
  have h1 := defectW_le hc.1 hc.2 fun u => su2_linear_steps hβ hb le_rfl prec_pos hn1 hn2 u
  refine ⟨b ^ n * 256, ⟨Nat.le_mul_of_pos_left _ (pow_pos (by omega) n), ?_⟩, ?_⟩
  · refine hle.trans ?_; norm_num at h1 ⊢; linarith
  · have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hl : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    push_cast
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hn3 hl]

/-- **What the real theory needs, for Track BH.** `V β L` plays the part of `pot`: it starts at most
at `log₂ (twoLoopLength β) + C`, and while the defect exceeds `U` it is nonnegative and one doubling
lowers it by at least `1`. All three are hypotheses, unproved. The conclusion is `TrackBH.UV U K β₀`
written out, with `K = 2 L₀ 2^C`. Abstractly `V` may be the number of doublings still to go, so the
content lies in finding a `V` for which `hstep` can be proved. -/
theorem uv_of_potential {U C β₀ : ℝ} {L₀ : ℕ} (hL : 2 ≤ L₀) (V : ℝ → ℕ → ℝ)
    (hstart : ∀ β, β₀ ≤ β → V β L₀ ≤ Real.logb 2 (twoLoopLength β) + C)
    (hnonneg : ∀ β, β₀ ≤ β → ∀ L, L₀ ≤ L → U < defect UGroup.su2 β L → 0 ≤ V β L)
    (hstep : ∀ β, β₀ ≤ β → ∀ L, L₀ ≤ L → U < defect UGroup.su2 β L → V β (2 * L) ≤ V β L - 1)
    (hpos : ∀ β, β₀ ≤ β → 0 < twoLoopLength β)
    (hbig : ∀ β, β₀ ≤ β → 0 ≤ Real.logb 2 (twoLoopLength β) + C) :
    ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ defect UGroup.su2 β L ≤ U ∧
      (L : ℝ) ≤ (2 * L₀ * (2 : ℝ) ^ C) * twoLoopLength β := by
  intro β hβ
  have hge : ∀ k : ℕ, L₀ ≤ 2 ^ k * L₀ := fun k => Nat.le_mul_of_pos_left _ (by positivity)
  set X := Real.logb 2 (twoLoopLength β) + C with hX
  have ex : ∃ k ≤ ⌊X⌋₊ + 1, defect UGroup.su2 β (2 ^ k * L₀) ≤ U := by
    by_contra! hc
    have hv : ∀ k ≤ ⌊X⌋₊ + 1, V β (2 ^ k * L₀) ≤ X - k := by
      intro k
      induction k with
      | zero => intro _; simpa using hstart β hβ
      | succ k ih =>
        intro hk
        have := hstep β hβ _ (hge k) (hc k (by omega))
        rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
        have := ih (by omega)
        push_cast; linarith
    have h1 := hv _ le_rfl
    have h2 := hnonneg β hβ _ (hge _) (hc _ le_rfl)
    have h3 := Nat.lt_floor_add_one X
    push_cast at h1; linarith
  obtain ⟨k, hk, hd⟩ := ex
  refine ⟨_, hL.trans (hge k), hd, ?_⟩
  have h2 : (2 : ℝ) ^ k ≤ 2 * ((2 : ℝ) ^ C * twoLoopLength β) := by
    have h3 : (k : ℝ) ≤ X + 1 := by
      have : (k : ℝ) ≤ ⌊X⌋₊ + 1 := by exact_mod_cast hk
      linarith [Nat.floor_le (hbig β hβ)]
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (X + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
      _ = _ := by
        rw [Real.rpow_add (by norm_num), hX, Real.rpow_add (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (hpos β hβ), Real.rpow_one]; ring
  push_cast
  calc (2 : ℝ) ^ k * L₀ ≤ 2 * ((2 : ℝ) ^ C * twoLoopLength β) * L₀ :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    _ = _ := by ring

end YangMills.TrackBE

#print axioms YangMills.TrackBE.inv_step
#print axioms YangMills.TrackBE.seed_exp_of_comparison
#print axioms YangMills.TrackBE.uv_of_potential
