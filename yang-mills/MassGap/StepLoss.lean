import MassGap.DecimationStrong
import YangMills.TrackOS.Loss
import YangMills.TrackLB.Margin

/-! # The strong SU(2) goal from a decimation step that may lose further factors, at any scale factor

Not a proof of the mass gap. Every theorem about the goal has two open hypotheses besides the published theorem:

* infrared: `StepLoss b δ L₀ A J` (`third_party/ym-decimation`, Track OS), or `StepLossAlong`, which is weaker. One
  decimation step with scale factor `b` lowers the box value at most as much as enlarging the box by `b` does, and
  finitely many steps may use further factors `b`;
* ultraviolet: `CarriesUpTo σ 0.05`, or `Transfers σ`, which is weaker, for one `σ` with
  `A log b < (1 + σ) scaleRate`.

Such an `A > 1 / c0 b` exists exactly when `σ > sigmaMin b` (`TrackLB.exists_rate_iff`): `0.0301` at `b = 2`, `0.3775` at
`b = 3`, above `1/2` for `b ≥ 4`.

* `StepLossAlong C b δ L₀ A η`: the losses may grow like `η β`. The box pays for them: `A + η` replaces `A`.
* `lossyBoxes_of_stepLossAlong`, `seedAlong_of_stepLossAlong`: passing boxes, and the seed.
* `su2_massGapStrong_of_stepLoss`: the analogue of `su2_massGapStrong_of_oneStep`. The loss `J` does not enter `σ`.
* `su2_massGapStrong_of_stepLossAlong`, `su2_massGapStrong_of_stepLoss_family`: the weaker forms.
* `su2_massGapStrong_of_stepLoss_two`, `_three`: the numbers for `b = 2` and `b = 3`. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME TrackOS TrackLB
open Sanity (SU2)

namespace WilsonFamily

/-- **OPEN.** The step inequality with losses at the couplings of the family. The losses `k n` may depend on the
spacing `M` and the period `p`, and their sum may grow like `η β`. Only boxes up to the final one are used. -/
def StepLossAlong (C : WilsonFamily SU2) (b : ℕ) (δ : ℝ) (L₀ : ℕ) (A η : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∃ k : ℕ → ℕ,
    ((∑ i ∈ Finset.range ⌊A * C.beta M p⌋₊, k i : ℕ) : ℝ) ≤ η * C.beta M p ∧
    ∀ n m : ℕ, n + 1 ≤ ⌊A * C.beta M p⌋₊ →
      n + m + 1 ≤ ⌊A * C.beta M p⌋₊ + ∑ i ∈ Finset.range ⌊A * C.beta M p⌋₊, k i →
        defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 b (C.beta M p) n) (b ^ (m + 1 + k n) * L₀) ≤
          max (defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 b (C.beta M p) (n + 1)) (b ^ m * L₀)) δ

variable {C : WilsonFamily SU2}

/-- A bounded loss is below `η β` for every `η > 0`. -/
theorem stepLossAlong_of_stepLoss (reg : WilsonRegularity C) {b L₀ J : ℕ} {δ A η : ℝ} (hη : 0 < η)
    (h : StepLoss b δ L₀ A J) : C.StepLossAlong b δ L₀ A η := by
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 h
  filter_upwards [reg.tendsto_beta β₀, reg.tendsto_beta (J / η)] with M h1 h2
  refine Eventually.of_forall fun p => ?_
  obtain ⟨k, hk, step⟩ := hβ₀ _ (h1 p)
  refine ⟨k, ?_, fun n m hn hnm => step n m hn (hnm.trans (Nat.add_le_add_left hk _))⟩
  have h3 := (div_le_iff₀ hη).1 (h2 p)
  have h4 : ((∑ i ∈ Finset.range ⌊A * C.beta M p⌋₊, k i : ℕ) : ℝ) ≤ J := by exact_mod_cast hk
  linarith

/-- **The decimation boxes pass, and their physical side is at most `D^τ`**, `D = denominator M`. The flow to strong
coupling is proved, for every `A > 1 / c0 b`. -/
theorem lossyBoxes_of_stepLossAlong (published : Upstream.Realizes C) {b L₀ : ℕ} {δ A η τ : ℝ}
    (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (hA : 1 / TrackSF.c0 b < A) (hδ : δ ≤ 0.058) (hη : 0 ≤ η)
    (hτ : (A + η) * Real.log b < (1 + τ) * scaleRate) (h : C.StepLossAlong b δ L₀ A η) :
    C.LossyBoxes τ := by
  haveI := C.probability
  haveI := C.invariantHaar
  have reg := published.construction.1
  have hcb := TrackSF.c0_pos hb
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hl := log_pos_of_two_le hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hend : Terminal b 0.058 L₀ fun β => ⌊A * β⌋₊ :=
    terminal_of_rate hb hA hcb (TrackSF.h0_pos b).le (by norm_num)
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 hend
  obtain ⟨u, h1, h3⟩ := exists_between ((div_lt_iff₀ scaleRate_pos).2 hτ)
  rw [div_lt_iff₀ scaleRate_pos] at h1
  filter_upwards [h, exp_beta_le published (mul_pos (by linarith) hl) h1, reg.tendsto_beta β₀,
    reg.tendsto_beta (8 / A), C.tendsto_den.eventually (eventually_mul_rpow_le L₀ h3)]
    with M a1 a2 a3 a4 a5
  refine a1.mono fun p hp => ?_
  obtain ⟨k, hk, step⟩ := hp
  have hβ : 0 ≤ C.beta M p := le_trans (by positivity) (a4 p)
  have h8 : 8 ≤ ⌊A * C.beta M p⌋₊ := Nat.le_floor (by
    have := (div_le_iff₀ hA0).1 (a4 p); push_cast; linarith)
  have hfl : (⌊A * C.beta M p⌋₊ : ℝ) ≤ A * C.beta M p := Nat.floor_le (by positivity)
  have hlast := hβ₀ _ (a3 p)
  simp only at hlast
  set N := ⌊A * C.beta M p⌋₊
  set S := ∑ i ∈ Finset.range N, k i with hS
  have t := telescope_loss (W := fun n L => defectW G5A.UGroup.su2
    (decW G5A.UGroup.su2 b (C.beta M p) n) L) (J := S) le_rfl step N 0 (by omega)
  rw [← Finset.range_eq_Ico, ← hS] at t
  have h256 : 256 ≤ b ^ (N + S) * L₀ := calc
    256 = 2 ^ 8 := by norm_num
    _ ≤ b ^ 8 := Nat.pow_le_pow_left hb 8
    _ ≤ b ^ (N + S) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hL₀
  have h0 : 0 < b ^ (N + S) * L₀ := by omega
  refine ⟨⟨_, h0⟩, h256, (boxTest_SU2_iff C.haar _ ⟨_, h0⟩).2 ?_, ?_⟩
  · have e : defect G5A.UGroup.su2 (C.beta M p) (b ^ (N + S) * L₀) =
        defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 b (C.beta M p) 0) (b ^ (N + S) * L₀) :=
      (defectW_wilson _ _ _).symm
    change defect G5A.UGroup.su2 (C.beta M p) (b ^ (N + S) * L₀) ≤ _
    rw [e]
    exact t.trans (max_le hlast hδ)
  · change ((b ^ (N + S) * L₀ : ℕ) : ℝ) ≤ _
    have e : ((b ^ (N + S) * L₀ : ℕ) : ℝ) = L₀ * Real.exp (((N + S : ℕ) : ℝ) * Real.log b) := by
      rw [Real.exp_nat_mul, Real.exp_log hb0]; push_cast; ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
      ((mul_le_mul_of_nonneg_left (a2 p) (Nat.cast_nonneg _)).trans a5)
    push_cast at hk ⊢
    nlinarith

theorem sigma_pos_of_rate {b : ℕ} (hb : 2 ≤ b) {A η σ : ℝ} (hA : 1 / TrackSF.c0 b < A) (hη : 0 ≤ η)
    (h : (A + η) * Real.log b < (1 + σ) * scaleRate) : 0 < σ := by
  have h1 : scaleRate < A * Real.log b := rate_lt hb hA
  have h2 := mul_nonneg hη (log_pos_of_two_le hb).le
  have h3 := scaleRate_pos
  by_contra! hσ
  nlinarith

/-- **The seed along the couplings from the step with losses and `Transfers`.** Both are open. -/
theorem seedAlong_of_stepLossAlong (published : Upstream.Realizes C) {b L₀ : ℕ} {δ A η σ : ℝ}
    (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (hA : 1 / TrackSF.c0 b < A) (hδ : δ ≤ 0.058) (hη : 0 ≤ η)
    (hσ : (A + η) * Real.log b < (1 + σ) * scaleRate) (step : C.StepLossAlong b δ L₀ A η)
    (transfer : C.Transfers σ) : C.SeedAlongCouplings := by
  obtain ⟨t, h1, h2⟩ := exists_between ((div_lt_iff₀ scaleRate_pos).2 hσ)
  rw [div_lt_iff₀ scaleRate_pos] at h1
  exact seedAlong_of_lossy published.construction.1 (sigma_pos_of_rate hb hA hη hσ) (τ := t - 1)
    (by linarith) (lossyBoxes_of_stepLossAlong published hb hL₀ hA hδ hη
      (by rw [add_sub_cancel]; exact h1) step) transfer

/-- With a bounded loss the condition on `σ` is the one without loss. -/
theorem seedAlong_of_stepLoss (published : Upstream.Realizes C) {b L₀ J : ℕ} {δ A σ : ℝ}
    (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (hA : 1 / TrackSF.c0 b < A) (hδ : δ ≤ 0.058)
    (hσ : A * Real.log b < (1 + σ) * scaleRate) (step : StepLoss b δ L₀ A J)
    (transfer : C.Transfers σ) : C.SeedAlongCouplings := by
  have hl := log_pos_of_two_le hb
  obtain ⟨A', h1, h2⟩ := exists_between ((lt_div_iff₀ hl).2 hσ)
  rw [lt_div_iff₀ hl] at h2
  exact seedAlong_of_stepLossAlong published hb hL₀ hA hδ (η := A' - A) (by linarith)
    (by rw [add_sub_cancel]; exact h2)
    (stepLossAlong_of_stepLoss published.construction.1 (by linarith) step) transfer

end WilsonFamily

open WilsonFamily

/-- **The strong SU(2) goal from the step with a bounded total loss, at any scale factor `b ≥ 2`.** Hypotheses:

* `published`: the full published existence theorem, not verified by us;
* `step`: **open**, infrared;
* `compare`: **open**, ultraviolet. For each published family there is a `σ` with `A log b < (1 + σ) scaleRate` for which
  the box value at every physical side `R ≤ D^σ` grows by at most `0.05` under refinement.

`J` is any number and does not enter `σ`. `L₀ = 1` is excluded because the inequality is expected to fail there. -/
theorem su2_massGapStrong_of_stepLoss (published : UpstreamFullExistence) {b L₀ J : ℕ} {δ A : ℝ}
    (hb : 2 ≤ b) (hL₀ : 2 ≤ L₀) (hA : 1 / TrackSF.c0 b < A) (hδ : δ ≤ 0.058)
    (step : StepLoss b δ L₀ A J)
    (compare : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ σ : ℝ, A * Real.log b < (1 + σ) * scaleRate ∧ C.CarriesUpTo σ 0.05) :
    YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong published fun B C hBC => by
    obtain ⟨σ, h1, h2⟩ := compare B C hBC
    exact seedAlong_of_stepLoss hBC.upstream hb (by omega) hA hδ h1 step
      (h2.transfers hBC.upstream.construction.1 le_rfl)

/-- **The weaker form.** All constants may depend on the family, the losses may grow like `η β`, and the comparison is
asked only as a transfer of passing boxes. Both parts of `inputs` are **open**. -/
theorem su2_massGapStrong_of_stepLossAlong (published : UpstreamFullExistence)
    (inputs : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ (b L₀ : ℕ) (δ A η σ : ℝ), 2 ≤ b ∧ 1 ≤ L₀ ∧ 1 / TrackSF.c0 b < A ∧ δ ≤ 0.058 ∧ 0 ≤ η ∧
        (A + η) * Real.log b < (1 + σ) * scaleRate ∧ C.StepLossAlong b δ L₀ A η ∧ C.Transfers σ) :
    YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong published fun B C hBC => by
    obtain ⟨b, L₀, δ, A, η, σ, hb, hL₀, hA, hδ, hη, hσ, step, transfer⟩ := inputs B C hBC
    exact seedAlong_of_stepLossAlong hBC.upstream hb hL₀ hA hδ hη hσ step transfer

/-- **One family is enough.** `step` and `transfer` are **open**. -/
theorem su2_massGapStrong_of_stepLoss_family {B : Strong.Maxwell.Reference SU2} {C : WilsonFamily SU2}
    (published : Strong.Realizes B C) {b L₀ : ℕ} {δ A η σ : ℝ} (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀)
    (hA : 1 / TrackSF.c0 b < A) (hδ : δ ≤ 0.058) (hη : 0 ≤ η)
    (hσ : (A + η) * Real.log b < (1 + σ) * scaleRate) (step : C.StepLossAlong b δ L₀ A η)
    (transfer : C.Transfers σ) : YangMillsMassGapStrongFor SU2 :=
  ⟨B, C, published.withMassGap (published.localDecay_of_seed
    (seedAlong_of_stepLossAlong published.upstream hb hL₀ hA hδ hη hσ step transfer))⟩

/-- `b = 2`, `A = 4.01`: the comparison is needed for `R ≤ D^0.033`. `step` and `compare` are **open**. -/
theorem su2_massGapStrong_of_stepLoss_two (published : UpstreamFullExistence) {L₀ J : ℕ} {δ : ℝ}
    (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) (step : StepLoss 2 δ L₀ 4.01 J)
    (compare : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      C.CarriesUpTo 0.033 0.05) : YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong_of_stepLoss published le_rfl hL₀ rate_two.1 hδ step
    fun B C h => ⟨0.033, by exact_mod_cast rate_two.2, compare B C h⟩

/-- `b = 3`, `A = 3.38`: the comparison is needed for `R ≤ D^0.38`. `step` and `compare` are **open**. -/
theorem su2_massGapStrong_of_stepLoss_three (published : UpstreamFullExistence) {L₀ J : ℕ} {δ : ℝ}
    (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) (step : StepLoss 3 δ L₀ 3.38 J)
    (compare : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      C.CarriesUpTo 0.38 0.05) : YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong_of_stepLoss published (by norm_num) hL₀ rate_three.1 hδ step
    fun B C h => ⟨0.38, by exact_mod_cast rate_three.2, compare B C h⟩

end YangMills

#print axioms YangMills.WilsonFamily.lossyBoxes_of_stepLossAlong
#print axioms YangMills.su2_massGapStrong_of_stepLoss
#print axioms YangMills.su2_massGapStrong_of_stepLossAlong
#print axioms YangMills.su2_massGapStrong_of_stepLoss_family
#print axioms YangMills.su2_massGapStrong_of_stepLoss_two
#print axioms YangMills.su2_massGapStrong_of_stepLoss_three
