import MassGap.Decimation
import YangMills.Decimation

/-! # The SU(2) goal from one decimation step and a comparison of spacings

Not a proof of the mass gap: every theorem here has two open hypotheses besides the published theorem.

* `OneStep δ L₀ A` (`third_party/ym-decimation`): **open**, infrared. One decimation step of the Wilson
  weight lowers the box value at most as much as one doubling of the box does.
* a comparison between spacings of the construction: **open**, ultraviolet. In
  `su2_massGap_of_oneStep` it has the error `C₀ R^k D^(-α)`; `Transfers` is the weakest form.

The flow of the decimated weight to strong coupling, `sharpFlow`, is proved. Calibration, `TwoSpacing`
and the lattice target T3 are not used. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME
open Sanity (SU2)

namespace WilsonFamily

/-- **Open.** `OneStep` where it is used: at the couplings of the family, and with the numbers of
decimation steps and doublings adding up to `⌊A β⌋`. -/
def OneStepAlong (C : WilsonFamily SU2) (δ : ℝ) (L₀ : ℕ) (A : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ n m : ℕ, n + m + 1 = ⌊A * C.beta M p⌋₊ →
    defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 2 (C.beta M p) n) (2 ^ (m + 1) * L₀) ≤
      max (defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 2 (C.beta M p) (n + 1)) (2 ^ m * L₀)) δ

variable {C : WilsonFamily SU2}

theorem oneStepAlong_of_oneStep (reg : WilsonRegularity C) {δ A : ℝ} {L₀ : ℕ} (hA : 0 ≤ A)
    (h : OneStep δ L₀ A) : C.OneStepAlong δ L₀ A := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  filter_upwards [reg.tendsto_beta b, reg.tendsto_beta 0] with M h1 h2
  refine Eventually.of_forall fun p n m hnm => hb _ (h1 p) n m ?_
  rw [hnm]
  exact Nat.floor_le (mul_nonneg hA (h2 p))

/-- Telescoping along `n + m = N`; `TrackME.telescope` with the hypothesis only where it is used. -/
theorem telescope_eq {W : ℕ → ℕ → ℝ} {δ : ℝ} {L₀ N : ℕ}
    (h : ∀ n m, n + m + 1 = N → W n (2 ^ (m + 1) * L₀) ≤ max (W (n + 1) (2 ^ m * L₀)) δ) :
    ∀ m n, n + m = N → W n (2 ^ m * L₀) ≤ max (W N L₀) δ := by
  intro m
  induction m with
  | zero => rintro n rfl; simp
  | succ m ih =>
    intro n hn
    exact (h n m (by omega)).trans (max_le (ih (n + 1) (by omega)) (le_max_right _ _))

/-- **The decimation boxes pass.** From `OneStepAlong` and the proved flow, for every `A > 4`. -/
theorem decimationBox_passes (reg : WilsonRegularity C) {δ A : ℝ} {L₀ : ℕ} (hA : 4 < A)
    (hδ : δ ≤ 0.058) (h : C.OneStepAlong δ L₀ A) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop,
      defect G5A.UGroup.su2 (C.beta M p) (decimationSide A L₀ (C.beta M p)) ≤ 0.058 := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (TrackSF.sharpFlow hA (show (0 : ℝ) < 0.058 by norm_num) L₀)
  filter_upwards [h, reg.tendsto_beta b] with M h1 h2
  refine h1.mono fun p hp => ?_
  have t := telescope_eq (W := fun n L => defectW G5A.UGroup.su2
    (decW G5A.UGroup.su2 2 (C.beta M p) n) L) hp ⌊A * C.beta M p⌋₊ 0 (by omega)
  have e : defect G5A.UGroup.su2 (C.beta M p) (decimationSide A L₀ (C.beta M p)) =
      defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 2 (C.beta M p) 0)
        (2 ^ ⌊A * C.beta M p⌋₊ * L₀) := (defectW_wilson _ _ _).symm
  rw [e]
  exact t.trans (max_le (hb _ (h2 p)) hδ)

/-- **The seed along the couplings, from `OneStepAlong` and `Transfers`.** Both are open. The range
`σ` of the transfer must exceed `A log 2 / scaleRate - 1`, which is `0.0301` at `A = 4`. -/
theorem seedAlong_of_oneStepAlong (published : Upstream.Realizes C) {δ A σ : ℝ} {L₀ : ℕ}
    (hL₀ : 1 ≤ L₀) (hA : 4 < A) (hδ : δ ≤ 0.058) (hσ : 0 < σ)
    (hAσ : A * Real.log 2 < (1 + σ) * scaleRate) (oneStep : C.OneStepAlong δ L₀ A)
    (transfer : C.Transfers σ) : C.SeedAlongCouplings := by
  have reg := published.construction.1
  obtain ⟨t, h1, h2⟩ := exists_between ((div_lt_iff₀ scaleRate_pos).2 hAσ)
  rw [div_lt_iff₀ scaleRate_pos] at h1
  exact seedAlong_of_lossy reg hσ (τ := t - 1) (by linarith)
    (lossyBoxes_of_decimation published (by linarith) (by rw [add_sub_cancel]; exact h1) hL₀
      (decimationBox_passes reg hA hδ oneStep)) transfer

end WilsonFamily

open WilsonFamily

theorem sigma_pos {A σ : ℝ} (hA : 4 < A) (h : A * Real.log 2 < (1 + σ) * scaleRate) : 0 < σ := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.pi_lt_d4
  have h4 := Real.pi_pos
  have h5 : scaleRate < 2.7 := by unfold scaleRate; nlinarith
  have h6 := scaleRate_pos
  by_contra! hσ
  nlinarith

/-- **The SU(2) goal from one decimation step and a comparison with a fixed small error.** Hypotheses:

* `published`: the published existence theorem, not verified by us;
* `oneStep`: **open**, infrared. For SU(2) at all large couplings;
* `compare`: **open**, ultraviolet. For each published family there is `σ > A log 2 / scaleRate - 1` such
  that, at infinitely many spacings `M`, with `D = denominator M`, the box value at every physical side
  `R ≤ D^σ` grows by at most `0.05` when the spacing is refined. An error `C₀ R^k D^(-α)` with `k σ < α`
  gives this (`PowerCarries.carriesUpTo`), but is too much to ask of every published family; see
  `Referee.md`, A1.

`L₀ = 1` is excluded because `OneStep` is expected to be false there (`Referee.md`, A2). No calibration
of the couplings is assumed. -/
theorem su2_massGap_of_oneStep (published : UpstreamExistence) {δ A : ℝ} {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (hA : 4 < A) (hδ : δ ≤ 0.058) (oneStep : OneStep δ L₀ A)
    (compare : ∀ C : WilsonFamily SU2, Upstream.Realizes C → ∃ σ : ℝ,
      A * Real.log 2 < (1 + σ) * scaleRate ∧ C.CarriesUpTo σ 0.05) :
    YangMillsMassGapFor SU2 := by
  refine su2_massGap published fun C hC => ?_
  obtain ⟨σ, h1, h4⟩ := compare C hC
  have reg := hC.construction.1
  exact seedAlong_of_oneStepAlong hC (by omega) hA hδ (sigma_pos hA h1) h1
    (oneStepAlong_of_oneStep reg (by linarith) oneStep) (h4.transfers reg le_rfl)

/-- **The weakest form.** One published family; `OneStep` only at its couplings; the comparison only as
a transfer of passing boxes. `oneStep` and `transfer` are **open**. Given the rest, `transfer` is
equivalent to the seed, by `seedAlong_iff_transfers`. -/
theorem su2_massGap_of_oneStepAlong {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    {δ A σ : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hA : 4 < A) (hδ : δ ≤ 0.058)
    (hAσ : A * Real.log 2 < (1 + σ) * scaleRate) (oneStep : C.OneStepAlong δ L₀ A)
    (transfer : C.Transfers σ) : YangMillsMassGapFor SU2 :=
  su2_massGap_of_family published
    (seedAlong_of_oneStepAlong published hL₀ hA hδ (sigma_pos hA hAσ) hAσ oneStep transfer)

/-- The older route, for comparison: `TwoSpacing` and calibration in place of `compare`. All of
`oneStep`, `two` and `calibration` are **open**; `calibration` is not in the published theorem. -/
theorem su2_massGap_of_twoSpacing (published : UpstreamExistence) {δ A C₀ α b K : ℝ} {L₀ : ℕ}
    (hL₀ : 1 ≤ L₀) (hA : 4 < A) (hδ : δ ≤ 0.058) (hK : 0 < K)
    (hAα : A * Real.log 2 < (1 + α / 4) * scaleRate) (oneStep : OneStep δ L₀ A)
    (two : TwoSpacing C₀ α b K)
    (calibration : ∀ C : WilsonFamily SU2, Upstream.Realizes C → C.Calibrated twoLoopLength) :
    YangMillsMassGapFor SU2 := by
  refine su2_massGap published fun C hC => ?_
  obtain ⟨t, h1, h2⟩ := exists_between ((div_lt_iff₀ scaleRate_pos).2 hAα)
  rw [div_lt_iff₀ scaleRate_pos] at h1
  have h1' : A * Real.log 2 < (1 + (t - 1)) * scaleRate := by rwa [add_sub_cancel]
  have hσ := sigma_pos hA h1'
  exact seedAlong_of_oneStepAlong hC hL₀ hA hδ hσ h1'
    (oneStepAlong_of_oneStep hC.construction.1 (by linarith) oneStep)
    (transfers_of_twoSpacing hC hK hσ (by linarith) two (calibration C hC))

/-- The numbers for `A = 4.01`: the comparison is needed for `R ≤ D^0.033`, and an error
`C₀ R⁴ D^(-α)` suffices for `α > 0.132`. -/
theorem sigma_admissible : (4.01 : ℝ) * Real.log 2 < (1 + 0.033) * scaleRate := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.log_two_lt_d9
  have h3 : (2.6915 : ℝ) < scaleRate := by unfold scaleRate; nlinarith
  nlinarith

end YangMills

#print axioms YangMills.WilsonFamily.decimationBox_passes
#print axioms YangMills.su2_massGap_of_oneStep
#print axioms YangMills.su2_massGap_of_oneStepAlong
#print axioms YangMills.su2_massGap_of_twoSpacing
#print axioms YangMills.sigma_admissible
