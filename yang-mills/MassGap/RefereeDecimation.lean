import MassGap.DecimationSU2
import MassGap.GoalStrongSanity

/-! # Referee: what `OneStep` and `compare` contain, and where they are expected to fail

Facts used in `Referee.md`. Nothing here proves or refutes the mass gap. Hypotheses that are only
supported by a paper or numerical argument are named as such in the statements that use them.

* `oneStep_double`: `L₀ = 1` is the strongest case of `OneStep`.
* `not_oneStep_one`: `OneStep δ 1 A` is false for every `δ` and `A > 0`, given two facts about the
  boxes `2` and `1` at large `β` (`big`, `excess`). See `Referee.md` for the evidence for `excess`.
* `seedAt_of_oneStep`: `OneStep` alone gives a passing box at every large `β`.
* `not_powerCarries_of_slow`: `PowerCarries` fails for a family whose value at physical side `1`
  approaches its limit from below no faster than `c / log D`.
* `slow_couplings_pass`: the published clauses on the couplings allow such a slow approach. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter Topology TrackF TrackME
open Sanity (SU2)

namespace Referee

/-- `OneStep` at `L₀` gives it at `2 L₀`, for any smaller rate. -/
theorem oneStep_double {δ A A' : ℝ} {L₀ : ℕ} (hA : A' < A) (h : OneStep δ L₀ A) :
    OneStep δ (2 * L₀) A' := by
  filter_upwards [h, eventually_ge_atTop (1 / (A - A'))] with β h1 h2 n m hnm
  have h3 : 1 ≤ β * (A - A') := (div_le_iff₀ (sub_pos.2 hA)).1 h2
  have h4 := h1 n (m + 1) (by push_cast at hnm ⊢; nlinarith)
  rwa [show 2 ^ (m + 1 + 1) * L₀ = 2 ^ (m + 1) * (2 * L₀) by ring,
    show 2 ^ (m + 1) * L₀ = 2 ^ m * (2 * L₀) by ring] at h4

/-- `OneStep` at `n = m = 0`, `L₀ = 1` compares box `2` at `β` with box `1` after one step. If the
former is larger by a fixed `c > 0` and tends to infinity, `OneStep δ 1 A` is false.
`big` is `TrackE/SU2.lean:129` of the lattice project. `excess` is **not proved**. -/
theorem not_oneStep_one {δ A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (big : Tendsto (fun β => defect G5A.UGroup.su2 β 2) atTop atTop)
    (excess : ∀ᶠ β in atTop, defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 2 β 1) 1 + c ≤
      defect G5A.UGroup.su2 β 2) : ¬ OneStep δ 1 A := by
  intro h
  obtain ⟨β, h1, h2, h3, h4⟩ := (h.and (excess.and ((big.eventually_gt_atTop δ).and
    (eventually_ge_atTop (1 / A))))).exists
  have h5 := h1 0 0 (by
    rw [div_le_iff₀ hA] at h4
    push_cast; linarith)
  have e : defectW G5A.UGroup.su2 (decW G5A.UGroup.su2 2 β 0) (2 ^ (0 + 1) * 1) =
      defect G5A.UGroup.su2 β 2 := defectW_wilson _ _ _
  rw [e] at h5
  norm_num at h5
  rcases h5 with h5 | h5 <;> linarith

/-- **`OneStep` alone contains the lattice problem at weak coupling:** a passing box at every large
`β`, of side at most `2^⌊A β⌋ L₀`. No comparison of spacings is used. -/
theorem seedAt_of_oneStep {δ A : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hA : 4 < A) (hδ : δ ≤ 0.058)
    (h : OneStep δ L₀ A) : ∀ᶠ β : ℝ in atTop, SeedAt G5A.UGroup.su2 β (2 ^ ⌊A * β⌋₊ * L₀) := by
  filter_upwards [defect_le_of_oneStep (by linarith) h
    (TrackSF.sharpFlow hA (show (0 : ℝ) < 0.058 by norm_num) L₀), eventually_ge_atTop 2] with β h1 h2
  refine ⟨?_, h1.trans (max_le le_rfl hδ)⟩
  have h8 : 8 ≤ ⌊A * β⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  exact (Nat.pow_le_pow_right (n := 2) (by norm_num) h8).trans (Nat.le_mul_of_pos_right _ hL₀)

/-- **`PowerCarries` forces a power rate at a fixed size.** If at physical side `1` the value at
spacing `M` stays below the values at finer spacings by at least `c / log D`, then `PowerCarries` fails
for every `σ ≥ 0`, `α > 0`, `k` and `C₀`. `slow` is a hypothesis on the family. -/
theorem not_powerCarries_of_slow {g : GaugeGroup} {C : WilsonFamily g} {c : ℝ} (hc : 0 < c)
    (slow : ∀ᶠ M : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      C.cubeValue 1 M p + c / Real.log (C.spacingInv M) ≤ C.cubeValue 1 N p)
    {σ k α C₀ : ℝ} (hσ : 0 ≤ σ) (hα : 0 < α) : ¬ C.PowerCarries σ k α C₀ := by
  intro h
  have small := C.tendsto_den.eventually ((isLittleO_log_rpow_atTop hα).bound
    (show 0 < c / (2 * (|C₀| + 1)) by positivity))
  obtain ⟨M, hM, h1, h2, h3⟩ := (h.and_eventually (slow.and (small.and
    (C.tendsto_den.eventually_gt_atTop 1)))).exists
  have hD := C.spacingInv_pos M
  have hlog : 0 < Real.log (C.spacingInv M) := Real.log_pos h3
  have carry := hM 1 (by simpa using Real.one_le_rpow h3.le hσ)
  obtain ⟨p, h4, h5⟩ := (h1.and_eventually carry).exists
  obtain ⟨N, h6, h7⟩ := (h5.and_eventually h4).exists
  have hp : 0 < C.spacingInv M ^ α := Real.rpow_pos_of_pos hD _
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hp.le] at h2
  have h8 : c / Real.log (C.spacingInv M) ≤ C₀ * (C.spacingInv M ^ α)⁻¹ := by
    simp only [PNat.one_coe, Nat.cast_one, Real.one_rpow, mul_one, Real.rpow_neg hD.le] at h6
    linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hlog hp] at h8
  have h9 : C₀ * Real.log (C.spacingInv M) ≤ (|C₀| + 1) * (c / (2 * (|C₀| + 1)) * C.spacingInv M ^ α) :=
    mul_le_mul (by linarith [le_abs_self C₀]) h2 hlog.le (by positivity)
  have e : (|C₀| + 1) * (c / (2 * (|C₀| + 1)) * C.spacingInv M ^ α) = c * C.spacingInv M ^ α / 2 := by
    field_simp
  rw [e] at h9
  nlinarith [mul_pos hc hp]

/-- **The published clauses on the couplings allow a slow approach.** Couplings that stay below the
line `2ρ + s log D` by exactly `ρ / (1 + log D)` satisfy `Trajectory` and `LatticeData`. The continuum
limit at these couplings is not claimed, as in `Strong.drift_passes`. -/
theorem slow_couplings_pass {g : GaugeGroup} {C : WilsonFamily g} {B : Upstream.ColorFrame g}
    (tr : Upstream.Trajectory B C) (D : Upstream.LatticeData B C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : ℕ → ℕ → ℝ, (∀ N p, b N p = 2 * ρ + 2 * Upstream.oneLoop B * Real.log (C.spacingInv N) -
        ρ / (1 + Real.log (C.spacingInv N))) ∧
      Upstream.Trajectory B { C with beta := b } ∧
      Nonempty (Upstream.LatticeData B { C with beta := b }) := by
  have hX (N : ℕ) : 0 ≤ Real.log (C.spacingInv N) :=
    Real.log_nonneg (by unfold WilsonFamily.spacingInv; exact_mod_cast (C.denominator N).pos)
  obtain ⟨b, h1, h2, h3⟩ := Strong.drift_passes tr D hρ
    (fun N _ => ρ - ρ / (1 + Real.log (C.spacingInv N)))
    (fun p => by simp [WilsonFamily.spacingInv, tr.denominatorZero])
    (fun N p => ⟨sub_nonneg.2 (div_le_self hρ.le (by linarith [hX N])),
      sub_le_self _ (div_nonneg hρ.le (by linarith [hX N]))⟩)
  refine ⟨b, fun N p => ?_, h2, h3⟩
  rw [h1]
  unfold WilsonFamily.spacingInv
  ring

end Referee
end YangMills

#print axioms YangMills.Referee.oneStep_double
#print axioms YangMills.Referee.not_oneStep_one
#print axioms YangMills.Referee.seedAt_of_oneStep
#print axioms YangMills.Referee.not_powerCarries_of_slow
#print axioms YangMills.Referee.slow_couplings_pass
