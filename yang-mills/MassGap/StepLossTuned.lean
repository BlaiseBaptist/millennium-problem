import MassGap.TunedAlong
import YangMills.TrackOS.Loss

/-! # The strong SU(2) goal from the published theorem and one inequality with a bounded loss

Not a proof of the mass gap. `TunedLossAlong` is **open**. It is `TunedStepAlong` where finitely many steps may use
further doublings of the box, at most `J` in total, with `J` independent of the spacing and the period. The box grows by the
factor `2^J` only, so its physical size stays bounded, and no comparison of spacings is needed.

* `tunedLossAlong_of_tunedStepAlong`: the inequality without loss is a special case.
* `seedAlong_of_tunedLossAlong`, `su2_massGapStrong_of_tunedLossAlong`, `su2_massGapStrong_of_tunedLoss_family`. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME TrackTD
open Sanity (SU2)
open TunedAlong

namespace WilsonFamily

/-- **OPEN.** The one inequality with losses. At every large period and infinitely many spacings there are losses `k n` of
total at most `J` such that, along the tuned weights, enlarging the box by `2^(1 + k n)` lowers the defect at least as much as
the tuned step `n` does, unless it is already at most `δ`. -/
def TunedLossAlong (C : WilsonFamily SU2) (k₀ k₁ : ℕ) (M δ : ℝ) (L₀ J : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ k : ℕ → ℕ,
    ∑ i ∈ Finset.range (k₀ + C.scaleSteps k₁ N), k i ≤ J ∧
    ∀ n m : ℕ, n + 1 ≤ k₀ + C.scaleSteps k₁ N →
      n + m + 1 ≤ k₀ + C.scaleSteps k₁ N + ∑ i ∈ Finset.range (k₀ + C.scaleSteps k₁ N), k i →
        defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p n) (2 ^ (m + 1 + k n) * L₀) ≤
          max (defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p (n + 1)) (2 ^ m * L₀)) δ

variable {C : WilsonFamily SU2}

/-- More loss is a weaker statement. -/
theorem tunedLossAlong_mono {k₀ k₁ L₀ J J' : ℕ} {M δ : ℝ} (hJ : J ≤ J')
    (h : C.TunedLossAlong k₀ k₁ M δ L₀ J) : C.TunedLossAlong k₀ k₁ M δ L₀ J' :=
  h.mono fun _ hp => hp.mono fun _ ⟨k, hk, step⟩ => ⟨k, hk.trans hJ, step⟩

/-- The inequality without loss is the case `k = 0`. -/
theorem tunedLossAlong_of_tunedStepAlong {k₀ k₁ L₀ : ℕ} {M δ : ℝ} (J : ℕ)
    (h : C.TunedStepAlong k₀ k₁ M δ L₀) : C.TunedLossAlong k₀ k₁ M δ L₀ J := by
  refine h.mono fun p hp => hp.mono fun N hN => ⟨fun _ => 0, by simp, fun n m _ hnm => ?_⟩
  have h1 := hN n m (by simpa using hnm)
  have e : 2 ^ (m + 1 + 0) * L₀ = 2 * (2 ^ m * L₀) := by ring
  rw [e]
  exact h1

/-- **The seed along the couplings from the one inequality with losses.** Of the published clauses only `β → ∞` is used. -/
theorem seedAlong_of_tunedLossAlong (reg : WilsonRegularity C) {k₀ k₁ L₀ J : ℕ} {M δ : ℝ} (hM : 0 < M)
    (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) (h : C.TunedLossAlong k₀ k₁ M δ L₀ J) : C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine ⟨((2 ^ J * (2 ^ k₀ * 2 ^ (k₁ + 1)) * L₀ : ℕ) : ℝ), h.mono fun p hp =>
    (hp.and_eventually ((reg.tendsto_beta 1).and
      (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨⟨k, hk, step⟩, hβ, hD⟩
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) (by omega)) _
  have he := endWidth_pos L₀
  have hend := orbit_end (G := G5A.UGroup.su2) (T := torusSU2) (β := C.beta N p)
    (w := C.tunedWidth k₀ k₁ M L₀ N p) (N := k₀ + C.scaleSteps k₁ N) (L₀ := L₀) (by omega)
    (width_end hM he ((endWidth_lt_one L₀).le.trans (hβ p)) hm)
  have h1 := den_le_two_pow (C := C) k₁ N
  have h2 := two_pow_le_den (C := C) k₁ (N := N) (by omega)
  set T := k₀ + C.scaleSteps k₁ N with hT
  set S := ∑ i ∈ Finset.range T, k i with hS
  have t := TrackOS.telescope_loss (W := fun n L => defectW G5A.UGroup.su2
    (C.tunedOrbit k₀ k₁ M L₀ N p n) L) (J := S) le_rfl step T 0 (by omega)
  rw [← Finset.range_eq_Ico, ← hS] at t
  have h3 : 2 ^ C.scaleSteps k₁ N ≤ 2 ^ (T + S) * L₀ :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h0 : 0 < 2 ^ (T + S) * L₀ := by positivity
  refine ⟨⟨_, h0⟩, hD.trans (h1.trans h3), (boxTest_SU2_iff C.haar _ ⟨_, h0⟩).2 ?_, ?_⟩
  · have e : defect G5A.UGroup.su2 (C.beta N p) (2 ^ (T + S) * L₀) =
        defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p 0) (2 ^ (T + S) * L₀) :=
      (defectW_wilson _ _ _).symm
    change defect G5A.UGroup.su2 (C.beta N p) (2 ^ (T + S) * L₀) ≤ _
    rw [e]
    exact t.trans (max_le (hend.trans (by norm_num)) hδ)
  · have h4 : 2 ^ (T + S) * L₀ ≤ 2 ^ J * (2 ^ k₀ * 2 ^ (k₁ + 1)) * L₀ * (C.denominator N : ℕ) := calc
      _ = 2 ^ S * (2 ^ k₀ * 2 ^ C.scaleSteps k₁ N) * L₀ := by rw [hT, pow_add, pow_add]; ring
      _ ≤ 2 ^ J * (2 ^ k₀ * (2 ^ (k₁ + 1) * (C.denominator N : ℕ))) * L₀ := by
        gcongr
        norm_num
      _ = _ := by ring
    exact_mod_cast h4

/-- Without a seed along the couplings no bounded loss helps. -/
theorem not_tunedLossAlong_of_noSeed (reg : WilsonRegularity C) (no : ¬ C.SeedAlongCouplings)
    {k₀ k₁ L₀ J : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) :
    ¬ C.TunedLossAlong k₀ k₁ M δ L₀ J := fun h => no (seedAlong_of_tunedLossAlong reg hM hL₀ hδ h)

end WilsonFamily

open WilsonFamily

/-- **The strong SU(2) goal from the published theorem and one open inequality with a bounded loss.** `published` is the
published existence theorem, not verified by us. `step` is **open**; its constants, the loss `J` included, may depend
on the family. -/
theorem su2_massGapStrong_of_tunedLossAlong (published : UpstreamFullExistence)
    (step : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ (k₀ k₁ L₀ J : ℕ) (M δ : ℝ), 0 < M ∧ 2 ≤ L₀ ∧ δ ≤ 0.058 ∧ C.TunedLossAlong k₀ k₁ M δ L₀ J) :
    YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨k₀, k₁, L₀, J, M, δ, hM, hL₀, hδ, h⟩ := step B C hC
    exact seedAlong_of_tunedLossAlong hC.upstream.construction.1 hM hL₀ hδ h

/-- **One family is enough.** `step` is **open**. -/
theorem su2_massGapStrong_of_tunedLoss_family {B : Strong.Maxwell.Reference SU2} {C : WilsonFamily SU2}
    (published : Strong.Realizes B C) {k₀ k₁ L₀ J : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 2 ≤ L₀)
    (hδ : δ ≤ 0.058) (step : C.TunedLossAlong k₀ k₁ M δ L₀ J) : YangMillsMassGapStrongFor SU2 :=
  ⟨B, C, published.withMassGap (published.localDecay_of_seed
    (seedAlong_of_tunedLossAlong published.upstream.construction.1 hM hL₀ hδ step))⟩

end YangMills

#print axioms YangMills.WilsonFamily.tunedLossAlong_of_tunedStepAlong
#print axioms YangMills.WilsonFamily.seedAlong_of_tunedLossAlong
#print axioms YangMills.WilsonFamily.not_tunedLossAlong_of_noSeed
#print axioms YangMills.su2_massGapStrong_of_tunedLossAlong
#print axioms YangMills.su2_massGapStrong_of_tunedLoss_family
