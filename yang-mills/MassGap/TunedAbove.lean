import MassGap.TunedAlong

/-! # The tuned flow along the published couplings may stop at a fixed width

Not a proof of the mass gap. `TunedStepAlongAbove` is **open**.

Same couplings, schedule and weights as `TunedAlong.lean`. The one-step inequality is now asked only as long as the
weight is wider than `w`. It then rests on `NarrowGap w L₁`: weights of width at most `w` pass on the box `L₁`.
`NarrowGap (1/50) L₁` is a theorem for every `L₁ ≥ 1024` in the lattice project
(`YangMills.TrackES.narrow_defect`, branch `yang-mills-lean`, `YangMills/TrackES/Narrow.lean`). That proof is not copied here,
so here it is a hypothesis.

* `seedAlong_of_above`, `su2_massGapStrong_of_above`: the seed and the SU(2) goal.
* `above_of_tunedStepAlong`: `TunedStepAlong` at the box `L₁` implies the new inequality, same constants.

This is strong coupling only. It says nothing about the crossover. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME TrackTD TunedAlong
open Sanity (SU2)

/-- Every SU(2) weight of width at most `w` passes on the box `L₁`. Proved in the lattice project for `w = 1/50`, `L₁ ≥ 1024`. -/
def NarrowGap (w : ℝ) (L₁ : ℕ) : Prop :=
  ∀ f : G5A.UGroup.su2.carrier → ℝ, Continuous f → (∀ x, 0 < f x) → Curv torusSU2 f w →
    defectW G5A.UGroup.su2 f L₁ ≤ 0.0385

namespace WilsonFamily
variable (C : WilsonFamily SU2)

/-- The first step at which the tuned weight has width at most `w`. -/
def tunedStop (k₀ k₁ : ℕ) (M w : ℝ) (L₁ N p : ℕ) : ℕ :=
  sInf {n | Curv torusSU2 (C.tunedOrbit k₀ k₁ M L₁ N p n) w}

/-- **OPEN.** `TunedStepAlong`, only for the steps before `tunedStop`. -/
def TunedStepAlongAbove (k₀ k₁ : ℕ) (M δ w : ℝ) (L₁ : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ n m : ℕ, n + m + 1 ≤ C.tunedStop k₀ k₁ M w L₁ N p →
    StepAt G5A.UGroup.su2 torusSU2 δ (C.tunedOrbit k₀ k₁ M L₁ N p n)
      (C.tunedWidth k₀ k₁ M L₁ N p (n + 1)) (2 ^ m * L₁)

variable {C}

/-- The inequality is asked only for weights wider than `w`. -/
theorem wide_of_lt_tunedStop {k₀ k₁ L₁ N p n : ℕ} {M w : ℝ} (h : n < C.tunedStop k₀ k₁ M w L₁ N p) :
    ¬ Curv torusSU2 (C.tunedOrbit k₀ k₁ M L₁ N p n) w := fun hc => Nat.notMem_of_lt_sInf h hc

/-- The flow has reached width `w` by the end of the schedule. -/
theorem total_mem {k₀ k₁ L₁ N p : ℕ} {M w : ℝ} (hM : 0 < M) (hw : endWidth L₁ ≤ w) (hβ : 1 ≤ C.beta N p)
    (hD : 1 < (C.denominator N : ℕ)) :
    k₀ + C.scaleSteps k₁ N ∈ {n | Curv torusSU2 (C.tunedOrbit k₀ k₁ M L₁ N p n) w} := by
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have he := endWidth_pos L₁
  have hend : C.tunedWidth k₀ k₁ M L₁ N p (k₀ + C.scaleSteps k₁ N) = endWidth L₁ :=
    width_end hM he ((endWidth_lt_one L₁).le.trans hβ) hm
  obtain ⟨n, hn⟩ : ∃ n, k₀ + C.scaleSteps k₁ N = n + 1 := ⟨k₀ + C.scaleSteps k₁ N - 1, by omega⟩
  rw [hn] at hend ⊢
  have h1 := orbit_cont_pos (G := G5A.UGroup.su2) (T := torusSU2) (β := C.beta N p)
    (w := C.tunedWidth k₀ k₁ M L₁ N p) n
  have h2 := tune_curv (G5B.haarG G5A.UGroup.su2) h1.1 h1.2 torusSU2
    (κ := C.tunedWidth k₀ k₁ M L₁ N p (n + 1)) (by rw [hend]; exact he.le)
  exact Curv.mono h2 (hend.le.trans hw)

/-- **The seed along the couplings** from the inequality above width `w` and the strong-coupling gap below it. -/
theorem seedAlong_of_above (reg : WilsonRegularity C) {k₀ k₁ L₁ : ℕ} {M δ w : ℝ} (hM : 0 < M)
    (hL₁ : 256 ≤ L₁) (hw : endWidth L₁ ≤ w) (hδ : δ ≤ 0.058) (narrow : NarrowGap w L₁)
    (h : C.TunedStepAlongAbove k₀ k₁ M δ w L₁) : C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine ⟨((2 ^ k₀ * 2 ^ (k₁ + 1) * L₁ : ℕ) : ℝ), h.mono fun p hp => (hp.and_eventually
    ((reg.tendsto_beta 1).and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2))).mono ?_⟩
  rintro N ⟨step, hβ, hD⟩
  have hmem := total_mem (k₀ := k₀) (k₁ := k₁) hM hw (hβ p) hD
  set S := C.tunedStop k₀ k₁ M w L₁ N p with hS
  have hle : S ≤ k₀ + C.scaleSteps k₁ N := Nat.sInf_le hmem
  have hc := orbit_cont_pos (G := G5A.UGroup.su2) (T := torusSU2) (β := C.beta N p)
    (w := C.tunedWidth k₀ k₁ M L₁ N p) S
  have hend : defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₁ N p S) L₁ ≤ max 0.0385 δ :=
    (narrow _ hc.1 hc.2 (Nat.sInf_mem ⟨_, hmem⟩)).trans (le_max_left _ _)
  have t := (passes_iff_diagonal le_rfl hend).1
    (fun n m hnm => (step n m hnm.le).trans (max_le_max_left _ (le_max_right _ _))) 0 S (by omega)
  have hbox : 256 ≤ 2 ^ S * L₁ := hL₁.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨⟨2 ^ S * L₁, by omega⟩, hbox, ?_, ?_⟩
  · rw [boxTest_SU2_iff]
    have e : defect G5A.UGroup.su2 (C.beta N p) (2 ^ S * L₁) =
        defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₁ N p 0) (2 ^ S * L₁) := (defectW_wilson _ _ _).symm
    exact e.trans_le (t.trans (max_le (by norm_num) hδ))
  · have h2 := two_pow_le_den (C := C) k₁ (N := N) hD
    have : 2 ^ S * L₁ ≤ 2 ^ k₀ * 2 ^ (k₁ + 1) * L₁ * (C.denominator N : ℕ) := by
      calc 2 ^ S * L₁ ≤ 2 ^ (k₀ + C.scaleSteps k₁ N) * L₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hle)
        _ = 2 ^ k₀ * 2 ^ C.scaleSteps k₁ N * L₁ := by rw [pow_add]
        _ ≤ 2 ^ k₀ * (2 ^ (k₁ + 1) * (C.denominator N : ℕ)) * L₁ := by gcongr
        _ = _ := by ring
    exact_mod_cast this

/-- **`TunedStepAlong` at the box `L₁` implies the new inequality**, with the same constants. -/
theorem above_of_tunedStepAlong (reg : WilsonRegularity C) {k₀ k₁ L₁ : ℕ} {M δ w : ℝ} (hM : 0 < M)
    (hw : endWidth L₁ ≤ w) (h : C.TunedStepAlong k₀ k₁ M δ L₁) : C.TunedStepAlongAbove k₀ k₁ M δ w L₁ :=
  h.mono fun p hp => (hp.and_eventually ((reg.tendsto_beta 1).and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2))).mono fun _ ⟨step, hβ, hD⟩ n m hnm =>
      step n m (hnm.trans (Nat.sInf_le (total_mem hM hw (hβ p) hD)))

end WilsonFamily

/-- **The strong SU(2) goal** from the published theorem, the strong-coupling gap and the open inequality `step`. -/
theorem su2_massGapStrong_of_above (published : UpstreamFullExistence) {w : ℝ}
    (narrow : ∀ L₁, 1024 ≤ L₁ → NarrowGap w L₁)
    (step : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ (k₀ k₁ L₁ : ℕ) (M δ : ℝ), 0 < M ∧ 1024 ≤ L₁ ∧ endWidth L₁ ≤ w ∧ δ ≤ 0.058 ∧
        C.TunedStepAlongAbove k₀ k₁ M δ w L₁) :
    YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨k₀, k₁, L₁, M, δ, hM, hL₁, hw, hδ, h⟩ := step B C hC
    exact WilsonFamily.seedAlong_of_above hC.upstream.construction.1 hM (by omega) hw hδ (narrow L₁ hL₁) h

end YangMills

#print axioms YangMills.WilsonFamily.seedAlong_of_above
#print axioms YangMills.WilsonFamily.above_of_tunedStepAlong
#print axioms YangMills.su2_massGapStrong_of_above
