import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Track G, part 2: blocked densities and comparison of their integrals

`IsBlocked μ ν κ w ρ`: pushing the measure `w μ` through the probability kernel `κ` gives `ρ ν`.
`DensityClose ν f g c ε η`: on a set `S` the log-ratio `log f − log g` is within `ε` of the
constant `c`, and `S` misses at most a fraction `η` of the mass of each of `f`, `g`.
`DensityClose.log_integral`: then `log ∫f − log ∫g` is within `ε + 2η` of `c`. This is the
normalization lemma (Lemma 8.9) of the OpenAI paper on the two-dimensional O(4) model, with a
constant added. No gauge theory is used here.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

noncomputable section

namespace YangMills.TrackG

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `ρ` is the exact blocked density of `w` through the kernel `κ`. -/
structure IsBlocked (μ : Measure Ω) (ν : Measure Ω') (κ : Kernel Ω Ω') (w : Ω → ℝ)
    (ρ : Ω' → ℝ) : Prop where
  pos : ∀ V, 0 < ρ V
  integrable : Integrable ρ ν
  push : (μ.withDensity fun U => ENNReal.ofReal (w U)).bind κ =
    ν.withDensity fun V => ENNReal.ofReal (ρ V)

/-- **Exact blocking preserves the partition function.** -/
theorem IsBlocked.integral_eq {μ : Measure Ω} {ν : Measure Ω'} {κ : Kernel Ω Ω'}
    [IsMarkovKernel κ] {w : Ω → ℝ} {ρ : Ω' → ℝ} (h : IsBlocked μ ν κ w ρ) (hw : Integrable w μ)
    (hw0 : ∀ U, 0 ≤ w U) : ∫ V, ρ V ∂ν = ∫ U, w U ∂μ := by
  have h1 := congrArg (fun m : Measure Ω' => m Set.univ) h.push
  simp only [Measure.bind_apply MeasurableSet.univ κ.aemeasurable, measure_univ,
    lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun V => (h.pos V).le)
      h.integrable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hw0) hw.aestronglyMeasurable,
    h1]

/-- Closeness of two positive densities, up to the constant `c`, off a set of small mass. -/
def DensityClose (ν : Measure Ω) (f g : Ω → ℝ) (c ε η : ℝ) : Prop :=
  ∃ S : Set Ω, MeasurableSet S ∧ (∀ V ∈ S, |Real.log (f V) - Real.log (g V) - c| ≤ ε) ∧
    ∫ V in Sᶜ, f V ∂ν ≤ η * ∫ V, f V ∂ν ∧ ∫ V in Sᶜ, g V ∂ν ≤ η * ∫ V, g V ∂ν

theorem DensityClose.refl (ν : Measure Ω) (f : Ω → ℝ) : DensityClose ν f f 0 0 0 :=
  ⟨Set.univ, MeasurableSet.univ, fun _ _ => by simp, by simp, by simp⟩

theorem DensityClose.symm {ν : Measure Ω} {f g : Ω → ℝ} {c ε η : ℝ}
    (h : DensityClose ν f g c ε η) : DensityClose ν g f (-c) ε η := by
  obtain ⟨S, hS, h1, h2, h3⟩ := h
  refine ⟨S, hS, fun V hV => ?_, h3, h2⟩
  rw [← abs_neg]
  convert h1 V hV using 2
  ring

theorem neg_log_one_sub_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    -Real.log (1 - η) ≤ 2 * η := by
  have hp : 0 < 1 - η := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have h2 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

theorem DensityClose.log_le {ν : Measure Ω} {f g : Ω → ℝ} {c ε η : ℝ}
    (h : DensityClose ν f g c ε η) (hf : ∀ V, 0 < f V) (hg : ∀ V, 0 < g V)
    (hfi : Integrable f ν) (hgi : Integrable g ν) (hZf : 0 < ∫ V, f V ∂ν)
    (hZg : 0 < ∫ V, g V ∂ν) (hη : η ≤ 1 / 2) :
    Real.log (∫ V, f V ∂ν) - Real.log (∫ V, g V ∂ν) - c ≤ ε + 2 * η := by
  obtain ⟨S, hS, h1, h2, -⟩ := h
  have hη0 : 0 ≤ η := by
    have : 0 ≤ ∫ V in Sᶜ, f V ∂ν := integral_nonneg fun V => (hf V).le
    by_contra hn
    push Not at hn
    nlinarith
  have hsplit := integral_add_compl hS hfi
  have hS1 : ∫ V in S, f V ∂ν ≤ ∫ V in S, Real.exp (c + ε) * g V ∂ν := by
    refine setIntegral_mono_on hfi.integrableOn (hgi.const_mul _).integrableOn hS fun V hV => ?_
    have := (abs_le.1 (h1 V hV)).2
    rw [← Real.exp_log (hf V), ← Real.exp_log (hg V), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hS2 : ∫ V in S, Real.exp (c + ε) * g V ∂ν ≤ Real.exp (c + ε) * ∫ V, g V ∂ν := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hgi (Filter.Eventually.of_forall fun V => (hg V).le))
      (Real.exp_pos _).le
  have hkey : (1 - η) * ∫ V, f V ∂ν ≤ Real.exp (c + ε) * ∫ V, g V ∂ν := by nlinarith
  have hp : 0 < 1 - η := by linarith
  have hl := Real.log_le_log (mul_pos hp hZf) hkey
  rw [Real.log_mul hp.ne' hZf.ne', Real.log_mul (Real.exp_pos _).ne' hZg.ne', Real.log_exp] at hl
  have := neg_log_one_sub_le hη0 hη
  linarith

/-- **Normalization lemma.** -/
theorem DensityClose.log_integral {ν : Measure Ω} {f g : Ω → ℝ} {c ε η : ℝ}
    (h : DensityClose ν f g c ε η) (hf : ∀ V, 0 < f V) (hg : ∀ V, 0 < g V)
    (hfi : Integrable f ν) (hgi : Integrable g ν) (hZf : 0 < ∫ V, f V ∂ν)
    (hZg : 0 < ∫ V, g V ∂ν) (hη : η ≤ 1 / 2) :
    |Real.log (∫ V, f V ∂ν) - Real.log (∫ V, g V ∂ν) - c| ≤ ε + 2 * η := by
  have h1 := h.log_le hf hg hfi hgi hZf hZg hη
  have h2 := h.symm.log_le hg hf hgi hfi hZg hZf hη
  exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills.TrackG
