import YangMills.TrackW.Slab
import YangMills.Target

/-!
# Track W: the seed from summed plaquette covariances (what a Poincaré inequality has to give)

`SlabCov G In p β ε`: in every layered measure with inner coupling `b ∈ [0, β]` on `In` and outer
coupling `s ∈ [0, b]`, `Σ_{q ∉ In} |Cov(plaq p, plaq q)| ≤ ε`.

* `plaq_compare_cov`: `|⟨plaq p₀⟩_{2L×S} − ⟨plaq (cov p₀)⟩_{L×S}| ≤ (ε₂ + ε₁) β`.
* `defect_le_of_slabCov`: `|defect G β L| ≤ 6 (2L)⁴ ε β²`.
* `seedAt_of_slabCov`, `su2AllCouplings_of_slabCov`.

The hypothesis is about covariances of two single plaquettes at time distance `≥ R`, in measures of
the same form as the Wilson measure (plaquette couplings in `[0, β]`). No density between the two
tori and no `L¹` or `L^∞` norm of a non-local function enters.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom Dob.Seed Dob.Slab

namespace YangMills.TrackW

variable {d : ℕ}

/-- **Hypothesis**: summed plaquette covariances across the boundary of `In`, uniformly over the
layered measures with couplings `0 ≤ s ≤ b ≤ β`. -/
def SlabCov (G : UGroup d) {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (In : Finset (Plaquette X)) (p : Plaquette X) (β ε : ℝ) : Prop :=
  ∀ b ∈ Icc (0 : ℝ) β, ∀ s ∈ Icc (0 : ℝ) b,
    ∑ q ∈ Inᶜ, |lcov In b s (fun U : GaugeConfig G X => plaqTerm U p) fun U => plaqTerm U q| ≤ ε

variable {G : UGroup d} {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **Plaquette comparison between the `2L` and the `L` torus from covariances.** -/
theorem plaq_compare_cov {b ε₂ ε₁ : ℝ} (hb : 0 ≤ b) {R : ℕ} (hR : 1 ≤ R) (hRL : 2 * R + 1 ≤ L)
    (p₀ : Plaquette (RTorus (2 * L) S))
    (h₂ : SlabCov G (slabIn p₀ R) p₀ b ε₂)
    (h₁ : SlabCov G (slabIn₁ p₀ R) (homP cov p₀) b ε₁) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG G (Site := RTorus L S) b)|
      ≤ (ε₂ + ε₁) * b := by
  have hbb : b ∈ Icc (0 : ℝ) b := ⟨hb, le_rfl⟩
  have e₂ := abs_ex_sub_le (G := G) (slabIn p₀ R) hb (continuous_plaqTerm p₀) (h₂ b hbb)
  have e₁ := abs_ex_sub_le (G := G) (slabIn₁ p₀ R) hb (continuous_plaqTerm (homP cov p₀))
    (h₁ b hbb)
  rw [ex_diag _ hb] at e₂ e₁
  rw [ex_slab_plaq p₀ hR hRL b] at e₁
  have := abs_le.mp e₂; have := abs_le.mp e₁
  rw [abs_le]; constructor <;> nlinarith

/-- The hypothesis at every plaquette of the `2L × S` torus. -/
def SlabCovAll (G : UGroup d) (L : ℕ) [NeZero L] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (R : ℕ)
    (β ε : ℝ) : Prop :=
  ∀ p₀ : Plaquette (RTorus (2 * L) S), ∃ ε₂ ε₁ : ℝ, ε₂ + ε₁ ≤ ε ∧
    SlabCov G (slabIn p₀ R) p₀ β ε₂ ∧ SlabCov G (slabIn₁ p₀ R) (homP cov p₀) β ε₁

theorem SlabCov.mono {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    {In : Finset (Plaquette X)} {p : Plaquette X} {β b ε : ℝ} (h : SlabCov G In p β ε)
    (hb : b ≤ β) : SlabCov G In p b ε :=
  fun c hc s hs => h c ⟨hc.1, hc.2.trans hb⟩ s hs

theorem Fseed_le_of_slabCov {β ε : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) (hRL : 2 * R + 1 ≤ L)
    (h : SlabCovAll G L S R β ε) :
    |Fseed G L S β| ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (ε * β)) * β := by
  have hder : ∀ b ∈ Icc (0 : ℝ) β, HasDerivWithinAt (Fseed G L S)
      (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b)))
      (Icc 0 β) b := fun b hb => (hasDerivAt_Fseed hb.1).hasDerivWithinAt
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b))‖
        ≤ Fintype.card (Plaquette (RTorus (2 * L) S)) * (ε * β) := by
    intro b hb
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Plaquette (RTorus (2 * L) S),
          |∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
            - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b)|
        ≤ ∑ _p : Plaquette (RTorus (2 * L) S), ε * β := by
          apply Finset.sum_le_sum; intro p _
          obtain ⟨ε₂, ε₁, hε, h₂, h₁⟩ := h p
          have hc := plaq_compare_cov hb.1 hR hRL p (h₂.mono hb.2.le) (h₁.mono hb.2.le)
          have h0 : 0 ≤ ε₂ + ε₁ := by
            by_contra hneg
            rw [not_le] at hneg
            have h00 := plaq_compare_cov (G := G) le_rfl hR hRL p (h₂.mono hβ) (h₁.mono hβ)
            have := (abs_nonneg _).trans h00
            have hsum := h₂ 0 ⟨le_rfl, hβ⟩ 0 ⟨le_rfl, le_rfl⟩
            have hsum' := h₁ 0 ⟨le_rfl, hβ⟩ 0 ⟨le_rfl, le_rfl⟩
            have n2 : 0 ≤ ε₂ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hsum
            have n1 : 0 ≤ ε₁ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hsum'
            linarith
          calc _ ≤ (ε₂ + ε₁) * b := hc
            _ ≤ ε * β := mul_le_mul hε hb.2.le hb.1 (h0.trans hε)
      _ = Fintype.card (Plaquette (RTorus (2 * L) S)) * (ε * β) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- **Defect bound from summed plaquette covariances.** -/
theorem defect_le_of_slabCov {β ε : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) (hRL : 2 * R + 1 ≤ L)
    (h : SlabCovAll G L (Ssp L) R β ε) :
    |defect G β L| ≤ 6 * (2 * L : ℝ) ^ 4 * ε * β ^ 2 := by
  have := Fseed_le_of_slabCov hβ hR hRL h
  rw [card_plaq_seed] at this
  unfold defect
  rw [seed0_eq_Fseed]
  calc _ ≤ _ := this
    _ = 6 * (2 * L : ℝ) ^ 4 * ε * β ^ 2 := by ring

/-- **The seed from summed plaquette covariances.** -/
theorem seedAt_of_slabCov {β ε : ℝ} (hβ : 0 ≤ β) (hL : 256 ≤ L) {R : ℕ} (hR : 1 ≤ R)
    (hRL : 2 * R + 1 ≤ L) (h : SlabCovAll G L (Ssp L) R β ε)
    (hε : 6 * (2 * L : ℝ) ^ 4 * ε * β ^ 2 ≤ 0.058) : SeedAt G β L :=
  ⟨hL, (le_abs_self _).trans ((defect_le_of_slabCov hβ hR hRL h).trans hε)⟩

/-- **T2 from summed plaquette covariances** at every coupling. -/
theorem su2AllCouplings_of_slabCov
    (h : ∀ β : ℝ, 0 ≤ β → ∃ (L : ℕ) (_ : NeZero L) (R : ℕ) (ε : ℝ), 256 ≤ L ∧ 1 ≤ R ∧
      2 * R + 1 ≤ L ∧ SlabCovAll G5A.UGroup.su2 L (Ssp L) R β ε ∧
      6 * (2 * L : ℝ) ^ 4 * ε * β ^ 2 ≤ 0.058) : SU2AllCouplings := by
  intro β hβ
  obtain ⟨L, _, R, ε, hL, hR, hRL, hc, hε⟩ := h β hβ
  exact ⟨L, seedAt_of_slabCov hβ hL hR hRL hc hε⟩

end YangMills.TrackW

#print axioms YangMills.TrackW.plaq_compare_cov
#print axioms YangMills.TrackW.defect_le_of_slabCov
#print axioms YangMills.TrackW.seedAt_of_slabCov
#print axioms YangMills.TrackW.su2AllCouplings_of_slabCov
