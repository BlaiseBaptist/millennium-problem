import YangMills.TrackBI.Growth
import YangMills.TrackE.LowerZ
import YangMills.TrackE.SU2

/-!
# Track BI, part 5: the large-field estimate for the Wilson measure

`large_field_su2`: there is `C` such that for `β ≥ 1`, every torus with even sides, every finite set `S`
of plaquettes and every `t`,
`P_β (∀ p ∈ S, plaqTerm U p ≥ t) ≤ (C β^24 e^{-β t}) ^ |S|`.
The constant does not depend on the torus, on `S` or on `t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped ENNReal

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (G) in
/-- Exponential Chebyshev bound at the plaquettes of `S`. -/
theorem prob_le {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (S : Finset (Plaquette (QTorus N))) (t : ℝ) :
    (ymMeasureG G (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
      Real.exp (-(s * β * t * S.card)) * (ZA G β s S / partitionG G (Site := QTorus N) β) := by
  set E : Set (GaugeConfig G (QTorus N)) := {U | ∀ p ∈ S, t ≤ plaqTerm U p}
  have hE : MeasurableSet E := by
    have : E = ⋂ p ∈ S, {U | t ≤ plaqTerm U p} := by ext U; simp [E]
    rw [this]
    exact (isClosed_biInter fun p _ =>
      isClosed_le continuous_const (continuous_plaqTerm p)).measurableSet
  have hZ := partition_pos (G := G) (Site := QTorus N) hβ
  have h1 : (ymMeasureG G (Site := QTorus N) β).real E =
      (partitionG G (Site := QTorus N) β)⁻¹ * ∫ U in E, boltz β U ∂haarConfigG G := by
    rw [Measure.real, ymMeasureG, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le,
      integral_eq_lintegral_of_nonneg_ae (f := boltz β)
        (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le) (continuous_boltz β).aestronglyMeasurable]
  have h2 : ∫ U in E, boltz β U ∂haarConfigG G (Site := QTorus N) ≤
      Real.exp (-(s * β * t * S.card)) * ZA G β s S := by
    unfold ZA
    rw [← integral_const_mul]
    have hi : Integrable (fun U : GaugeConfig G (QTorus N) => Real.exp (-(s * β * t * S.card)) *
        Real.exp (-β * pS (cA s S) U)) (haarConfigG G) := (intC (continuous_eS β _)).const_mul _
    refine (setIntegral_mono_on (integrable_boltz hβ).integrableOn hi.integrableOn hE
      fun U hU => ?_).trans (setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun U => by positivity))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : pS (cA s S) U = ∑ p, plaqTerm U p - s * ∑ p ∈ S, plaqTerm U p := by
      unfold pS cA
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ S)
        (fun p => plaqTerm U p), ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p => p ∈ S) (fun p => (if p ∈ S then 1 - s else 1) * plaqTerm U p)]
      have f1 : Finset.univ.filter (fun p => p ∈ S) = S := by ext; simp
      rw [f1, Finset.sum_congr rfl fun p hp => by rw [if_pos hp],
        Finset.sum_congr (s₁ := Finset.univ.filter fun p => p ∉ S) rfl fun p hp => by
          rw [if_neg (Finset.mem_filter.1 hp).2, one_mul], ← Finset.mul_sum]
      ring
    have h3 : t * S.card ≤ ∑ p ∈ S, plaqTerm U p := by
      have := Finset.sum_le_sum fun p hp => hU p hp
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hβ)
    unfold wilsonAction
    rw [e]
    linarith
  rw [h1, ← mul_div_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hZ.le)

variable (G) in
/-- **Large-field estimate, general gauge group.** For `0 ≤ s ≤ 1`, with `V` the number of sites,
`P(∀ p ∈ S, plaqTerm ≥ t) ≤ e^{-sβt|S|} (Z((1-s)β)/Z(β))^{4|S|/V}`. -/
theorem large_field_general (he : ∀ μ, Even (N μ)) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (S : Finset (Plaquette (QTorus N))) (t : ℝ) :
    (ymMeasureG G (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
      Real.exp (-(s * β * t * S.card) + 4 * S.card / Fintype.card (QTorus N) *
        (Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β))) := by
  refine (prob_le G hβ hs S t).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := ZA_chess (G := G) he hβ hs hs1 S
  rw [← Real.log_div (ZA_pos _ _ _).ne' (partition_pos hβ).ne'] at h
  exact (Real.log_le_iff_le_exp (div_pos (ZA_pos _ _ _) (partition_pos hβ))).1 h

/-- `-log Z ≤ V (24 + 6 log β + 4 c)` for SU(2). -/
theorem su2_neg_log_Z_le : ∃ c : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
    -Real.log (partitionG UGroup.su2 (Site := QTorus N) β) ≤
      Fintype.card (QTorus N) * (6 * Real.log β + c) := by
  obtain ⟨c, hc⟩ := TrackE.su2_log_m_lower
  refine ⟨24 + 4 * c, fun β hβ N _ => ?_⟩
  obtain ⟨hm, hlog⟩ := hc β hβ
  have hβ0 : (0 : ℝ) < β := by linarith
  have h := TrackE.partition_lower (G := UGroup.su2) (N := N) (T := fun _ => 1) (M := 1)
    (r := 1 / √β) (β := β) (fun _ _ => (one_mul 1).symm) (by positivity) hβ0.le
    (fun μ i j hij => absurd (Subsingleton.elim i j) hij)
  have hm1 : TrackE.m UGroup.su2 ((∑ μ, N μ : ℕ) * (1 / √β)) ≤ 1 := measureReal_le_one
  have h2 := h.trans (mul_le_of_le_one_right (partition_pos hβ0.le).le
    (pow_le_one₀ (TrackE.m_nonneg _) hm1))
  have hr : (4 * (1 / √β)) ^ 2 = 16 / β := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hβ0.le]; ring
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hr, Real.log_pow] at h3
  have e : β * (6 * (Fintype.card (QTorus N) : ℝ) * (16 / β / (2 * (2 : ℕ)))) =
      24 * Fintype.card (QTorus N) := by push_cast; field_simp; ring
  rw [e] at h3
  have hX : (0 : ℝ) ≤ Fintype.card (QTorus N) := Nat.cast_nonneg _
  push_cast at h3
  simp only [Real.log_one, mul_zero, zero_add] at h3
  nlinarith [mul_le_mul_of_nonneg_left hlog hX]

/-- **Large-field estimate for SU(2)**, uniform in the volume. -/
theorem large_field_su2 : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
    (∀ μ, Even (N μ)) → ∀ (S : Finset (Plaquette (QTorus N))) (t : ℝ),
      (ymMeasureG UGroup.su2 (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
        (C * β ^ 24 * Real.exp (-(β * t))) ^ S.card := by
  obtain ⟨c, hc⟩ := su2_neg_log_Z_le
  refine ⟨Real.exp (4 * c), Real.exp_pos _, fun β hβ N _ he S t => ?_⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  refine (large_field_general UGroup.su2 he hβ0.le zero_le_one le_rfl S t).trans ?_
  have hX : (0 : ℝ) < Fintype.card (QTorus N) := Nat.cast_pos.2 Fintype.card_pos
  have e : (Real.exp (4 * c) * β ^ 24 * Real.exp (-(β * t))) ^ S.card =
      Real.exp (-(1 * β * t * S.card) + 4 * S.card / Fintype.card (QTorus N) *
        (Fintype.card (QTorus N) * (6 * Real.log β + c))) := by
    have : β ^ 24 = Real.exp (24 * Real.log β) := by
      rw [← Real.exp_log (pow_pos hβ0 24), Real.log_pow]; norm_num
    rw [this, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [e]
  refine Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  have h0 : Real.log (partitionG UGroup.su2 (Site := QTorus N) ((1 - 1) * β)) ≤ 0 :=
    Real.log_nonpos (partition_pos (by simp)).le (partition_bounds (by simp)).2
  linarith [hc β hβ N]

/-- One plaquette. -/
theorem large_field_single : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)], (∀ μ, Even (N μ)) → ∀ (p : Plaquette (QTorus N)) (t : ℝ),
      (ymMeasureG UGroup.su2 (Site := QTorus N) β).real {U | t ≤ plaqTerm U p} ≤
        C * β ^ 24 * Real.exp (-(β * t)) := by
  obtain ⟨C, hC, h⟩ := large_field_su2
  refine ⟨C, hC, fun β hβ N _ he p t => ?_⟩
  simpa using h β hβ N he {p} t

end YangMills.TrackBI

#print axioms YangMills.TrackBI.large_field_general
#print axioms YangMills.TrackBI.large_field_su2
#print axioms YangMills.TrackBI.large_field_single
