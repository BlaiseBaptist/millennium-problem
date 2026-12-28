import YangMills.TrackI.Criterion

/-!
# Track I: the clustering hypothesis is not vacuous

`timeMixing_strong`: for every gauge group, `0 ≤ β`, `1 ≤ s`, `18 β s < 1` and sides `≥ 2`,
`TimeMixing G β n S (fun R => 8 s · s^{−R})`. This is the Dobrushin comparison of the vendored
`Dob` files applied to the reweighted measure `g · μ / ⟨g⟩`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob Dob.Seed Dob.Geom Dob.Wilson

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}
variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem tdist_self (a : ZMod n) : tdist a a = 0 := by simp [tdist]

theorem natAbs_valMinAbs_one_le : ((1 : ZMod n).valMinAbs).natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  have h : (1 : ZMod n).val ≤ 1 := by
    rw [← Nat.cast_one (R := ZMod n), ZMod.val_natCast]; exact Nat.mod_le _ _
  omega

/-- Neighbouring slices differ by at most one in distance. -/
theorem tdist_step {a b c : ZMod n} (h : a = b ∨ a = b + 1 ∨ a = b - 1) :
    tdist b c ≤ tdist a c + 1 := by
  have h1 := natAbs_valMinAbs_one_le (n := n)
  unfold tdist
  rcases h with h | h | h
  · rw [h]; omega
  · have := ZMod.natAbs_valMinAbs_add_le (a - c) (-1)
    rw [show a - c + -1 = b - c by rw [h]; ring] at this
    have h2 := Int.natAbs_add_le (a - c).valMinAbs ((-1 : ZMod n).valMinAbs)
    rw [ZMod.natAbs_valMinAbs_neg] at h2
    omega
  · have := ZMod.natAbs_valMinAbs_add_le (a - c) 1
    rw [show a - c + 1 = b - c by rw [h]; ring] at this
    have h2 := Int.natAbs_add_le (a - c).valMinAbs ((1 : ZMod n).valMinAbs)
    omega

/-- One-link resampling leaves `g · μ` invariant if `g` does not depend on that link. -/
theorem reweight_invariant {β : ℝ} (ℓ : Link (RTorus n S))
    {g f : GaugeConfig G (RTorus n S) → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hloc : ∀ U s, g (update U ℓ s) = g U) :
    ∫ U, Kop (haarG G) (wilsonK β ℓ) ℓ f U * g U ∂(ymMeasureG G (Site := RTorus n S) β)
      = ∫ U, f U * g U ∂(ymMeasureG G (Site := RTorus n S) β) := by
  refine Eq.trans ?_ (ym_invariant ℓ (hf.mul hg))
  congr 1; funext U
  simp only [Kop, hloc]
  rw [← integral_mul_const]
  congr 1; funext s; ring

theorem integrable_ym {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig G (RTorus n S) → ℝ}
    (hf : Continuous f) : Integrable f (ymMeasureG G (Site := RTorus n S) β) := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  exact Dob.integrable_of_continuous' hf

/-- Clustering against a nonnegative local observable. -/
theorem mixing_nonneg {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    (p : Plaquette (RTorus n S)) {R : ℕ}
    {g : GaugeConfig G (RTorus n S) → ℝ} (hg : Continuous g) (hg0 : ∀ U, 0 ≤ g U)
    (hloc : ∀ U U' : GaugeConfig G (RTorus n S),
      (∀ ℓ : Link (RTorus n S), R ≤ tdist ℓ.site.1 p.site.1 → U ℓ = U' ℓ) → g U = g U') :
    |∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β)
        - (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus n S) β))
          * ∫ U, g U ∂(ymMeasureG G (Site := RTorus n S) β)|
      ≤ 8 * s * (s⁻¹) ^ R * ∫ U, g U ∂(ymMeasureG G (Site := RTorus n S) β) := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  have hP := continuous_plaqTerm (G := G) p
  have hs0 : s ≠ 0 := by positivity
  have hi0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  set m := ∫ U, g U ∂(ymMeasureG G (Site := RTorus n S) β) with hm
  have hm0 : 0 ≤ m := integral_nonneg hg0
  have h1 : ∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β) ≤ 2 * m := by
    rw [hm, ← integral_const_mul]
    exact integral_mono (integrable_ym hβ (hP.mul hg)) (integrable_ym hβ (hg.const_mul 2))
      fun U => mul_le_mul_of_nonneg_right (plaqTerm_le_two U p) (hg0 U)
  have h2 : 0 ≤ ∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β) :=
    integral_nonneg fun U => mul_nonneg (plaqTerm_nonneg U p) (hg0 U)
  have h4 : 0 ≤ ∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus n S) β) :=
    integral_nonneg fun U => plaqTerm_nonneg U p
  have h5 : ∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus n S) β) ≤ 2 := by
    have := integral_mono (integrable_ym hβ hP) (integrable_const (2 : ℝ))
      (fun U => plaqTerm_le_two U p)
    simpa using this
  rcases Nat.eq_zero_or_pos R with hR0 | hR
  · subst hR0
    rw [pow_zero, mul_one, abs_le]
    constructor <;> nlinarith [mul_nonneg h4 hm0, mul_le_mul_of_nonneg_right h5 hm0,
      mul_le_mul_of_nonneg_right hs hm0]
  rcases hm0.eq_or_lt with hz | hpos
  · rw [← hz] at h1 ⊢
    rw [show ∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β) = 0 by linarith]
    simp
  let ν : Measure (GaugeConfig G (RTorus n S)) :=
    (ymMeasureG G (Site := RTorus n S) β).withDensity fun U => ENNReal.ofReal (m⁻¹ * g U)
  have hν_int : ∀ f : GaugeConfig G (RTorus n S) → ℝ,
      ∫ U, f U ∂ν = m⁻¹ * ∫ U, f U * g U ∂(ymMeasureG G (Site := RTorus n S) β) := by
    intro f
    have hmeas : Measurable fun U : GaugeConfig G (RTorus n S) => ENNReal.ofReal (m⁻¹ * g U) :=
      ENNReal.measurable_ofReal.comp (hg.const_mul _).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    congr 1; funext U
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hm0) (hg0 U)), smul_eq_mul]; ring
  haveI : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_ym hβ (hg.const_mul _))
        (Filter.Eventually.of_forall fun U => mul_nonneg (inv_nonneg.2 hm0) (hg0 U)),
      integral_const_mul, ← hm, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  let J : Finset (Link (RTorus n S)) :=
    Finset.univ.filter fun ℓ => tdist ℓ.site.1 p.site.1 < R
  let w : Link (RTorus n S) → ℝ := fun ℓ => (s⁻¹) ^ (R - tdist ℓ.site.1 p.site.1)
  let δ : Link (RTorus n S) → ℝ := fun ℓ => if ℓ ∈ plaqSupp p then 2 else 0
  have hJ : J.Nonempty := ⟨⟨p.site, p.dir1⟩, by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, tdist_self]; omega⟩
  have hK := wilson_kerDataTV (G := G) (Site := RTorus n S) hβ J
  have hwpos : ∀ j, 0 < w j := fun j => pow_pos hi0 _
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    simp only [w, Nat.sub_eq_zero_of_le hj, pow_zero, le_refl]
  have hstep : ∀ i ∈ J, ∀ j, coef β i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hn : tdist j.site.1 p.site.1 ≤ tdist i.site.1 p.site.1 + 1 := by
      refine tdist_step ?_
      rcases time_of_coef_ne hc with h | h | h
      · exact Or.inl h.symm
      · right; right; rw [h]; ring
      · right; left; rw [h]; ring
    obtain ⟨e, he⟩ : ∃ e, R - tdist i.site.1 p.site.1 = e + 1 :=
      ⟨R - tdist i.site.1 p.site.1 - 1, by omega⟩
    simp only [w, he]
    calc (s⁻¹) ^ (R - tdist j.site.1 p.site.1) ≤ (s⁻¹) ^ e :=
          pow_le_pow_of_le_one hi0.le hi1 (by omega)
      _ = s * (s⁻¹) ^ (e + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hθ' : ∀ i ∈ J, ∑ j, coef β i j * w j ≤ (18 * β * s) * w i := by
    intro i hi
    calc ∑ j, coef β i j * w j ≤ ∑ j, coef β i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : coef β i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, coef β i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (18 * β) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_coef_le hβ i) (mul_nonneg (by linarith) (hwpos i).le)
      _ = (18 * β * s) * w i := by ring
  have hν : ∀ i ∈ J, ∀ f : GaugeConfig G (RTorus n S) → ℝ, Continuous f →
      ∫ x, Kop (haarG G) (wilsonK β i) i f x ∂ν = ∫ x, f x ∂ν := by
    intro i hi f hf
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hν_int, hν_int, reweight_invariant i hg hf]
    intro U t
    refine hloc _ _ fun ℓ hℓ => update_of_ne ?_ _ _
    rintro rfl; omega
  have hosc : OscBound (fun U : GaugeConfig G (RTorus n S) => plaqTerm U p) δ := by
    intro x j t
    simp only [δ]
    split_ifs with hj
    · have := plaqTerm_nonneg (update x j t) p; have := plaqTerm_le_two (update x j t) p
      have := plaqTerm_nonneg x p; have := plaqTerm_le_two x p
      rw [abs_le]; constructor <;> linarith
    · rw [plaqTerm_update_of_not_mem p x j t hj, sub_self, abs_zero]
  have key := compare_tv (haarG G) hJ hK hθ hθ' hwpos hwb (ymMeasureG G (Site := RTorus n S) β) ν
    (fun i _ f hf => ym_invariant i hf) hν hP
    (fun j => by simp only [δ]; split_ifs <;> norm_num) hosc
  have hPhi : Phi w δ ≤ 8 * s * (s⁻¹) ^ R := by
    unfold Phi
    rw [← Finset.sum_subset (Finset.subset_univ (plaqSupp p)) (f := fun j => w j * δ j)
      (fun j _ hj => by simp only [δ, if_neg hj, mul_zero])]
    have hb : ∀ j ∈ plaqSupp p, w j * δ j ≤ s * (s⁻¹) ^ R * 2 := by
      intro j hj
      simp only [δ, if_pos hj]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      have hd : tdist j.site.1 p.site.1 ≤ 1 := by
        have := tdist_step (n := n) (a := p.site.1) (b := j.site.1) (c := p.site.1) (by
          rcases time_of_mem_supp hj with h | h
          · exact Or.inl h.symm
          · right; right; rw [h]; ring)
        rwa [tdist_self] at this
      calc w j ≤ (s⁻¹) ^ (R - 1) := pow_le_pow_of_le_one hi0.le hi1 (by omega)
        _ = s * (s⁻¹) ^ R := by
          obtain ⟨e, rfl⟩ : ∃ e, R = e + 1 := ⟨R - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    calc ((plaqSupp p).card : ℝ) * (s * (s⁻¹) ^ R * 2) ≤ 4 * (s * (s⁻¹) ^ R * 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_plaqSupp_le p) (by positivity)
      _ = _ := by ring
  rw [hν_int] at key
  have h3 := mul_le_mul_of_nonneg_right (key.trans hPhi) hm0
  refine le_trans (le_of_eq ?_) h3
  rw [abs_sub_comm]
  nth_rewrite 3 [← abs_of_nonneg hm0]
  rw [← abs_mul]
  congr 1
  field_simp

/-- **Clustering holds at strong coupling, for every gauge group.** -/
theorem timeMixing_strong {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1) :
    TimeMixing G β n S (fun R => 8 * s * (s⁻¹) ^ R) := by
  intro p R g hg hloc
  have hP := continuous_plaqTerm (G := G) p
  have hcp : Continuous fun U => max (g U) 0 := hg.max continuous_const
  have hcm : Continuous fun U => max (-g U) 0 := hg.neg.max continuous_const
  have e1 : ∀ U, g U = max (g U) 0 - max (-g U) 0 := fun U => by
    rcases le_total 0 (g U) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have e2 : ∀ U, |g U| = max (g U) 0 + max (-g U) 0 := fun U => by
    rcases le_total 0 (g U) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  have i1 := integrable_ym (G := G) hβ hcp
  have i2 := integrable_ym (G := G) hβ hcm
  have i3 := integrable_ym (G := G) hβ (hP.mul hcp)
  have i4 := integrable_ym (G := G) hβ (hP.mul hcm)
  have a1 : ∫ U, g U ∂(ymMeasureG G (Site := RTorus n S) β)
      = ∫ U, max (g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β)
        - ∫ U, max (-g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β) := by
    rw [← integral_sub i1 i2]; congr 1; funext U; exact e1 U
  have a2 : ∫ U, |g U| ∂(ymMeasureG G (Site := RTorus n S) β)
      = ∫ U, max (g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β)
        + ∫ U, max (-g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β) := by
    rw [← integral_add i1 i2]; congr 1; funext U; exact e2 U
  have a3 : ∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β)
      = ∫ U, plaqTerm U p * max (g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β)
        - ∫ U, plaqTerm U p * max (-g U) 0 ∂(ymMeasureG G (Site := RTorus n S) β) := by
    refine Eq.trans ?_ (integral_sub i3 i4)
    congr 1; funext U
    show _ = plaqTerm U p * max (g U) 0 - plaqTerm U p * max (-g U) 0
    rw [← mul_sub, ← e1 U]
  have b1 := mixing_nonneg hβ hs hθ p hcp (fun _ => le_max_right _ _)
    fun U U' h => by rw [hloc U U' h]
  have b2 := mixing_nonneg hβ hs hθ p hcm (fun _ => le_max_right _ _)
    fun U U' h => by rw [hloc U U' h]
  rw [a1, a2, a3]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

theorem timeMixing_expRate {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 < ξ)
    (hθ : 18 * β * Real.exp (1 / ξ) < 1) :
    TimeMixing G β n S (expRate (8 * Real.exp (1 / ξ)) ξ) := by
  have h := timeMixing_strong (G := G) (n := n) (S := S) hβ
    (Real.one_le_exp (by positivity : 0 ≤ 1 / ξ)) hθ
  convert h using 2 with R
  unfold expRate
  rw [← Real.exp_neg, ← Real.exp_nat_mul]
  congr 2; ring

/-- The clustering route run end to end: T1 for every gauge group and every `β₁ < 1/18`. -/
theorem seedUpTo_of_lt {β₁ : ℝ} (h1 : β₁ < 1 / 18) : SeedUpTo G β₁ := by
  rcases lt_or_ge β₁ 0 with h0 | h0
  · intro β hβ hβ1; linarith
  obtain ⟨ξ, hξ, hθ⟩ : ∃ ξ : ℝ, 1 ≤ ξ ∧ 18 * β₁ * Real.exp (1 / ξ) < 1 := by
    have ht : Filter.Tendsto (fun ξ : ℝ => 18 * β₁ * Real.exp (1 / ξ)) Filter.atTop
        (nhds (18 * β₁)) := by
      have h2 : Filter.Tendsto (fun ξ : ℝ => 1 / ξ) Filter.atTop (nhds 0) := by
        simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
      simpa using ((Real.continuous_exp.tendsto 0).comp h2).const_mul (18 * β₁)
    obtain ⟨ξ, h3, h4⟩ := ((ht.eventually_lt_const (show 18 * β₁ < 1 by linarith)).and
      (Filter.eventually_ge_atTop 1)).exists
    exact ⟨ξ, h4, h3⟩
  refine seedUpTo_of_timeMixing (C := 8 * Real.exp (1 / ξ)) (ξ := ξ)
    (K := max 1 (4966 * β₁ * (8 * Real.exp (1 / ξ)))) (by positivity) hξ (le_max_left _ _)
    (le_max_right _ _) fun t ht => timeMixing_expRate ht.1 (by linarith) (lt_of_le_of_lt ?_ hθ)
  have := Real.exp_pos (1 / ξ)
  nlinarith [ht.2]

end YangMills.TrackI

#print axioms YangMills.TrackI.timeMixing_strong
#print axioms YangMills.TrackI.seedUpTo_of_lt
