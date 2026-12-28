import YangMills.TrackC.Compare
import YangMills.TrackD.MetricDob
import YangMills.TrackD.Staple

/-!
# Track D (iii): plaquette comparison for SU(2) with threshold `2√3 β < 1`

`plaq_compare_su2` is `YangMills.TrackC.plaq_compare_fix` (itself adapted from
`Dob.Slab.plaq_compare`, vendor, MIT, José Cláudio da Silva Junior) with total variation replaced
by the chordal metric on S³, so that the influence per shared plaquette is `(√3/6) β`. Track C's
gauge fixing is imported unchanged: it only moves link variables by group translations, which does
not involve the metric.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackD

open Dob Dob.Wilson Dob.Geom Dob.Slab YangMills.TrackC

/-- The coupling whose `tanh` is `(√3/6) β`; it lets Track C's coefficients be reused as they are. -/
noncomputable def kap (β : ℝ) : ℝ := Real.artanh (Real.sqrt 3 / 6 * β)

theorem kap_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ kap β := Real.artanh_nonneg (by positivity)

theorem tanh_kap {β : ℝ} (hβ : 0 ≤ β) (hβ2 : 12 * β ^ 2 ≤ 1) :
    Real.tanh (kap β) = Real.sqrt 3 / 6 * β := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 : Real.sqrt 3 ≤ 2 := by nlinarith
  have h2 : β ≤ 1 := by nlinarith
  have h4 : 0 ≤ Real.sqrt 3 / 6 * β := by positivity
  exact Real.tanh_artanh ⟨by linarith, by nlinarith⟩

section

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Metric Dobrushin data for the gauge-fixed SU(2) kernels. -/
theorem fixed_kerDataW (C : Coord (RTorus T S)) (hT : 1 < T) (hS : ∀ k, 1 < S k) {β : ℝ}
    (hβ : 0 ≤ β) (hβ2 : 12 * β ^ 2 ≤ 1) (J : Finset (Link (RTorus T S)))
    (hJ : ∀ i ∈ J, ¬ C.Frozen i) :
    KerDataW dq (haarG UGroup.su2) (fun i => C.fixK (G := UGroup.su2) β i) J
      (C.fixCoef (kap β)) := by
  have h0 := C.fixed_kerDataTV (G := UGroup.su2) hβ J hJ
  refine ⟨h0.cont, h0.nonneg, h0.norm, h0.indep, fun i hi x j t hji f M _ hM hf => ?_,
    (C.fixed_kerDataTV (G := UGroup.su2) (kap_nonneg hβ) J hJ).cnonneg⟩
  unfold Coord.fixK Coord.fixCoef
  by_cases hj : C.Frozen j
  · simp [C.freeze_update_frozen x hj, hj]
  · rw [C.freeze_update _ hj, if_neg (by tauto), tanh_kap hβ hβ2]
    have h := link_infl hT hS hβ hβ2 hji (C.freeze x) t hM hf
    have e : C.freeze x j = x j := by simp [Coord.freeze, hj]
    rwa [e] at h

end

theorem plaqTerm_lip {X : Type*} [Lattice4D X] [DecidableEq X]
    (hne : ∀ (x : X) μ, Lattice4D.shift x μ ≠ x) (p : Plaquette X)
    (U : GaugeConfig UGroup.su2 X) {j : Link X} (hj : j ∈ plaqSupp p) (t : S2) :
    |plaqTerm (update U j t) p - plaqTerm U p| ≤ dq t (U j) := by
  obtain ⟨q, h1, h2, -⟩ := staple hne p j hj
  have e := h2 U (U j)
  rw [update_eq_self] at e
  rw [h2, e, sub_sub_sub_cancel_left, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [h1, one_mul, norm_sub_rev]; rfl

set_option maxHeartbeats 1000000 in
theorem plaq_compare_su2 {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hβ2 : 12 * β ^ 2 ≤ 1)
    (hθ : 12 * (Real.sqrt 3 / 6 * β) * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β)|
      ≤ 8 * (s⁻¹) ^ (R - 1) := by
  classical
  have hT2 : 1 < 2 * L := by omega
  have hκ := tanh_kap hβ hβ2
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus (2 * L) S) hβ
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus L S) hβ
  have hL1 : 1 < L := by omega
  have hS1 : ∀ k, 1 < S k := fun k => by have := hS k; omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  let C : Coord (RTorus (2 * L) S) := boxC p₀.site R
  have hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ := by
    intro μ
    induction μ using Fin.cases with
    | zero => show 2 * R + 1 ≤ 2 * L; omega
    | succ k => exact hS k
  have hc0 : ∀ μ, C.c μ p₀.site = R := fun μ =>
    boxC_center p₀.site (by omega) (fun k => by have := hS k; omega) μ
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, ∀ μ, C.c μ ℓ.site = R ∨ C.c μ ℓ.site = R + 1 := by
    intro ℓ hℓ μ
    have h1 := hc0 μ
    have h2 := hsz μ
    rcases coord_of_mem C hℓ μ with h | h | h <;> omega
  have hkk : ∀ ℓ : Link (RTorus (2 * L) S), kk p₀.site.1 R ℓ = C.c 0 ℓ.site := fun ℓ => rfl
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => Inside C R ℓ ∧ ¬ C.Frozen ℓ
  have hJF : ∀ i ∈ J, ¬ C.Frozen i := fun i hi => (Finset.mem_filter.mp hi).2.2
  have hJI : ∀ i ∈ J, Inside C R i := fun i hi => (Finset.mem_filter.mp hi).2.1
  let w : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if C.Frozen ℓ then 1 else (s⁻¹) ^ depth C R ℓ.site
  let δ : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if ℓ ∈ plaqSupp p₀ ∧ ¬ C.Frozen ℓ then 1 else 0
  let μ₂ := (ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β).map (C.gfix (G := UGroup.su2))
  let ν₀ := (ymMeasureG UGroup.su2 (Site := RTorus L S) β).map (slabMap (G := UGroup.su2) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  let ν := ν₀.map (C.gfix (G := UGroup.su2))
  have hgm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)), AEMeasurable (C.gfix (G := UGroup.su2)) ρ :=
    fun ρ => C.continuous_gfix.measurable.aemeasurable
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hgm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hgm _)
  have hJ : J.Nonempty := by
    have hin : ∀ ν : Fin 4, Inside C R ⟨p₀.site, ν⟩ := fun ν μ => by
      have := hc0 μ
      show 1 ≤ C.c μ p₀.site ∧ C.c μ p₀.site ≤ 2 * R - 1
      omega
    by_cases h : C.dirAt p₀.site = p₀.dir1
    · refine ⟨⟨p₀.site, p₀.dir2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _, ?_⟩⟩
      intro hf; exact p₀.h_lt.ne (h.symm.trans hf.1)
    · exact ⟨⟨p₀.site, p₀.dir1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _,
        fun hf => h hf.1⟩⟩
  have hK := fixed_kerDataW C hT2 hS1 hβ hβ2 J hJF
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact one_pos
    · exact pow_pos hsinv0 _
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [w]
    split_ifs with hF
    · exact le_rfl
    · have hI : ¬ Inside C R j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hF⟩)
      unfold Inside at hI
      push Not at hI
      obtain ⟨μ, hμ⟩ := hI
      have h0 : dep R (C.c μ j.site) = 0 := by
        unfold dep
        by_cases h1 : 1 ≤ C.c μ j.site
        · have := hμ h1; omega
        · omega
      have : depth C R j.site = 0 := by
        have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ j.site)) (Finset.mem_univ μ)
        unfold depth; omega
      rw [this, pow_zero]
  have hstep : ∀ i ∈ J, ∀ j, C.fixCoef (kap β) i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    have hjF : ¬ C.Frozen j := by
      intro hf; apply hc; unfold Coord.fixCoef; rw [if_pos (Or.inr hf)]
    obtain ⟨p, hp, hpj⟩ := mem_of_fixCoef_ne hc
    simp only [w, if_neg hjF, if_neg (hJF i hi)]
    have hd : depth C R i.site ≤ depth C R j.site + 1 := by
      obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun μ : Fin 4 => dep R (C.c μ j.site))
      have h1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
      have h2 := inside_neighbor C hsz (hJI i hi) hp hpj μ
      have h3 : dep R (C.c μ i.site) ≤ dep R (C.c μ j.site) + 1 := by unfold dep; omega
      unfold depth; rw [hμ]; exact h1.trans h3
    calc (s⁻¹) ^ depth C R j.site = s * (s⁻¹) ^ (depth C R j.site + 1) := by
          rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      _ ≤ s * (s⁻¹) ^ depth C R i.site :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hsinv0.le hsinv1 hd) (by linarith)
  have hθ' : ∀ i ∈ J, ∑ j, C.fixCoef (kap β) i j * w j ≤ (12 * Real.tanh (kap β) * s) * w i := by
    intro i hi
    calc ∑ j, C.fixCoef (kap β) i j * w j ≤ ∑ j, C.fixCoef (kap β) i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : C.fixCoef (kap β) i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, C.fixCoef (kap β) i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (12 * Real.tanh (kap β)) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_fixCoef_le C hsz (kap_nonneg hβ) (hJI i hi) (hJF i hi))
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (12 * Real.tanh (kap β) * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG UGroup.su2) (C.fixK β i) i g x ∂μ₂ = ∫ x, g x ∂μ₂ :=
    fun i hi g hg => C.fix_invariant β (hJF i hi) _ (fun f hf => ym_invariant i hf) hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG UGroup.su2) (C.fixK β i) i g x ∂ν = ∫ x, g x ∂ν :=
    fun i hi g hg => C.fix_invariant β (hJF i hi) _ (fun f hf =>
      slab_invariant hβ hRL hL1 hS1 _ (by rw [hkk]; exact (hJI i hi 0).1)
        (by rw [hkk]; exact (hJI i hi 0).2) hf) hg
  -- the observable, read off the frozen configuration
  let g₀ : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ := fun U => plaqTerm (C.freeze U) p₀
  have hg : Continuous g₀ := (continuous_plaqTerm p₀).comp C.continuous_freeze
  have hgf : ∀ U, g₀ (C.gfix U) = plaqTerm U p₀ := fun U => by
    show plaqTerm (C.freeze (C.gfix U)) p₀ = _
    rw [C.freeze_gfix, C.plaqTerm_gfix]
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : LipBound dq g₀ δ := by
    intro x j t
    show |plaqTerm (C.freeze (update x j t)) p₀ - plaqTerm (C.freeze x) p₀| ≤ δ j * dq t (x j)
    by_cases hF : C.Frozen j
    · rw [C.freeze_update_frozen x hF, sub_self, abs_zero]
      exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
    · rw [C.freeze_update x hF]
      by_cases hj : j ∈ plaqSupp p₀
      · simp only [δ, if_pos (And.intro hj hF), one_mul]
        have h := plaqTerm_lip (rt_shift_ne hT2 hS1) p₀ (C.freeze x) hj t
        have e : C.freeze x j = x j := by simp [Coord.freeze, hF]
        rwa [e] at h
      · rw [plaqTerm_update_of_not_mem p₀ _ j t hj, sub_self, abs_zero]
        exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
  have key := compare_metric (d := dq) (k := fun i => C.fixK (G := UGroup.su2) β i)
    (c := C.fixCoef (kap β)) (θ := 12 * Real.tanh (kap β) * s) dq_le_two
    (haarG UGroup.su2) hJ hK (by rw [hκ]; exact hθ) hθ' hwpos hwb μ₂ ν hμ hν hg hδ0 hosc
  have hμg : ∫ x, g₀ x ∂μ₂ = ∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
  have hνg : ∫ x, g₀ x ∂ν
      = ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable
      (continuous_plaqTerm p₀).aestronglyMeasurable]
    congr 1; funext U
    rw [← plaqTerm_pullback cov_shift]
    apply plaqTerm_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by
      rw [hkk]; rcases hk0 ℓ hℓ 0 with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hμg, hνg] at key
  refine key.trans ?_
  have hP : Phi w δ ≤ 4 * (s⁻¹) ^ (R - 1) := by
    unfold Phi
    rw [← Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
      (fun j _ hj => by simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ _ => hj h.1), mul_zero])]
    calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * 1 := by
          apply Finset.sum_le_sum; intro j hj
          by_cases hF : C.Frozen j
          · simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ ¬ C.Frozen j => h.2 hF), mul_zero]
            positivity
          · simp only [δ, if_pos (And.intro hj hF), w, if_neg hF]
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            apply pow_le_pow_of_le_one hsinv0.le hsinv1
            unfold depth
            apply Finset.le_inf'
            intro μ _
            unfold dep
            rcases hk0 j hj μ with h | h <;> rw [h] <;> omega
      _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((s⁻¹) ^ (R - 1) * 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_plaqSupp_le p₀
      _ = 4 * (s⁻¹) ^ (R - 1) := by ring
  linarith

end YangMills.TrackD
