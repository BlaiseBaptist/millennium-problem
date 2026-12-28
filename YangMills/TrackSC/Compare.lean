import YangMills.TrackSC.Obs
import YangMills.TrackCA.Compare

/-!
# Track SC (11): plaquette comparison for SU(2) up to `β = 2/5`

The torus `2L` and the torus `L` give a plaquette the same mean up to `288 s^{-(R-3)}`, for
`s² · 0.9983 < 1`. The outline follows `TrackCA.plaq_compare_su2`, and through it
`Dob.Slab.plaq_compare` (vendor, MIT, José Cláudio da Silva Junior). The kernels, the measures and
the observable are those with the B-links integrated out.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackSC

open TrackD Dob Dob.Wilson Dob.Geom Dob.Slab YangMills.TrackC

section

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}

/-- Links at distance two from the boundary of the box. -/
def Inside2 (C : Coord (RTorus T S)) (R : ℕ) (ℓ : Link (RTorus T S)) : Prop :=
  ∀ μ, 2 ≤ C.c μ ℓ.site ∧ C.c μ ℓ.site ≤ 2 * R - 2

variable {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ)
include hsz

theorem nw_of_inside {i : Link (RTorus T S)} (hi : Inside C R i) {p : Plaquette (RTorus T S)}
    (hp : p ∈ Pl i) : NW C p := fun μ => (inside_plaq C hsz hi (mem_Pl.1 hp) μ).1

theorem inside_bl {i : Link (RTorus T S)} (hi : Inside2 C R i) {p : Plaquette (RTorus T S)}
    (hp : p ∈ Pl i) : Inside C R i ∧ NW C p ∧ Inside C R (bl C p) := by
  have h1 : Inside C R i := fun μ => by have := hi μ; omega
  have h2 := nw_of_inside hsz h1 hp
  refine ⟨h1, h2, fun μ => ?_⟩
  have h3 := inside_neighbor C hsz h1 (mem_Pl.1 hp) (bl_spec C h2).1 μ
  have := hi μ; omega

theorem good_of_inside2 {i : Link (RTorus T S)} (hi : Inside2 C R i) (hF : ¬ C.Frozen i)
    (hB : ¬ IsB C i) : Good C i :=
  ⟨hF, hB, fun _ hp => (inside_bl hsz hi hp).2.1,
    fun _ hp _ hp' => nw_of_inside hsz (inside_bl hsz hi hp).2.2 hp'⟩

end

/-- Invariance of the measure with frozen links and B-links set to `1`. -/
theorem kill_gfix_invariant {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {C : Coord (RTorus T S)} {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ}
    (ρ : Measure (GaugeConfig UGroup.su2 (RTorus T S))) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus T S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂ρ = ∫ U, g U ∂ρ)
    {i : Link (RTorus T S)} (hi : Inside2 C R i) (hF : ¬ C.Frozen i) (hB : ¬ IsB C i)
    {g : GaugeConfig UGroup.su2 (RTorus T S) → ℝ} (cg : Continuous g) :
    ∫ x, Kop sig (nk sig (mw C β i) i) i g x ∂((ρ.map (C.gfix (G := UGroup.su2))).map (kill C))
      = ∫ x, g x ∂((ρ.map (C.gfix (G := UGroup.su2))).map (kill C)) := by
  have hg := good_of_inside2 hsz hi hF hB
  refine hg.mw_invariant _ (fun j hj f cf => ?_) cg
  have hj2 : ¬ C.Frozen j ∧ Inside C R j := by
    rcases Finset.mem_insert.1 hj with rfl | h
    · exact ⟨hF, fun μ => by have := hi μ; omega⟩
    · refine ⟨(hg.BB_spec j h).2.1, ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact (inside_bl hsz hi hp).2.2
  exact C.fix_invariant β hj2.1 ρ (hρ j hj2.2) cf

/-- The averaged plaquette has the mean of the plaquette. -/
theorem int_g1 {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {C : Coord (RTorus T S)} {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ}
    (ρ : Measure (GaugeConfig UGroup.su2 (RTorus T S))) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus T S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂ρ = ∫ U, g U ∂ρ)
    {p₀ : Plaquette (RTorus T S)} (h0 : NW C p₀) (hb : Inside C R (bl C p₀)) :
    ∫ x, g1 C β p₀ x ∂((ρ.map (C.gfix (G := UGroup.su2))).map (kill C)) = ∫ U, plaqTerm U p₀ ∂ρ := by
  have h1 : ∀ p ∈ Pl (bl C p₀), NW C p := fun p hp => nw_of_inside hsz hb hp
  have cg := continuous_g1 (β := β) h0 h1
  have c0 : Continuous fun U : GaugeConfig UGroup.su2 (RTorus T S) => plaqTerm (C.freeze U) p₀ :=
    (continuous_plaqTerm p₀).comp C.continuous_freeze
  have hF : ¬ C.Frozen (bl C p₀) := fun h => not_isB_of_frozen C h (bl_spec C h0).2.1
  rw [integral_map continuous_kill.measurable.aemeasurable cg.aestronglyMeasurable]
  simp only [blind_kill (C := C) (h := g1 C β p₀)
    (fun b hb' x t => g1_blind h0 h1 (Or.inr hb') x t)]
  simp only [← Kop_g0 (β := β) h0 h1]
  rw [C.fix_invariant β hF ρ (hρ _ hb) c0,
    integral_map C.continuous_gfix.measurable.aemeasurable c0.aestronglyMeasurable]
  congr 1; funext U
  rw [C.freeze_gfix, C.plaqTerm_gfix]

set_option maxHeartbeats 1000000 in
/-- **Comparison of the two tori for `β ≤ 2/5`.** -/
theorem plaq_compare_two_fifths {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β s : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) (hs : 1 ≤ s) (hθ : 0.9983 * s ^ 2 < 1)
    {R : ℕ} (hR : 3 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β)|
      ≤ 288 * (s⁻¹) ^ (R - 3) := by
  classical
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
  have hN0 : NW C p₀ := fun μ => by have := hc0 μ; have := hsz μ; omega
  have hbI : Inside C R (bl C p₀) := fun μ => by
    have := hk0 _ (bl_spec C hN0).1 μ; omega
  have hN1 : ∀ p ∈ Pl (bl C p₀), NW C p := fun p hp => nw_of_inside hsz hbI hp
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => Inside2 C R ℓ ∧ ¬ C.Frozen ℓ ∧ ¬ IsB C ℓ
  have hJ' : ∀ i ∈ J, Inside2 C R i ∧ ¬ C.Frozen i ∧ ¬ IsB C i := fun i hi =>
    (Finset.mem_filter.mp hi).2
  have hJG : ∀ i ∈ J, Good C i := fun i hi =>
    good_of_inside2 hsz (hJ' i hi).1 (hJ' i hi).2.1 (hJ' i hi).2.2
  let w : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if C.Frozen ℓ ∨ IsB C ℓ then 1 else (s⁻¹) ^ (depth C R ℓ.site - 1)
  let δ : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if (∃ p ∈ Pl (bl C p₀), ℓ ∈ plaqSupp p) ∧ ¬ (C.Frozen ℓ ∨ IsB C ℓ) then 6 else 0
  let ν₀ := (ymMeasureG UGroup.su2 (Site := RTorus L S) β).map (slabMap (G := UGroup.su2) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hgm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)),
      AEMeasurable (C.gfix (G := UGroup.su2)) ρ := fun ρ => C.continuous_gfix.measurable.aemeasurable
  have hkm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)), AEMeasurable (kill C) ρ :=
    fun ρ => continuous_kill.measurable.aemeasurable
  let μ₂ := ((ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β).map (C.gfix (G := UGroup.su2))).map (kill C)
  let ν := (ν₀.map (C.gfix (G := UGroup.su2))).map (kill C)
  haveI := Measure.isProbabilityMeasure_map (hgm (ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β))
  haveI := Measure.isProbabilityMeasure_map (hgm ν₀)
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hkm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hkm _)
  have hJ : J.Nonempty := by
    obtain ⟨d, h1, h2⟩ : ∃ d : Fin 4, C.dirAt p₀.site ≠ d ∧ patB (C.par p₀.site) ≠ d := by
      generalize C.dirAt p₀.site = a
      generalize patB (C.par p₀.site) = b
      revert a b; decide
    refine ⟨⟨p₀.site, d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun μ => ?_, fun h => h1 h.1, h2⟩⟩
    have := hc0 μ
    show 2 ≤ C.c μ p₀.site ∧ C.c μ p₀.site ≤ 2 * R - 2
    omega
  have hK := kerDataW hβ hβ1 J hJG
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact one_pos
    · exact pow_pos hsinv0 _
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [w]
    split_ifs with hF
    · exact le_rfl
    · have hI : ¬ Inside2 C R j := fun h => hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h, fun h => hF (Or.inl h), fun h => hF (Or.inr h)⟩)
      unfold Inside2 at hI
      push Not at hI
      obtain ⟨μ, hμ⟩ := hI
      have h0 : dep R (C.c μ j.site) ≤ 1 := by
        unfold dep
        by_cases h1 : 2 ≤ C.c μ j.site
        · have := hμ h1; omega
        · omega
      have : depth C R j.site - 1 = 0 := by
        have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ j.site)) (Finset.mem_univ μ)
        unfold depth; omega
      rw [this, pow_zero]
  have hstep : ∀ i ∈ J, ∀ j, coefB C β i j ≠ 0 → w j ≤ s ^ 2 * w i := by
    intro i hi j hc
    obtain ⟨hjF, hjB, p, hp, p', hp', hj⟩ := of_coefB_ne (hJG i hi) hc
    obtain ⟨hi1, hi2, hi3⟩ := hJ' i hi
    simp only [w, if_neg (not_or.2 ⟨hjF, hjB⟩), if_neg (not_or.2 ⟨hi2, hi3⟩)]
    obtain ⟨hI, hNp, hbI'⟩ := inside_bl hsz hi1 hp
    have hd : depth C R i.site ≤ depth C R j.site + 2 := by
      obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun μ : Fin 4 => dep R (C.c μ j.site))
      have h1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
      have h2 := inside_neighbor C hsz hI (mem_Pl.1 hp) (bl_spec C hNp).1 μ
      have h4 := inside_neighbor C hsz hbI' (mem_Pl.1 hp') hj μ
      have h3 : dep R (C.c μ i.site) ≤ dep R (C.c μ j.site) + 2 := by unfold dep; omega
      unfold depth; rw [hμ]; exact h1.trans h3
    calc (s⁻¹) ^ (depth C R j.site - 1) = s ^ 2 * (s⁻¹) ^ (depth C R j.site - 1 + 2) := by
          rw [pow_add]; field_simp
      _ ≤ s ^ 2 * (s⁻¹) ^ (depth C R i.site - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)) (by positivity)
  have hθ' : ∀ i ∈ J, ∑ j, coefB C β i j * w j ≤ (0.9983 * s ^ 2) * w i := by
    intro i hi
    calc ∑ j, coefB C β i j * w j ≤ ∑ j, coefB C β i j * (s ^ 2 * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : coefB C β i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, coefB C β i j) * (s ^ 2 * w i) := by rw [Finset.sum_mul]
      _ ≤ 0.9983 * (s ^ 2 * w i) :=
          mul_le_mul_of_nonneg_right (sum_coefB_le hβ hβ1 (hJG i hi))
            (mul_nonneg (by positivity) (hwpos i).le)
      _ = (0.9983 * s ^ 2) * w i := by ring
  have hμ1 : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
        = ∫ U, g U ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) :=
    fun j _ g hg => ym_invariant j hg
  have hν1 : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂ν₀ = ∫ U, g U ∂ν₀ :=
    fun j hj g hg => slab_invariant hβ hRL hL1 hS1 _ (by rw [hkk]; exact (hj 0).1)
        (by rw [hkk]; exact (hj 0).2) hg
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : LipBound dq (g1 C β p₀) δ := by
    intro x j t
    by_cases hF : C.Frozen j ∨ IsB C j
    · rw [g1_blind hN0 hN1 hF, sub_self, abs_zero]
      exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
    · refine (g1_lip hN0 hN1 hβ hβ1 (fun h => hF (Or.inl h)) (fun h => hF (Or.inr h)) x t).trans
        (le_of_eq ?_)
      simp only [δ, hF, not_false_iff, and_true]
  have key := compare_metric (d := dq) (k := fun i => nk sig (mw C β i) i)
    (c := coefB C β) (θ := 0.9983 * s ^ 2) dq_le_two sig hJ hK hθ hθ' hwpos hwb μ₂ ν
    (fun i hi g hg => kill_gfix_invariant hsz _ hμ1 (hJ' i hi).1 (hJ' i hi).2.1 (hJ' i hi).2.2 hg)
    (fun i hi g hg => kill_gfix_invariant hsz _ hν1 (hJ' i hi).1 (hJ' i hi).2.1 (hJ' i hi).2.2 hg)
    (continuous_g1 hN0 hN1) hδ0 hosc
  have hμg : ∫ x, g1 C β p₀ x ∂μ₂
      = ∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) :=
    int_g1 hsz _ hμ1 hN0 hbI
  have hνg : ∫ x, g1 C β p₀ x ∂ν
      = ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β) := by
    rw [show ∫ x, g1 C β p₀ x ∂ν = ∫ U, plaqTerm U p₀ ∂ν₀ from int_g1 hsz _ hν1 hN0 hbI]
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
  have hP : Phi w δ ≤ 144 * (s⁻¹) ^ (R - 3) := by
    set N := (Pl (bl C p₀)).biUnion plaqSupp with hN
    have hcard : N.card ≤ 24 := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ p ∈ Pl (bl C p₀), 4 := Finset.sum_le_sum fun p _ => card_plaqSupp_le p
        _ ≤ 24 := by rw [Finset.sum_const, smul_eq_mul]; have := card_Pl (bl C p₀); omega
    unfold Phi
    rw [← Finset.sum_subset (Finset.subset_univ N) (f := fun j => w j * δ j)
      (fun j _ hj => by
        have : ¬ ∃ p ∈ Pl (bl C p₀), j ∈ plaqSupp p := by simpa [hN] using hj
        simp only [δ, this, false_and, if_false, mul_zero])]
    calc ∑ j ∈ N, w j * δ j ≤ ∑ j ∈ N, (s⁻¹) ^ (R - 3) * 6 := by
          apply Finset.sum_le_sum; intro j hj
          by_cases hF : C.Frozen j ∨ IsB C j
          · simp only [δ, hF, not_true_eq_false, and_false, if_false, mul_zero]; positivity
          · obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.1 hj
            have hδ : δ j ≤ 6 := by simp only [δ]; split_ifs <;> norm_num
            have hw : w j ≤ (s⁻¹) ^ (R - 3) := by
              simp only [w, if_neg hF]
              apply pow_le_pow_of_le_one hsinv0.le hsinv1
              have : R - 2 ≤ depth C R j.site := by
                unfold depth
                apply Finset.le_inf'
                intro μ _
                have h1 := hk0 _ (bl_spec C hN0).1 μ
                have h2 := inside_neighbor C hsz hbI (mem_Pl.1 hp) hjp μ
                unfold dep; omega
              omega
            exact mul_le_mul hw hδ (hδ0 j) (by positivity)
      _ = N.card * ((s⁻¹) ^ (R - 3) * 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 24 * ((s⁻¹) ^ (R - 3) * 6) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = 144 * (s⁻¹) ^ (R - 3) := by ring
  linarith

end YangMills.TrackSC
