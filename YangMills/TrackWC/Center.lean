import YangMills.TrackWC.Local

/-!
# Track WC, part 11: the sixteen central backgrounds

Flipping the sign of all links that wrap in one direction leaves the action invariant. Almost every `h` has all
`h μ` in the upper or the lower half sphere, so the partition function is `16` times the integral over `h μ` in the
upper half sphere (`Zl_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem exists_mo : ∃ u : S2, qt u = -1 := exists_qt (by rw [norm_neg, norm_one])
/-- The element `-1`. -/
def mo : S2 := exists_mo.choose
theorem qt_mo : qt mo = -1 := exists_mo.choose_spec

theorem c4_mo_mul (u : S2) : c4 (mo * u) = -c4 u := by
  apply toH.injective
  rw [toH_c4, qt_mul, qt_mo, map_neg, toH_c4, neg_one_mul]

theorem continuous_En : Continuous (En : Cf N → ℝ) := by
  have h := fun ℓ : Link (QTorus N) => continuous_qt.comp (continuous_apply (A := fun _ => S2) ℓ)
  unfold En Fp
  exact continuous_finsetSum _ fun p _ => (((h _).mul (h _)).sub ((h _).mul (h _))).norm.pow 2

variable (N) in
/-- The integral over the free links. -/
def G0 (β : ℝ) (h : Fin 4 → S2) : ℝ≥0∞ :=
  ∫⁻ v : Off N → S2, ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig)

variable (N) in
/-- The partition function in the axial gauge. -/
def Zl (β : ℝ) : ℝ≥0∞ := ∫⁻ h, G0 N β h ∂(Measure.pi fun _ => sig)

theorem measurable_exEn (β : ℝ) : Measurable fun U : Cf N => ex (-(β / 2 * En U)) :=
  measurable_ex.comp (continuous_En.measurable.const_mul _).neg

theorem measurable_exEn' (β : ℝ) :
    Measurable fun p : (Fin 4 → S2) × (Off N → S2) => ex (-(β / 2 * En (cfg 1 p.1 p.2))) :=
  (measurable_exEn β).comp (measurable_cfg 1)

theorem measurable_G0 (β : ℝ) : Measurable (G0 N β) :=
  Measurable.lintegral_prod_right' (measurable_exEn' β)

/-- Central element: `1` or `-1`. -/
def sg (s : Finset (Fin 4)) (μ : Fin 4) : S2 := if μ ∈ s then 1 else mo

theorem sg_central (s : Finset (Fin 4)) (μ : Fin 4) (q : ℍ[ℝ]) : qt (sg s μ) * q = q * qt (sg s μ) := by
  unfold sg; split_ifs
  · rw [qt_one, one_mul, mul_one]
  · rw [qt_mo]; simp

theorem En_flip (s : Finset (Fin 4)) (U : Cf N) : En (fun ℓ => rf 1 (sg s) ℓ * U ℓ) = En U := by
  have hc : ∀ (ℓ : Link (QTorus N)) (q : ℍ[ℝ]), qt (rf 1 (sg s) ℓ) * q = q * qt (rf 1 (sg s) ℓ) := fun ℓ q => by
    unfold rf; split_ifs
    · exact sg_central s _ q
    · rw [qt_one, one_mul, mul_one]
  unfold En
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : Fp (fun ℓ => rf 1 (sg s) ℓ * U ℓ) p = qt (rf 1 (sg s) (la p)) * (qt (rf 1 (sg s) (ld p)) * Fp U p) := by
    unfold Fp
    simp only [qt_mul, rf_lb, rf_lc]
    have h1 := hc (la p)
    have h2 := hc (ld p)
    generalize qt (rf 1 (sg s) (la p)) = A at h1 ⊢
    generalize qt (rf 1 (sg s) (ld p)) = B at h2 ⊢
    generalize qt (U (la p)) = a
    generalize qt (U (lb p)) = b
    generalize qt (U (lc p)) = c
    generalize qt (U (ld p)) = d
    have e1 : A * a * (B * b) = A * (B * (a * b)) := by
      rw [mul_assoc, ← mul_assoc a B b, ← h2 a, mul_assoc B a b]
    have e2 : B * d * (A * c) = A * (B * (d * c)) := by
      rw [mul_assoc, ← mul_assoc d A c, ← h1 d, mul_assoc A d c, ← mul_assoc B A, ← h1 B, mul_assoc A B]
    rw [e1, e2, mul_sub, mul_sub]
  rw [e, norm_qt_mul, norm_qt_mul]

theorem cfg_flip (s : Finset (Fin 4)) (h : Fin 4 → S2) (v : Off N → S2) :
    (cfg 1 (fun μ => sg s μ * h μ) fun ℓ : Off N => rf 1 (sg s) ℓ.1 * v ℓ * 1) =
      fun ℓ => rf 1 (sg s) ℓ * cfg 1 h v ℓ := by
  funext ℓ
  by_cases ht : Tree ℓ
  · rw [cfg_tree _ _ _ ht, cfg_tree _ _ _ ht, rf, if_neg ht.not_wrap, one_mul]
  · by_cases hs : Spec ℓ
    · rw [cfg_spec _ _ _ hs, cfg_spec _ _ _ hs, rf, if_pos hs.wrap]
    · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩, cfg_off _ _ _ ⟨ℓ, ht, hs⟩, mul_one]

theorem measurable_exEn_right (β : ℝ) (h : Fin 4 → S2) :
    Measurable fun v : Off N → S2 => ex (-(β / 2 * En (cfg 1 h v))) := by
  have h1 : Measurable fun v : Off N → S2 => cfg 1 h v := by
    refine measurable_pi_lambda _ fun ℓ => ?_
    unfold cfg
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact measurable_pi_apply _
  exact (measurable_exEn β).comp h1

theorem G0_flip (β : ℝ) (s : Finset (Fin 4)) (h : Fin 4 → S2) : G0 N β (fun μ => sg s μ * h μ) = G0 N β h := by
  have ht := lintegral_translate (G := UGroup.su2) (measurable_exEn_right (N := N) β fun μ => sg s μ * h μ)
    (fun ℓ => rf 1 (sg s) ℓ.1) fun _ => 1
  refine ht.symm.trans (lintegral_congr fun v => ?_)
  have e := cfg_flip s h v
  have e2 : En (cfg 1 (fun μ => sg s μ * h μ) fun ℓ : Off N => rf 1 (sg s) ℓ.1 * v ℓ * 1) = En (cfg 1 h v) := by
    rw [e]; exact En_flip s _
  exact congrArg (fun x => ex (-(β / 2 * x))) e2

/-- Indicator of the upper half sphere. -/
def chi : S2 → ℝ≥0∞ := Up.indicator fun _ => 1

theorem measurable_chi : Measurable chi := measurable_const.indicator measurableSet_Up

theorem ae_fst_ne : ∀ᵐ u ∂sig, (c4 u).1 ≠ 0 := by
  have hS : MeasurableSet {u : S2 | (c4 u).1 = 0} :=
    (isClosed_eq (continuous_fst.comp continuous_c4) continuous_const).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← lintegral_indicator_one hS, lintegral_haar (measurable_one.indicator hS)]
  have h0 : ∀ᵐ x : X4, x.1 ≠ 0 := by
    have h1 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have h2 : ∀ᵐ x ∂((volume : Measure X4).restrict B4),
      ({u : S2 | (c4 u).1 = 0}.indicator (1 : S2 → ℝ≥0∞)) (prj x) = 0 := by
    filter_upwards [ae_restrict_of_ae h0] with x hx
    refine Set.indicator_of_notMem (fun h => ?_) _
    have hx0 : x ≠ 0 := fun e => hx (by rw [e]; rfl)
    have h3 : (c4 (prj x)).1 = 0 := h
    rw [c4_prj hx0] at h3
    have hn : 0 < n4 x := lt_of_le_of_ne (n4_nonneg _) fun e => hx0 (n4_eq_zero.1 e.symm)
    exact (mul_ne_zero (inv_pos.2 (Real.sqrt_pos.2 hn)).ne' hx) h3
  rw [lintegral_congr_ae h2]; simp

theorem chi_add {u : S2} (h : (c4 u).1 ≠ 0) : chi u + chi (mo * u) = 1 := by
  have h2 : mo * u ∈ Up ↔ (c4 u).1 < 0 := by
    show 0 < (c4 (mo * u)).1 ↔ _
    rw [c4_mo_mul]
    show 0 < -(c4 u).1 ↔ _
    exact neg_pos
  unfold chi
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [Set.indicator_of_notMem (show u ∉ Up from fun h' => lt_asymm h1 h'), Set.indicator_of_mem (h2.2 h1),
      zero_add]
  · rw [Set.indicator_of_mem (show u ∈ Up from h1), Set.indicator_of_notMem fun h' => lt_asymm h1 (h2.1 h'),
      add_zero]

/-- **Sixteen copies.** -/
theorem sixteen {F : (Fin 4 → S2) → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ s h, F (fun μ => sg s μ * h μ) = F h) :
    ∫⁻ h, F h ∂(Measure.pi fun _ => sig) =
      16 * ∫⁻ h in Set.univ.pi fun _ => Up, F h ∂(Measure.pi fun _ => sig) := by
  have hae : ∀ᵐ h ∂(Measure.pi fun _ : Fin 4 => sig), ∀ μ, (c4 (h μ)).1 ≠ 0 :=
    ae_all_iff.2 fun μ => (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => sig) μ).ae ae_fst_ne
  have hP : Measurable fun h : Fin 4 → S2 => (∏ μ, chi (h μ)) * F h :=
    (Finset.measurable_fun_prod _ fun μ _ => measurable_chi.comp (measurable_pi_apply μ)).mul hF
  have hterm : ∀ s : Finset (Fin 4), ∫⁻ h, (∏ μ, chi (sg s μ * h μ)) * F h ∂(Measure.pi fun _ => sig) =
      ∫⁻ h, (∏ μ, chi (h μ)) * F h ∂(Measure.pi fun _ => sig) := fun s => by
    have ht := lintegral_translate (G := UGroup.su2) hP (sg s) fun _ => 1
    refine Eq.trans (lintegral_congr fun h => ?_) ht
    simp only [mul_one, hs]
  have hexp : ∀ h : Fin 4 → S2, (∏ μ, (chi (h μ) + chi (mo * h μ))) =
      ∑ s : Finset (Fin 4), ∏ μ, chi (sg s μ * h μ) := fun h => by
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun μ hμ => ?_
      rw [sg, if_neg (Finset.mem_sdiff.1 hμ).2]
    · refine Finset.prod_congr rfl fun μ hμ => ?_
      rw [sg, if_pos hμ, one_mul]
  have hmt : ∀ s : Finset (Fin 4), Measurable fun h : Fin 4 → S2 => (∏ μ, chi (sg s μ * h μ)) * F h := fun s =>
    (Finset.measurable_fun_prod _ fun μ _ => measurable_chi.comp
      ((continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply μ))).mul hF
  have e1 : ∫⁻ h, F h ∂(Measure.pi fun _ => sig) =
      ∫⁻ h, ∑ s : Finset (Fin 4), (∏ μ, chi (sg s μ * h μ)) * F h ∂(Measure.pi fun _ => sig) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with h hh
    rw [← Finset.sum_mul, ← hexp, Finset.prod_congr rfl fun μ _ => chi_add (hh μ), Finset.prod_const_one, one_mul]
  rw [e1, lintegral_finsetSum _ fun s _ => hmt s, Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((2 ^ 4 : ℕ) : ℝ≥0∞) = 16 by norm_num]
  congr 1
  · have hS : MeasurableSet (Set.univ.pi fun _ : Fin 4 => Up) := MeasurableSet.univ_pi fun _ => measurableSet_Up
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun h => ?_
    by_cases hh : h ∈ Set.univ.pi fun _ : Fin 4 => Up
    · have hc : ∀ μ, chi (h μ) = 1 := fun μ => Set.indicator_of_mem (hh μ trivial) _
      rw [Set.indicator_of_mem hh]
      simp only [hc, Finset.prod_const_one, one_mul]
    · rw [Set.indicator_of_notMem hh]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hh
      obtain ⟨μ, hμ⟩ := hh
      rw [Finset.prod_eq_zero (Finset.mem_univ μ) (Set.indicator_of_notMem hμ _), zero_mul]

variable (N) in
/-- The part with all `h μ` in the upper half sphere. -/
def Zup (β : ℝ) : ℝ≥0∞ := ∫⁻ h in Set.univ.pi fun _ => Up, G0 N β h ∂(Measure.pi fun _ => sig)

theorem Zl_eq (β : ℝ) : Zl N β = 16 * Zup N β := sixteen (measurable_G0 β) (G0_flip β)

/-- The partition function. -/
theorem partition_eq (β : ℝ) :
    ∫⁻ U : Cf N, ENNReal.ofReal (boltz β U) ∂haarConfigG UGroup.su2 (Site := QTorus N) = Zl N β := by
  have hb : ∀ U : Cf N, ENNReal.ofReal (boltz β U) = ex (-(β / 2 * En U)) := fun U =>
    congrArg ENNReal.ofReal (boltz_eq β U)
  have hG : ∀ (g : GaugeTransformation UGroup.su2 (QTorus N)) (U : Cf N),
      ENNReal.ofReal (boltz β (gaugeAction g U)) = ENNReal.ofReal (boltz β U) := fun g U =>
    congrArg ENNReal.ofReal (boltz_gauge β g U)
  have hm : Measurable fun U : Cf N => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  refine (lintegral_gauge hm hG).trans ?_
  exact lintegral_congr fun h => lintegral_congr fun v => hb _

end YangMills.TrackWC
