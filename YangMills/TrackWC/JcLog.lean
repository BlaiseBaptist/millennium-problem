import YangMills.TrackWC.Diverge

/-!
# Track WC, part 28: explicit bounds for the integral over the constant modes

`Jc_log`: `β³ Jc N β 1 ≥ c log β`. `Jc_far_q`: the part with some `|h μ| ≥ ρ` is at most `C / (ρ⁶ β³)`. The constants
depend on the box only through `Wh`, so only through its shape.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Away from the singular point**, with the dependence on the radius. -/
theorem Jc_far_q : ∃ C : ℝ, 0 < C ∧ ∀ ρ₁ β : ℝ, 0 < ρ₁ → 0 < β →
    ∫⁻ h in Rg 1 \ Rg ρ₁, ex (-(β / 2 * Wh N h)) ≤ ENNReal.ofReal (C / (ρ₁ ^ 6 * β ^ 3)) := by
  obtain ⟨w, hw, hW⟩ := Wh_ge (N := N)
  refine ⟨4 * (2 ^ 3 * (2 * (3 * Real.pi / (4 * (w / 2)))) ^ 3), by positivity, fun ρ₁ β h1 hβ => ?_⟩
  obtain ⟨ρ₂, hρ₂⟩ : ∃ r : ℝ, r = 1 := ⟨1, rfl⟩
  have h2 : 0 < ρ₂ := by rw [hρ₂]; exact one_pos
  rw [← hρ₂]
  set m : Measure V3 := volume.restrict (Cube ρ₂) with hm
  have hS : MeasurableSet {x : V3 | ρ₁ ^ 2 ≤ nsq x} :=
    (isClosed_le continuous_const continuous_nsq).measurableSet
  have hb : 0 < β * (w / 2) := by positivity
  have hvol : m Set.univ = ENNReal.ofReal ((2 * ρ₂) ^ 3) := by
    have : Cube ρ₂ = Set.univ.pi fun _ : Fin 3 => Set.Icc (-ρ₂) ρ₂ := by
      ext x; simp only [Cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, abs_le, Set.mem_Icc]
    rw [hm, Measure.restrict_apply_univ, this, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]; congr 2; ring
  have h3 := far_four m (c := fun a x => β * (w / 2) * nsq (cv a x))
    (((continuous_nsq.comp continuous_cv).measurable).const_mul _)
    (fun a x => by rw [cv_swap]) (fun _ _ => mul_nonneg hb.le (nsq_nonneg _))
    hS (κ := ENNReal.ofReal (2 * ρ₂) * ENNReal.ofReal (3 * Real.pi / (4 * (β * (w / 2)) * ρ₁ ^ 2)))
    (fun a ha => by
      rw [hm, ← lintegral_indicator (measurableSet_Cube _)]
      exact one_comm hb (by positivity) ha)
  have hpi : (Measure.pi fun _ : Fin 4 => m) =
      (volume : Measure (Fin 4 → V3)).restrict (Set.univ.pi fun _ => Cube ρ₂) := by
    exact (Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure V3)) fun _ => Cube ρ₂).symm
  have hsub : Rg ρ₂ \ Rg ρ₁ ⊆ Set.univ.pi fun _ => Cube ρ₂ := fun h hh μ _ i => by
    have h4 := hh.1 μ
    have h5 : h μ i ^ 2 ≤ nsq (h μ) := Finset.single_le_sum (f := fun i => h μ i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (h5.trans h4.le) h2.le
  have hmeas := (measurableSet_Rg ρ₂).diff (measurableSet_Rg ρ₁)
  rw [← Measure.restrict_restrict_of_subset hsub, ← hpi, ← lintegral_indicator hmeas]
  refine (lintegral_mono fun h => ?_).trans (h3.trans (le_of_eq ?_))
  · by_cases hh : h ∈ Rg ρ₂ \ Rg ρ₁
    · have h6 : h ∈ {h : Fin 4 → V3 | ∃ μ, h μ ∈ {x : V3 | ρ₁ ^ 2 ≤ nsq x}} := by
        have := hh.2
        simp only [Rg, Set.mem_setOf_eq, not_forall, not_lt] at this
        exact this
      rw [Set.indicator_of_mem hh, Set.indicator_of_mem h6]
      refine ex_mono (neg_le_neg ?_)
      rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (hW h) (by linarith : 0 ≤ β / 2)
      linarith
    · rw [Set.indicator_of_notMem hh]; exact zero_le
  · rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hρ₂]; field_simp

/-- The cone, cut off at `r`. -/
def Cr (r : ℝ) : Set V3 := {a | a 0 ∈ Set.Icc 1 r ∧ ∀ j : Fin 2, a j.succ ∈ Set.Icc (-(a 0)) (a 0)}

theorem cone_log {r : ℝ} (hr : 1 ≤ r) :
    ENNReal.ofReal (256 * Real.log r) ≤ ∫⁻ a : V3, ind (Cr r) a * ENNReal.ofReal (4 / a 0) ^ 3 := by
  have hg : Measurable fun t : ℝ => ENNReal.ofReal (4 / t) ^ 3 := by fun_prop
  have h := vol_slabs (S := Set.Icc 1 r) measurableSet_Icc (c := fun _ _ => 0) (fun _ => measurable_const)
    (r := fun t => t) measurable_id hg
  simp only [sub_zero] at h
  refine le_trans ?_ h.ge
  have hi : IntegrableOn (fun t : ℝ => 256 * t⁻¹) (Set.Icc 1 r) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')
  have e : ∫ t in Set.Icc 1 r, 256 * t⁻¹ = 256 * Real.log r := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      integral_inv_of_pos one_pos (by linarith), div_one]
  rw [← e, ofReal_integral_eq_lintegral_ofReal hi]
  · refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h0 : 0 < t := by linarith [ht.1]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    have h0 : 0 < t := by linarith [ht.1]
    show 0 ≤ 256 * t⁻¹
    positivity

theorem nsq_Tb {a x : V3} {r : ℝ} (ha : a ∈ Cn) (har : a 0 ≤ r) (hx : x ∈ Tb a) : nsq x < (4 * r) ^ 2 := by
  have h1 : (1 : ℝ) ≤ a 0 := ha.1
  have h0 : 0 < a 0 := by linarith
  have hd1 : 1 / a 0 ≤ a 0 := by rw [div_le_iff₀ h0]; nlinarith
  have x0 : |x 0| ≤ a 0 := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
  have hj : ∀ j : Fin 2, x j.succ ^ 2 ≤ (2 * a 0) ^ 2 := fun j => by
    have r1 : |a j.succ / a 0| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0]; exact abs_le.2 (ha.2 j)
    have e1 := abs_le.2 (hx.2 j)
    have e2 : |x 0 * (a j.succ / a 0)| ≤ a 0 := by
      rw [abs_mul]
      calc _ ≤ a 0 * 1 := mul_le_mul x0 r1 (abs_nonneg _) h0.le
        _ = _ := mul_one _
    have e3 := abs_le.1 e1
    have e4 := abs_le.1 e2
    exact sq_le_sq' (by linarith [e3.1, e4.1]) (by linarith [e3.2, e4.2])
  have j0 := hj 0
  have j1 := hj 1
  have k0 : x 0 ^ 2 ≤ a 0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x0 2
  have e : nsq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [nsq, Fin.sum_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at j0 j1
  rw [e]
  nlinarith

theorem Jc_one_log : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (c * Real.log r) ≤ Jc N 1 (4 * r) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a ∈ Cn, ∀ h : Fin 4 → V3, (∀ μ, h μ ∈ Tb a) → Wh N h ≤ C := by
    refine ⟨∑ p : YangMillsMassGap.G5A.Plaquette (YangMillsMassGap.R5.QTorus N),
      ph N p.dir1 p.dir2 ^ 2 * 176, fun a ha h hh => ?_⟩
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (cv_Tb ha (hh _) (hh _)) (sq_nonneg _)
  refine ⟨Real.exp (-(1 / 2 * C)) * 256, by positivity, fun r hr => ?_⟩
  have hF : Measurable ((Rg (4 * r)).indicator fun h => ex (-(1 / 2 * Wh N h))) :=
    (measurable_exW 1).indicator (measurableSet_Rg _)
  have hv := lintegral_insertNth (volume : Measure V3) (0 : Fin 4) hF
  rw [← volume_pi] at hv
  rw [Jc, ← lintegral_indicator (measurableSet_Rg _), hv]
  have key : ∀ a : V3, ex (-(1 / 2 * C)) * (ind (Cr r) a * ENNReal.ofReal (4 / a 0) ^ 3) ≤
      ∫⁻ w : Fin 3 → V3, (Rg (4 * r)).indicator (fun h => ex (-(1 / 2 * Wh N h))) ((0 : Fin 4).insertNth a w)
        ∂(Measure.pi fun _ => volume) := fun a => by
    by_cases har : a ∈ Cr r
    · have ha : a ∈ Cn := ⟨har.1.1, har.2⟩
      have hi : ind (Cr r) a = 1 := Set.indicator_of_mem har _
      have h1 := lintegral_pi_prod (ι := Fin 3) (volume : Measure V3) (f := fun _ => ind (Tb a))
        fun _ => measurable_ind (measurableSet_Tb a)
      simp only [vol_Tb ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      rw [hi, one_mul, ← h1, ← lintegral_const_mul' _ _ (ex_ne_top _)]
      refine lintegral_mono fun w => ?_
      by_cases hw : ∀ j, w j ∈ Tb a
      · have : ∏ j, ind (Tb a) (w j) = 1 := Finset.prod_eq_one fun j _ => Set.indicator_of_mem (hw j) _
        have hT : ∀ μ, ((0 : Fin 4).insertNth a w : Fin 4 → V3) μ ∈ Tb a := fun μ => by
          refine Fin.succAboveCases (0 : Fin 4) ?_ (fun j => ?_) μ
          · rw [Fin.insertNth_apply_same]; exact self_mem_Tb ha
          · rw [Fin.insertNth_apply_succAbove]; exact hw j
        dsimp only
        rw [this, mul_one, Set.indicator_of_mem (show _ ∈ Rg (4 * r) from fun μ => nsq_Tb ha har.1.2 (hT μ))]
        exact ex_mono (neg_le_neg (mul_le_mul_of_nonneg_left (hC a ha _ hT) (by norm_num)))
      · push Not at hw
        obtain ⟨j, hj⟩ := hw
        dsimp only
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _), mul_zero]
        exact zero_le
    · have hi : ind (Cr r) a = 0 := Set.indicator_of_notMem har _
      rw [hi]; simp
  refine le_trans ?_ (lintegral_mono key)
  rw [lintegral_const_mul' _ _ (ex_ne_top _), mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (cone_log hr) _

/-- **Logarithmic growth.** -/
theorem Jc_log : ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, Real.exp 16 ≤ β →
    ENNReal.ofReal (c * Real.log β / β ^ 3) ≤ Jc N β 1 := by
  obtain ⟨c, hc, h⟩ := Jc_one_log (N := N)
  refine ⟨c / 8, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := (Real.exp_pos _).trans_le hβ
  have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  set u := √(√β) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hβ0)
  have hu4 : u ^ 4 = β := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hβ0.le]
  have hlu : Real.log u = Real.log β / 4 := by
    have := congrArg Real.log hu4
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlr : Real.log (u / 4) = Real.log β / 4 - Real.log 4 := by
    rw [Real.log_div hu0.ne' (by norm_num), hlu]
  have hr : 1 ≤ u / 4 := by
    have h1 : 0 ≤ Real.log (u / 4) := by rw [hlr]; linarith
    by_contra hc
    exact absurd (Real.log_neg (by positivity) (not_le.1 hc)) (not_lt.2 h1)
  have h2 := h (u / 4) hr
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at h2
  have hs := Jc_scaling (N := N) (β := 1) (ρ := 1) hu0
  rw [mul_one, mul_one, hu4] at hs
  rw [hs]
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : u ^ 12 = β ^ 3 := by rw [← hu4]; ring
  rw [e, hlr, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

end YangMills.TrackWC
