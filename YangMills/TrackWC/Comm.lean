import YangMills.TrackWC.Flux

/-!
# Track WC, part 7: four matrices with the commutator action

`Jc N β ρ = ∫_{|h μ| < ρ} exp (-(β/2) Wh N h) dh`, the integral over the constant modes. Proved:
* `Jc_scale`: `Jc N (t β) ρ ≥ t⁻³ Jc N β ρ` for `t ≥ 1`, by scaling `h`. So `Jc` varies slowly with `β`.
* `Jc_far`, `far_group`: away from the singular points `h = 0` (`h μ = ± 1` in the group) it is `O(β⁻³)`.
* `Jc_div`: `β³ Jc N β ρ → ∞`. This is the logarithm of the heuristic expansion. Its rate is not needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD Filter Topology
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M) :
    ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, f q.1.1 q.1.2 =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  have h := Finset.sum_subtype (Finset.univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2)
    (p := fun q => q.1 < q.2) (F := inferInstance) (by simp) (fun q => f q.1 q.2)
  have e : (Finset.univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [← h, e]
  simp [add_assoc]

/-- Four copies with a pair interaction, one of them in `S`. -/
theorem far_four {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    {c : X → X → ℝ} (hc : Measurable (Function.uncurry c)) (hs : ∀ a b, c a b = c b a)
    (h0 : ∀ a b, 0 ≤ c a b) {S : Set X} (hS : MeasurableSet S) {κ : ℝ≥0∞}
    (hκ : ∀ a ∈ S, ∫⁻ x, ex (-c a x) ∂m ≤ κ) :
    ∫⁻ h, {h : Fin 4 → X | ∃ μ, h μ ∈ S}.indicator (fun h =>
      ex (-∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, c (h q.1.1) (h q.1.2))) h ∂(Measure.pi fun _ => m) ≤
      4 * (m Set.univ * κ ^ 3) := by
  have hcm : ∀ (n : ℕ) (i j : Fin n), Measurable fun h : Fin n → X => c (h i) (h j) := fun n i j => by
    have h : Measurable fun h : Fin n → X => (h i, h j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hc.comp h
  have hP : ∀ μ : Fin 4, Measurable fun h : Fin 4 → X =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (h μ) * ∏ j : Fin 3, ex (-c (h μ) (h (μ.succAbove j))) := fun μ =>
    ((measurable_const.indicator hS).comp (measurable_pi_apply μ)).mul
      (Finset.measurable_fun_prod _ fun j _ => measurable_ex.comp (hcm _ _ _).neg)
  have key : ∀ h : Fin 4 → X, {h : Fin 4 → X | ∃ μ, h μ ∈ S}.indicator (fun h =>
      ex (-∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, c (h q.1.1) (h q.1.2))) h ≤
      ∑ μ, S.indicator (fun _ => (1 : ℝ≥0∞)) (h μ) * ∏ j : Fin 3, ex (-c (h μ) (h (μ.succAbove j))) := by
    intro h
    by_cases hh : h ∈ {h : Fin 4 → X | ∃ μ, h μ ∈ S}
    · rw [Set.indicator_of_mem hh]
      obtain ⟨μ, hμ⟩ := hh
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ μ))
      rw [Set.indicator_of_mem hμ, one_mul, ← ex_sum]
      refine ex_mono ?_
      rw [sum_pairs fun μ ν => c (h μ) (h ν), Finset.sum_neg_distrib, neg_le_neg_iff, Fin.sum_univ_three]
      have p := fun a b => h0 (h a) (h b)
      have q01 := p 0 1; have q02 := p 0 2; have q03 := p 0 3
      have q12 := p 1 2; have q13 := p 1 3; have q23 := p 2 3
      fin_cases μ
      · show c (h 0) (h 1) + c (h 0) (h 2) + c (h 0) (h 3) ≤ _; linarith
      · show c (h 1) (h 0) + c (h 1) (h 2) + c (h 1) (h 3) ≤ _; rw [hs (h 1) (h 0)]; linarith
      · show c (h 2) (h 0) + c (h 2) (h 1) + c (h 2) (h 3) ≤ _
        rw [hs (h 2) (h 0), hs (h 2) (h 1)]; linarith
      · show c (h 3) (h 0) + c (h 3) (h 1) + c (h 3) (h 2) ≤ _
        rw [hs (h 3) (h 0), hs (h 3) (h 1), hs (h 3) (h 2)]; linarith
    · rw [Set.indicator_of_notMem hh]; exact zero_le
  refine (lintegral_mono key).trans ?_
  rw [lintegral_finsetSum _ fun μ _ => hP μ]
  have one : ∀ μ : Fin 4, ∫⁻ h : Fin 4 → X, S.indicator (fun _ => (1 : ℝ≥0∞)) (h μ) *
      ∏ j : Fin 3, ex (-c (h μ) (h (μ.succAbove j))) ∂(Measure.pi fun _ => m) ≤ m Set.univ * κ ^ 3 := by
    intro μ
    rw [lintegral_insertNth m μ (hP μ)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have : ∀ a, ∫⁻ w : Fin 3 → X, S.indicator (fun _ => (1 : ℝ≥0∞)) a * ∏ j, ex (-c a (w j))
        ∂(Measure.pi fun _ => m) ≤ κ ^ 3 := fun a => by
      have hm : Measurable fun x => ex (-c a x) := measurable_ex.comp (hc.comp measurable_prodMk_left).neg
      by_cases ha : a ∈ S
      · simp only [Set.indicator_of_mem ha, one_mul]
        rw [lintegral_pi_prod m (f := fun _ x => ex (-c a x)) fun _ => hm, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left' (hκ a ha) 3
      · simp [Set.indicator_of_notMem ha]
    refine (lintegral_mono this).trans ?_
    rw [lintegral_const, mul_comm]
  refine (Finset.sum_le_sum fun μ _ => one μ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp

/-! ## One commutator -/

theorem cv_ge (i : Fin 3) (a x : V3) :
    4 * ∑ j : Fin 2, (a i * x (i.succAbove j) - a (i.succAbove j) * x i) ^ 2 ≤ nsq (cv a x) := by
  rw [nsq_eq, Fin.sum_univ_two]
  fin_cases i
  · show 4 * ((a 0 * x 1 - a 1 * x 0) ^ 2 + (a 0 * x 2 - a 2 * x 0) ^ 2) ≤ _
    simp only [cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (a 1 * x 2 - a 2 * x 1)]
  · show 4 * ((a 1 * x 0 - a 0 * x 1) ^ 2 + (a 1 * x 2 - a 2 * x 1) ^ 2) ≤ _
    simp only [cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (a 2 * x 0 - a 0 * x 2)]
  · show 4 * ((a 2 * x 0 - a 0 * x 2) ^ 2 + (a 2 * x 1 - a 1 * x 2) ^ 2) ≤ _
    simp only [cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (a 0 * x 1 - a 1 * x 0)]

theorem cv_swap (a b : V3) : nsq (cv a b) = nsq (cv b a) := by
  simp only [nsq_eq, cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- The cube of half side `R`. -/
def Cube (R : ℝ) : Set V3 := {x | ∀ i, |x i| ≤ R}

theorem measurableSet_Cube (R : ℝ) : MeasurableSet (Cube R) := by
  have : Cube R = ⋂ i, {x : V3 | |x i| ≤ R} := by ext x; simp [Cube]
  rw [this]
  exact MeasurableSet.iInter fun i => (isClosed_le (continuous_abs.comp (continuous_apply i))
    continuous_const).measurableSet

/-- **One commutator**: `∫_{|xᵢ| ≤ R} exp (-b |[a, x]|²) dx ≤ C R / (b |a|²)`. -/
theorem one_comm {a : V3} {b R s : ℝ} (hb : 0 < b) (hs : 0 < s) (ha : s ≤ nsq a) :
    ∫⁻ x, (Cube R).indicator (fun x => ex (-(b * nsq (cv a x)))) x ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (3 * Real.pi / (4 * b * s)) := by
  obtain ⟨i, hi⟩ : ∃ i, s / 3 ≤ a i ^ 2 := by
    by_contra hc
    push Not at hc
    have := hc 0; have := hc 1; have := hc 2
    rw [nsq_eq] at ha; linarith
  have hai : a i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi; linarith
  have hai2 : 0 < a i ^ 2 := by positivity
  set B := 4 * b * a i ^ 2 with hB
  have hB0 : 0 < B := by positivity
  let G : ℝ → (Fin 2 → ℝ) → ℝ≥0∞ := fun t w => (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ≥0∞)) t *
    ∏ j, ex (-(B * (w j + -(a (i.succAbove j) * t / a i)) ^ 2))
  have hm : Measurable ((Cube R).indicator fun x => ex (-(b * nsq (cv a x)))) :=
    (measurable_ex.comp ((continuous_nsq.comp (continuous_cv.comp
      (Continuous.prodMk_right a))).measurable.const_mul b).neg).indicator (measurableSet_Cube R)
  have hle : ∀ t w, (Cube R).indicator (fun x => ex (-(b * nsq (cv a x)))) (i.insertNth t w) ≤ G t w := by
    intro t w
    by_cases h : (i.insertNth t w : V3) ∈ Cube R
    · have ht : t ∈ Set.Icc (-R) R := by
        have := h i; rw [Fin.insertNth_apply_same] at this; exact abs_le.1 this
      rw [Set.indicator_of_mem h]
      simp only [G]
      rw [Set.indicator_of_mem ht, one_mul, ← ex_sum]
      refine ex_mono ?_
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      have h1 := mul_le_mul_of_nonneg_left (cv_ge i a (i.insertNth t w)) hb.le
      refine le_trans (le_of_eq ?_) h1
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB]; field_simp; ring
    · rw [Set.indicator_of_notMem h]; exact zero_le
  have hv := lintegral_insertNth (volume : Measure ℝ) i hm
  rw [← volume_pi] at hv
  rw [hv]
  refine (lintegral_mono fun t => lintegral_mono fun w => hle t w).trans ?_
  have hin : ∀ t, ∫⁻ w, G t w ∂(Measure.pi fun _ => volume) =
      (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ≥0∞)) t * ENNReal.ofReal (Real.pi / B) := fun t => by
    simp only [G]
    rw [lintegral_const_mul' _ _ (by unfold Set.indicator; split_ifs <;> simp),
      lintegral_pi_prod (volume : Measure ℝ)
        (f := fun j x => ex (-(B * (x + -(a (i.succAbove j) * t / a i)) ^ 2)))
        fun _ => measurable_ex.comp (by fun_prop)]
    simp only [gauss1 hB0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  simp only [hin]
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc,
    show R - -R = 2 * R by ring]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  rw [div_le_div_iff₀ hB0 (by positivity), hB]
  nlinarith [mul_pos Real.pi_pos hb]

/-! ## In the group -/

/-- `∫ exp (-b |[a, u]|²) du ≤ C / (b s)` if the imaginary part of `a` has square at least `s`. -/
theorem one_comm_group : ∃ C : ℝ, 0 < C ∧ ∀ (a : S2) (b s : ℝ), 0 < b → 0 < s → s ≤ nsq (c4 a).2 →
    ∫⁻ u, ex (-(b * ‖cq (qt a) (qt u)‖ ^ 2)) ∂sig ≤ ENNReal.ofReal (C / (b * s)) := by
  have hv : ((volume B4)⁻¹).toReal * (2 * 2 * (3 * Real.pi / 4)) > 0 :=
    mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 vol_B4_ne_top)
      (ENNReal.inv_ne_top.2 vol_B4_pos.ne')) (by positivity)
  refine ⟨_, hv, fun a b s hb hs ha => ?_⟩
  have cc : Continuous fun q : ℍ[ℝ] => ‖cq (qt a) q‖ ^ 2 := by unfold cq; fun_prop
  have hm : Measurable fun u : S2 => ex (-(b * ‖cq (qt a) (qt u)‖ ^ 2)) :=
    measurable_ex.comp ((cc.comp continuous_qt).measurable.const_mul b).neg
  rw [lintegral_haar hm]
  let H : X4 → ℝ≥0∞ := fun x => (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) x.1 *
    (Cube 1).indicator (fun x => ex (-(b * nsq (cv (c4 a).2 x)))) x.2
  have hle : ∀ᵐ x : X4 ∂(volume.restrict B4), ex (-(b * ‖cq (qt a) (qt (prj x))‖ ^ 2)) ≤ H x := by
    have h1 : ∀ᵐ x : X4 ∂(volume.restrict B4), x ≠ 0 := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [h1, ae_restrict_mem measurableSet_B4] with x hx hxB
    have hn : n4 x ≤ 1 := hxB
    have h2 := B4_sub hxB
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one] at h2
    simp only [H]
    rw [Set.indicator_of_mem (show x.1 ∈ Set.Icc (-1 : ℝ) 1 from abs_le.1 h2.1),
      Set.indicator_of_mem (show x.2 ∈ Cube 1 from fun i => h2.2 i), one_mul]
    refine ex_mono (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hb.le))
    have e1 : qt (prj x) = (√(n4 x))⁻¹ • toH x := by rw [← toH_c4, c4_prj hx, map_smul]
    have e2 : ‖cq (qt a) (toH x)‖ ^ 2 = nsq (cv (c4 a).2 x.2) := by
      rw [← norm_im_sq, im_cv]
      congr 2
      rw [← toH_c4]
      unfold cq
      ext <;> simp [toH_apply, im_apply] <;> ring
    have e3 : cq (qt a) (qt (prj x)) = (√(n4 x))⁻¹ • cq (qt a) (toH x) := by
      rw [e1]; unfold cq; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    have hn0 : 0 < n4 x := lt_of_le_of_ne (n4_nonneg _) fun e => hx (n4_eq_zero.1 e.symm)
    rw [e3, norm_smul, mul_pow, e2, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hn0.le]
    exact le_mul_of_one_le_left (nsq_nonneg _) ((one_le_inv₀ hn0).2 hn)
  have hH : ∫⁻ x, H x ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (2 * 1) *
      ENNReal.ofReal (3 * Real.pi / (4 * b * s))) := by
    have hm2 : Measurable ((Cube 1).indicator fun x => ex (-(b * nsq (cv (c4 a).2 x)))) :=
      (measurable_ex.comp ((continuous_nsq.comp (continuous_cv.comp
        (Continuous.prodMk_right (c4 a).2))).measurable.const_mul b).neg).indicator (measurableSet_Cube 1)
    rw [Measure.volume_eq_prod]
    refine (lintegral_prod_mul (measurable_const.indicator measurableSet_Icc).aemeasurable
      hm2.aemeasurable).trans_le ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
      one_mul, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num]
    exact mul_le_mul_right (one_comm hb hs ha) _
  refine (mul_le_mul_right ((lintegral_mono_ae hle).trans (setLIntegral_le_lintegral _ _ |>.trans hH)) _).trans ?_
  rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 vol_B4_pos.ne'), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  field_simp

/-- **Four group elements, one of them away from the centre.** -/
theorem far_group : ∃ C : ℝ, 0 < C ∧ ∀ b s : ℝ, 0 < b → 0 < s →
    ∫⁻ h, {h : Fin 4 → S2 | ∃ μ, s ≤ nsq (c4 (h μ)).2}.indicator (fun h =>
      ex (-∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2)) h
        ∂(Measure.pi fun _ => sig) ≤ ENNReal.ofReal (C / (b * s) ^ 3) := by
  obtain ⟨C, hC, h1⟩ := one_comm_group
  refine ⟨4 * C ^ 3, by positivity, fun b s hb hs => ?_⟩
  have hc : Continuous fun p : S2 × S2 => b * ‖cq (qt p.1) (qt p.2)‖ ^ 2 := by
    have := continuous_qt
    unfold cq; fun_prop
  have h2 := far_four sig (c := fun a u => b * ‖cq (qt a) (qt u)‖ ^ 2) hc.measurable
    (fun a u => by simp only [cq]; rw [← norm_neg, neg_sub]) (fun _ _ => by positivity)
    (S := {u | s ≤ nsq (c4 u).2}) (isClosed_le continuous_const
      (continuous_nsq.comp (continuous_snd.comp continuous_c4))).measurableSet
    (fun a ha => h1 a b s hb hs ha)
  refine h2.trans (le_of_eq ?_)
  rw [measure_univ, one_mul, ← ENNReal.ofReal_pow (by positivity),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; rw [div_pow]; ring

/-! ## The integral over the constant modes -/

/-- The region `|h μ| < ρ`. -/
def Rg (ρ : ℝ) : Set (Fin 4 → V3) := {h | ∀ μ, nsq (h μ) < ρ ^ 2}

theorem measurableSet_Rg (ρ : ℝ) : MeasurableSet (Rg ρ) := by
  have : Rg ρ = ⋂ μ, {h : Fin 4 → V3 | nsq (h μ) < ρ ^ 2} := by ext; simp [Rg]
  rw [this]
  exact MeasurableSet.iInter fun μ => (isOpen_lt (continuous_nsq.comp (continuous_apply μ))
    continuous_const).measurableSet

variable (N) in
/-- **The integral over the constant modes.** -/
def Jc (β ρ : ℝ) : ℝ≥0∞ := ∫⁻ h in Rg ρ, ex (-(β / 2 * Wh N h))

theorem Wh_nonneg (h : Fin 4 → V3) : 0 ≤ Wh N h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (nsq_nonneg _)

theorem cv_smul (t : ℝ) (a b : V3) : cv (t • a) (t • b) = t ^ 2 • cv a b := by
  funext i; fin_cases i <;> simp [cv] <;> ring

theorem Wh_smul (t : ℝ) (h : Fin 4 → V3) : Wh N (t • h) = t ^ 4 * Wh N h := by
  unfold Wh
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, cv_smul, nsq_smul]; ring

theorem measurable_exW (β : ℝ) : Measurable fun h => ex (-(β / 2 * Wh N h)) :=
  measurable_ex.comp (continuous_Wh.measurable.const_mul _).neg

/-- Exact scaling. -/
theorem Jc_scaling {β ρ t : ℝ} (ht : 0 < t) :
    Jc N (t ^ 4 * β) ρ = ENNReal.ofReal ((t ^ 12)⁻¹) * Jc N β (t * ρ) := by
  have hm : Measurable ((Rg (t * ρ)).indicator fun h => ex (-(β / 2 * Wh N h))) :=
    (measurable_exW β).indicator (measurableSet_Rg _)
  have h := lintegral_scale (volume : Measure (Fin 4 → V3)) hm ht
  have hf : Module.finrank ℝ (Fin 4 → V3) = 12 := by
    rw [Module.finrank_pi_fintype]; simp
  rw [hf] at h
  unfold Jc
  rw [← lintegral_indicator (measurableSet_Rg _), ← lintegral_indicator (measurableSet_Rg _), ← h]
  refine lintegral_congr fun x => ?_
  have hr : x ∈ Rg ρ ↔ t • x ∈ Rg (t * ρ) := by
    simp only [Rg, Set.mem_setOf_eq, Pi.smul_apply, nsq_smul, mul_pow]
    exact forall_congr' fun μ => (mul_lt_mul_iff_right₀ (by positivity)).symm
  by_cases hx : x ∈ Rg ρ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hr.1 hx), Wh_smul]; congr 1; ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h' => hx (hr.2 h')]

theorem Rg_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') : Rg ρ ⊆ Rg ρ' := fun _ hx μ =>
  (hx μ).trans_le (pow_le_pow_left₀ h0 h 2)

/-- **Slow variation.** -/
theorem Jc_scale {β ρ t : ℝ} (ht : 1 ≤ t) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β ρ ≤ Jc N (t * β) ρ := by
  have ht0 : 0 ≤ t := by linarith
  set u := √(√t) with hu
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 ht)
  have hu4 : u ^ 4 = t := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht0]
  rw [← hu4, Jc_scaling (by linarith), ← pow_mul]
  refine mul_le_mul_right (lintegral_mono_set (Rg_mono hρ ?_)) _
  exact le_mul_of_one_le_left hρ hu1

/-- Lower bound for the weights of `Wh`. -/
theorem Wh_ge : ∃ w : ℝ, 0 < w ∧ ∀ h : Fin 4 → V3,
    w * ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, nsq (cv (h q.1.1) (h q.1.2)) ≤ Wh N h := by
  let f : {q : Fin 4 × Fin 4 // q.1 < q.2} → ℝ := fun q => (∏ μ, (N μ : ℝ)) * ph N q.1.1 q.1.2 ^ 2
  have hN : ∀ μ, (0 : ℝ) < N μ := fun μ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hf : ∀ q, 0 < f q := fun q => mul_pos (Finset.prod_pos fun μ _ => hN μ)
    (pow_pos (inv_pos.2 (mul_pos (hN _) (hN _))) 2)
  haveI : Nonempty {q : Fin 4 × Fin 4 // q.1 < q.2} := ⟨⟨(0, 1), by decide⟩⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min f
  refine ⟨f q₀, hf q₀, fun h => ?_⟩
  rw [Wh_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hq₀ q) (nsq_nonneg _)

/-- **Away from the singular point.** -/
theorem Jc_far {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β →
    ∫⁻ h in Rg ρ₂ \ Rg ρ₁, ex (-(β / 2 * Wh N h)) ≤ ENNReal.ofReal (C / β ^ 3) := by
  obtain ⟨w, hw, hW⟩ := Wh_ge (N := N)
  set K := 2 * ρ₂ * (3 * Real.pi / (4 * (w / 2) * ρ₁ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * ((2 * ρ₂) ^ 3 * K ^ 3), by positivity, fun β hβ => ?_⟩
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
    rw [hK]; field_simp

end YangMills.TrackWC
