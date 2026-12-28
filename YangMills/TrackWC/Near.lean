import YangMills.TrackWC.Local

/-!
# Track WC, part 10: product Haar measure near the identity

`Bn r`: the part `|q| < r` of the gnomonic chart. `lintegral_near`: product Haar measure on `(Bn r)^ι` is
`cH^n Π (1 + |q_i|²)⁻² dq`. `single_le`: `∫ exp (-b |u - 1|²) du ≤ C b^(-3/2)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

/-- The ball of radius `r`. -/
def Bl (r : ℝ) : Set V3 := {q | nsq q < r ^ 2}

theorem measurableSet_Bl (r : ℝ) : MeasurableSet (Bl r) :=
  (isOpen_lt continuous_nsq continuous_const).measurableSet

/-- The neighbourhood of `1` that corresponds to the ball. -/
def Bn (r : ℝ) : Set S2 := {u | u ∈ Up ∧ nsq (c4 u).2 < r ^ 2 * (c4 u).1 ^ 2}

theorem measurableSet_Bn (r : ℝ) : MeasurableSet (Bn r) := by
  refine measurableSet_Up.inter (isOpen_lt (continuous_nsq.comp (continuous_snd.comp continuous_c4))
    (continuous_const.mul ((continuous_fst.comp continuous_c4).pow 2))).measurableSet

theorem ug_mem_Bn {q : V3} {r : ℝ} : ug q ∈ Bn r ↔ q ∈ Bl r := by
  have hp : 0 < 1 + nsq q := by linarith [nsq_nonneg q]
  show (ug q ∈ Up ∧ _) ↔ nsq q < r ^ 2
  rw [and_iff_right (ug_mem_Up q), c4_ug]
  show nsq ((√(1 + nsq q))⁻¹ • q) < r ^ 2 * ((√(1 + nsq q))⁻¹ * 1) ^ 2 ↔ _
  rw [nsq_smul, mul_one, inv_pow, Real.sq_sqrt hp.le, mul_comm, mul_lt_mul_iff_left₀ (inv_pos.2 hp)]

theorem withDensity_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    (Measure.pi fun _ : ι => μ.withDensity f) =
      (Measure.pi fun _ : ι => μ).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have h := lintegral_pi_prod (ι := ι) μ (f := fun i => (s i).indicator f) fun i => hf.indicator (hs i)
  simp only [lintegral_indicator (hs _)] at h
  simp only [withDensity_apply _ (hs _)]
  rw [← h]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) f).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)).symm

theorem dens_le_one (q : V3) : dens q ≤ 1 := by
  rw [dens, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [nsq_nonneg q])))

theorem vol_Bl_ne_top (r : ℝ) : volume (Bl r) ≠ ∞ := by
  have : Bl r ⊆ Set.univ.pi fun _ : Fin 3 => Set.Icc (-|r|) |r| := fun q hq i _ => by
    have h5 : q i ^ 2 ≤ nsq q := Finset.single_le_sum (f := fun i => q i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.1 (sq_le_sq.1 (h5.trans (le_of_lt hq)))
  refine ((measure_mono this).trans_lt ?_).ne
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

theorem lintegral_wd {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, g a ∂(μ.withDensity f) = ∫⁻ a, f a * g a ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ hf hg

/-- Haar measure near `1`, one link. -/
theorem restrict_Bn (r : ℝ) : sig.restrict (Bn r) =
    ((volume.restrict (Bl r)).withDensity fun q => cH * dens q).map ug := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hd : Measurable fun q => cH * dens q := measurable_dens.const_mul _
  rw [lintegral_map hφ measurable_ug, lintegral_wd _ hd (g := fun q => φ (ug q)) (hφ.comp measurable_ug),
    ← lintegral_indicator (measurableSet_Bn r), ← lintegral_indicator (measurableSet_Bl r)]
  have h := lintegral_upper (hφ.indicator (measurableSet_Bn r))
  have e : ∫⁻ u in Up, (Bn r).indicator φ u ∂sig = ∫⁻ u, (Bn r).indicator φ u ∂sig := by
    rw [← lintegral_indicator measurableSet_Up, Set.indicator_indicator,
      Set.inter_eq_right.2 fun u hu => hu.1]
  rw [← e, h, ← lintegral_const_mul' _ _ cH_ne_top]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ Bl r
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (ug_mem_Bn.2 hq)]
    ring
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun h => hq (ug_mem_Bn.1 h)]; simp

/-- **Product Haar measure near the identity.** -/
theorem lintegral_near {ι : Type*} [Fintype ι] (r : ℝ) {F : (ι → S2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in Set.univ.pi fun _ : ι => Bn r, F u ∂(Measure.pi fun _ => sig) =
      cH ^ Fintype.card ι * ∫⁻ q in Set.univ.pi fun _ : ι => Bl r,
        (∏ i, dens (q i)) * F fun i => ug (q i) := by
  have hd : Measurable fun q => cH * dens q := measurable_dens.const_mul _
  haveI : IsFiniteMeasure ((volume.restrict (Bl r)).withDensity fun q => cH * dens q) := by
    refine isFiniteMeasure_withDensity ?_
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top cH_ne_top (vol_Bl_ne_top r))
      ((lintegral_mono fun q => mul_le_of_le_one_right' (dens_le_one q)).trans ?_)
    rw [setLIntegral_const]
  have hU : Measurable fun q : ι → V3 => fun i => ug (q i) :=
    measurable_pi_lambda _ fun i => measurable_ug.comp (measurable_pi_apply i)
  set ν : Measure V3 := volume.restrict (Bl r) with hν
  have e1 : (Measure.pi fun _ : ι => sig).restrict (Set.univ.pi fun _ : ι => Bn r) =
      (Measure.pi fun _ : ι => ν.withDensity fun q => cH * dens q).map fun q i => ug (q i) := by
    rw [Measure.restrict_pi_pi]
    simp only [restrict_Bn]
    exact (Measure.pi_map_pi (μ := fun _ : ι => ν.withDensity fun q => cH * dens q) (f := fun _ => ug)
      fun _ => measurable_ug.aemeasurable).symm
  have e2 : (volume : Measure (ι → V3)).restrict (Set.univ.pi fun _ : ι => Bl r) = Measure.pi fun _ => ν := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hF' : Measurable fun q : ι → V3 => F fun i => ug (q i) := hF.comp hU
  have hP : Measurable fun q : ι → V3 => ∏ i, (cH * dens (q i)) :=
    Finset.measurable_fun_prod _ fun i _ => hd.comp (measurable_pi_apply i)
  rw [e1, e2, lintegral_map hF hU, withDensity_pi ν hd]
  refine (lintegral_wd _ hP hF').trans ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top)]
  refine lintegral_congr fun q => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

/-! ## Distances -/

theorem c4_norm (u : S2) : (c4 u).1 ^ 2 + nsq (c4 u).2 = 1 := n4_c4 u

theorem dist_one_sq (u : S2) : ‖qt u - 1‖ ^ 2 = ((c4 u).1 - 1) ^ 2 + nsq (c4 u).2 := by
  rw [sq, ← normSq_eq_norm_mul_self, ← toH_c4 u]
  have : toH (c4 u) - 1 = toH ((c4 u).1 - 1, (c4 u).2) := by ext <;> simp [toH_apply]
  rw [this, normSq_toH, n4]

theorem dist_of_mem_Bn {u : S2} {r : ℝ} (hr : 0 ≤ r) (h : u ∈ Bn r) : ‖qt u - 1‖ ≤ 2 * r := by
  have h1 : 0 < (c4 u).1 := h.1
  have h2 := h.2
  have h3 := c4_norm u
  have h4 := nsq_nonneg (c4 u).2
  set x := (c4 u).1
  have hx1 : x ≤ 1 := by nlinarith
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
  rw [dist_one_sq]
  have h5 : (x - 1) ^ 2 ≤ nsq (c4 u).2 := by nlinarith
  nlinarith

theorem mem_Bn_of_dist {u : S2} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (h : ‖qt u - 1‖ < r / 2) : u ∈ Bn r := by
  have h1 : ‖qt u - 1‖ ^ 2 < (r / 2) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [dist_one_sq] at h1
  have h4 := nsq_nonneg (c4 u).2
  set x := (c4 u).1 with hx
  have h5 : |x - 1| < r / 2 := abs_lt_of_sq_lt_sq (by linarith) (by linarith)
  have h6 := (abs_lt.1 h5).1
  have h7 : 1 / 2 < x := by linarith
  refine ⟨show 0 < x by linarith, ?_⟩
  rw [← hx]
  nlinarith [sq_nonneg (x - 1), mul_pos hr hr, mul_pos (mul_pos hr hr) (sub_pos.2 h7)]

/-- **Single link.** -/
theorem single_le : ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b →
    ∫⁻ u, ex (-(b * ‖qt u - 1‖ ^ 2)) ∂sig ≤ ENNReal.ofReal (C * (√b ^ 3)⁻¹) := by
  have hm : ∀ b : ℝ, Measurable fun u : S2 => ex (-(b * ‖qt u - 1‖ ^ 2)) := fun b =>
    measurable_ex.comp ((((continuous_qt.sub continuous_const).norm.pow 2).measurable.const_mul b).neg)
  have hc : 0 < cH.toReal := ENNReal.toReal_pos cH_pos cH_ne_top
  -- `exp (-b/4) ≤ C b^(-3/2)`
  have he : ∀ b : ℝ, 1 ≤ b → Real.exp (-(b * (1 / 2) ^ 2)) ≤ 512 * (√b ^ 3)⁻¹ := fun b hb => by
    have hs : 1 ≤ √b := Real.one_le_sqrt.2 hb
    have hb2 : √b ^ 2 = b := Real.sq_sqrt (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have h1 := Real.add_one_le_exp (b * (1 / 2) ^ 2 / 2)
    have h2 : Real.exp (b * (1 / 2) ^ 2) = Real.exp (b * (1 / 2) ^ 2 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : b / 8 ≤ Real.exp (b * (1 / 2) ^ 2 / 2) := by linarith
    have h4 : (b / 8) ^ 2 ≤ Real.exp (b * (1 / 2) ^ 2) := by
      rw [h2]; exact pow_le_pow_left₀ (by positivity) h3 2
    have h5 : √b ^ 3 ≤ b ^ 2 := by
      calc √b ^ 3 ≤ √b ^ 4 := pow_le_pow_right₀ hs (by norm_num)
        _ = (√b ^ 2) ^ 2 := by ring
        _ = b ^ 2 := by rw [hb2]
    have h6 : (b / 8) ^ 2 = b ^ 2 / 64 := by ring
    nlinarith [sq_nonneg b]
  refine ⟨512 + cH.toReal * √(Real.pi / (1 / 4)) ^ 3, by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  rw [← lintegral_add_compl _ (measurableSet_Bn 1)]
  have t1 : ∫⁻ u in (Bn 1)ᶜ, ex (-(b * ‖qt u - 1‖ ^ 2)) ∂sig ≤ ENNReal.ofReal (512 * (√b ^ 3)⁻¹) := by
    refine (setLIntegral_mono' (measurableSet_Bn 1).compl (g := fun _ => ENNReal.ofReal (512 * (√b ^ 3)⁻¹))
      fun u hu => ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (he b hb))).trans ?_
    · have h1 : 1 / 2 ≤ ‖qt u - 1‖ := by
        by_contra hc; exact hu (mem_Bn_of_dist one_pos le_rfl (not_le.1 hc))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 2) hb0.le
    · rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one
  have t2 : ∫⁻ u in Bn 1, ex (-(b * ‖qt u - 1‖ ^ 2)) ∂sig ≤
      ENNReal.ofReal (cH.toReal * √(Real.pi / (1 / 4)) ^ 3 * (√b ^ 3)⁻¹) := by
    rw [restrict_Bn, lintegral_map (hm b) measurable_ug, lintegral_wd _
      (measurable_dens.const_mul _) (g := fun q => ex (-(b * ‖qt (ug q) - 1‖ ^ 2)))
      ((hm b).comp measurable_ug)]
    have hle : ∀ q ∈ Bl 1, cH * dens q * ex (-(b * ‖qt (ug q) - 1‖ ^ 2)) ≤
        cH * ex (-(b * (1 / 4) * ∑ i, q i ^ 2)) := fun q hq => by
      have hq' : nsq q < 1 := by have : nsq q < 1 ^ 2 := hq; linarith
      refine mul_le_mul' (mul_le_of_le_one_right' (dens_le_one q)) (ex_mono (neg_le_neg ?_))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hb0.le
      have h0 := nsq_nonneg q
      rw [dist_one_sq, c4_ug]
      show 1 / 4 * nsq q ≤ _ + nsq ((√(1 + nsq q))⁻¹ • q)
      rw [nsq_smul, inv_pow, Real.sq_sqrt (by linarith)]
      have : 1 / 2 ≤ (1 + nsq q)⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
      nlinarith [sq_nonneg (((√(1 + nsq q))⁻¹ • ((1, q) : X4)).1 - 1)]
    refine (setLIntegral_mono' (measurableSet_Bl 1) hle).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_const_mul' _ _ cH_ne_top, gauss_pi (by positivity), Fintype.card_fin,
      ← ENNReal.ofReal_toReal cH_ne_top, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_assoc, ← inv_pow, ← mul_pow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 3; field_simp
  refine (add_le_add t2 t1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end YangMills.TrackWC
