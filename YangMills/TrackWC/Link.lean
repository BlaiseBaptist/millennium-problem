import YangMills.TrackWC.Near
import YangMills.TrackWC.Center
import YangMills.TrackF.Comparison

/-!
# Track WC, part 22: one link

`jr r = ∫ exp (-r (1 - cos θ))`: bounds of order `r^(-3/2)`, slow variation (`jr_slow`), and `jr_grow`.
`conv_wilson`: the convolution of two Wilson weights in terms of `jr`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackD YangMills.TrackF
open scoped ENNReal

namespace YangMills.TrackWC

/-- `1 - cos θ`. -/
def ss (u : S2) : ℝ := ‖qt u - 1‖ ^ 2 / 2

theorem ss_nonneg (u : S2) : 0 ≤ ss u := by unfold ss; positivity
theorem continuous_ss : Continuous ss := ((continuous_qt.sub continuous_const).norm.pow 2).div_const 2

theorem ss_eq (u : S2) : ss u = 1 - inner ℝ (qt u) 1 := by
  have h2 : ‖qt u - 1‖ ^ 2 = ‖qt u‖ ^ 2 - 2 * inner ℝ (qt u) 1 + ‖(1 : ℍ[ℝ])‖ ^ 2 := norm_sub_sq_real _ _
  rw [ss, h2, norm_qt, norm_one]; ring

theorem ss_le_two (u : S2) : ss u ≤ 2 := by
  have h1 : ‖qt u - 1‖ ≤ 2 := by have := norm_sub_le (qt u) 1; rw [norm_qt, norm_one] at this; linarith
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold ss; linarith

theorem wilson_ss (β : ℝ) (u : S2) : wilsonW UGroup.su2 β u = Real.exp (-(β * ss u)) := by
  have := one_sub_tr u
  unfold wilsonW ss
  push_cast
  rw [this]

theorem int_ss {f : S2 → ℝ} (hf : Continuous f) : Integrable f sig := integrable_of_cont sig hf

/-- The one-link integral. -/
def jr (r : ℝ) : ℝ := ∫ u, Real.exp (-(r * ss u)) ∂sig

theorem cont_exp_ss (r : ℝ) : Continuous fun u => Real.exp (-(r * ss u)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_ss).neg

theorem jr_anti {r R : ℝ} (h : r ≤ R) : jr R ≤ jr r :=
  integral_mono (int_ss (cont_exp_ss R)) (int_ss (cont_exp_ss r)) fun u =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (ss_nonneg u)))

theorem jr_le_one {r : ℝ} (hr : 0 ≤ r) : jr r ≤ 1 := by
  have h := jr_anti hr
  have : jr 0 = 1 := by simp [jr]
  rwa [this] at h

theorem jr_lint (r : ℝ) : ENNReal.ofReal (jr r) = ∫⁻ u, ex (-(r / 2 * ‖qt u - 1‖ ^ 2)) ∂sig := by
  rw [jr, ofReal_integral_eq_lintegral_ofReal (int_ss (cont_exp_ss r)) (Eventually.of_forall fun u => (Real.exp_pos _).le)]
  refine lintegral_congr fun u => ?_
  unfold ex ss; congr 3; ring

theorem jr_upper : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r → jr r ≤ C * (√r ^ 3)⁻¹ := by
  obtain ⟨C, hC, h⟩ := single_le
  refine ⟨C * (√(1 / 2) ^ 3)⁻¹, by positivity, fun r hr => ?_⟩
  have h1 := h (r / 2) (by linarith)
  rw [← jr_lint] at h1
  have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hs2 : (0 : ℝ) < √(1 / 2) := Real.sqrt_pos.2 (by norm_num)
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by have : 0 ≤ √(r / 2) := Real.sqrt_nonneg _; positivity)).1 h1
  refine h2.trans (le_of_eq ?_)
  rw [show r / 2 = 1 / 2 * r by ring, Real.sqrt_mul (by norm_num), mul_pow, mul_inv, mul_assoc]

theorem jr_lower : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c * (√r ^ 3)⁻¹ ≤ jr r := by
  have hv0 : volume (Bl 1) ≠ 0 := by
    have ho : IsOpen (Bl 1) := isOpen_lt continuous_nsq continuous_const
    refine (ho.measure_pos volume ⟨0, ?_⟩).ne'
    show nsq 0 < 1 ^ 2
    rw [nsq_eq_zero.2 rfl]; norm_num
  set v := (volume (Bl 1)).toReal with hv
  have hvp : 0 < v := ENNReal.toReal_pos hv0 (vol_Bl_ne_top 1)
  set k := cH.toReal with hk
  have hkp : 0 < k := ENNReal.toReal_pos cH_pos cH_ne_top
  refine ⟨k * (Real.exp (-2) * (1 / 4) * v), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  set s := √r with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hr0
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hr
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hm : Measurable fun u : S2 => ex (-(r / 2 * ‖qt u - 1‖ ^ 2)) :=
    measurable_ex.comp ((((continuous_qt.sub continuous_const).norm.pow 2).measurable.const_mul _).neg)
  have hmem : ∀ q : V3, q ∈ Bl s⁻¹ ↔ s • q ∈ Bl 1 := fun q => by
    show nsq q < s⁻¹ ^ 2 ↔ nsq (s • q) < 1 ^ 2
    rw [nsq_smul, one_pow, inv_pow, ← one_div, lt_div_iff₀ (by positivity), mul_comm]
  have hvol : volume (Bl s⁻¹) = ENNReal.ofReal ((s ^ 3)⁻¹) * volume (Bl 1) := by
    have h := lintegral_scale (volume : Measure V3) (f := (Bl 1).indicator 1)
      (measurable_one.indicator (measurableSet_Bl 1)) hs0
    rw [lintegral_indicator_one (measurableSet_Bl 1)] at h
    have h3 : Module.finrank ℝ V3 = 3 := by simp
    rw [h3] at h
    rw [← h, ← lintegral_indicator_one (measurableSet_Bl _)]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ Bl s⁻¹
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem ((hmem q).1 hq)]; rfl
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun h => hq ((hmem q).2 h)]
  have hsi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have h1 : ENNReal.ofReal (k * (Real.exp (-2) * (1 / 4) * v) * (s ^ 3)⁻¹) ≤ ENNReal.ofReal (jr r) := by
    rw [jr_lint]
    refine le_trans ?_ (setLIntegral_le_lintegral Up _)
    rw [lintegral_upper hm]
    have h2 : ENNReal.ofReal (Real.exp (-2) * (1 / 4)) * volume (Bl s⁻¹) ≤
        ∫⁻ q, ex (-(r / 2 * ‖qt (ug q) - 1‖ ^ 2)) * dens q := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' (measurableSet_Bl _) fun q hq => ?_).trans (setLIntegral_le_lintegral _ _)
      have h3 := dist_of_mem_Bn (inv_pos.2 hs0).le (ug_mem_Bn.2 hq)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 : r / 2 * ‖qt (ug q) - 1‖ ^ 2 ≤ 2 := by
        calc _ ≤ r / 2 * (2 * s⁻¹) ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
          _ = 2 := by rw [← hs2]; field_simp
      have h6 : nsq q ≤ 1 := by
        have h7 : nsq q < s⁻¹ ^ 2 := hq
        exact h7.le.trans (pow_le_one₀ (inv_pos.2 hs0).le hsi1)
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) (ENNReal.ofReal_le_ofReal ?_)
      have h8 := nsq_nonneg q
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [hvol, ← ENNReal.ofReal_toReal cH_ne_top, ← hk, ← ENNReal.ofReal_toReal (vol_Bl_ne_top 1), ← hv,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hkp.le]
    congr 1; ring
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u => (Real.exp_pos _).le)).1 h1

theorem jr_pos {r : ℝ} : 0 < jr r := integral_pos_of_cont sig (cont_exp_ss r) fun _ => Real.exp_pos _

/-- Doubling. -/
theorem jr_double : ∃ D : ℝ, 1 ≤ D ∧ ∀ r : ℝ, 4 ≤ r → jr (r / 2) ≤ D * jr r := by
  obtain ⟨C, hC, h1⟩ := jr_upper
  obtain ⟨c, hc, h2⟩ := jr_lower
  refine ⟨max 1 (C * (√(1 / 2) ^ 3)⁻¹ / c), le_max_left _ _, fun r hr => ?_⟩
  have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hs2 : (0 : ℝ) < √(1 / 2) := Real.sqrt_pos.2 (by norm_num)
  calc jr (r / 2) ≤ C * (√(r / 2) ^ 3)⁻¹ := h1 _ (by linarith)
    _ = C * (√(1 / 2) ^ 3)⁻¹ / c * (c * (√r ^ 3)⁻¹) := by
        rw [show r / 2 = 1 / 2 * r by ring, Real.sqrt_mul (by norm_num), mul_pow, mul_inv]; field_simp
    _ ≤ C * (√(1 / 2) ^ 3)⁻¹ / c * jr r := mul_le_mul_of_nonneg_left (h2 r (by linarith)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) jr_pos.le

/-- **Slow variation.** -/
theorem jr_slow {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ ∀ r t : ℝ, 4 ≤ r → 1 - κ ≤ t → t ≤ 1 →
    jr (t * r) ≤ Real.exp ε * jr r := by
  obtain ⟨D, hD, h⟩ := jr_double
  refine ⟨min (1 / 2) (ε / (2 * D)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun r t hr ht ht1 => ?_⟩
  have hκ1 : 1 - t ≤ 1 / 2 := by have := min_le_left (1 / 2) (ε / (2 * D)); linarith
  have hκ2 : 2 * (1 - t) * D ≤ ε := by
    have h1 := min_le_right (1 / 2) (ε / (2 * D))
    have h2 : 1 - t ≤ ε / (2 * D) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  set θ := 2 * (1 - t) with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have h1 : jr (t * r) ≤ (1 - θ) * jr r + θ * jr (r / 2) := by
    have e : (1 - θ) * jr r + θ * jr (r / 2) =
        ∫ u, ((1 - θ) * Real.exp (-(r * ss u)) + θ * Real.exp (-(r / 2 * ss u))) ∂sig := by
      rw [integral_add ((int_ss (cont_exp_ss r)).const_mul _) ((int_ss (cont_exp_ss (r / 2))).const_mul _),
        integral_const_mul, integral_const_mul]; rfl
    rw [e]
    refine integral_mono (int_ss (cont_exp_ss _)) (int_ss (((cont_exp_ss r).const_smul (1 - θ)).add
      ((cont_exp_ss (r / 2)).const_smul θ))) fun u => ?_
    have h2 := convexOn_exp.2 (Set.mem_univ (-(r * ss u))) (Set.mem_univ (-(r / 2 * ss u))) (by linarith : 0 ≤ 1 - θ)
      hθ0 (by ring)
    simp only [smul_eq_mul] at h2
    have e2 : (1 - θ) * -(r * ss u) + θ * -(r / 2 * ss u) = -(t * r * ss u) := by rw [hθ]; ring
    rwa [e2] at h2
  have h3 := h r hr
  have hj := jr_pos (r := r)
  calc jr (t * r) ≤ (1 - θ) * jr r + θ * (D * jr r) := h1.trans (by gcongr)
    _ ≤ (1 + ε) * jr r := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ε]) hj.le

/-- Exponential error against the power law. -/
theorem jr_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, Real.exp (-(c * r)) ≤ ε * jr r := by
  obtain ⟨k, hk, h⟩ := jr_lower
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 3 hc).bound (mul_pos hε hk)
  filter_upwards [h1, eventually_ge_atTop 1] with r hr h1
  have hr0 : 0 < r := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)] at hr
  have hs : √r ≤ r := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have h2 : Real.exp (-(c * r)) ≤ ε * k * (r ^ 3)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    exact hr
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h r h1)) hε.le
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hs0.le hs 3)) hk.le

/-- **Growth.** -/
theorem jr_grow {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ R →
    jr r ≤ Real.exp (ε + ε * (R - r)) * jr R := by
  obtain ⟨κ, hκ, _, h⟩ := jr_slow hε
  filter_upwards [eventually_ge_atTop 4, jr_exp (mul_pos hε hκ) one_pos] with R hR h1 r hr hrR
  have hR0 : 0 < R := by linarith
  have hj := jr_pos (r := R)
  by_cases hc : (1 - κ) * R ≤ r
  · have h2 := h R (r / R) hR (by rw [le_div_iff₀ hR0]; exact hc) (by rw [div_le_one hR0]; exact hrR)
    rw [div_mul_cancel₀ _ hR0.ne'] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hj.le)
    have := mul_nonneg hε.le (sub_nonneg.2 hrR); linarith
  · have h2 : κ * R ≤ R - r := by linarith [not_le.1 hc]
    have h3 : 1 ≤ Real.exp (ε * κ * R) * jr R := by
      rw [one_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h1
      rwa [mul_comm] at h1
    refine (jr_le_one hr).trans (h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hj.le))
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

/-! ## Convolution of two Wilson weights -/

/-- The convolution integral. -/
def Iw (a b : ℝ) (z : S2) : ℝ := ∫ x, Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) ∂sig

theorem ss_inv_mul (x z : S2) : ss (x⁻¹ * z) = 1 - inner ℝ (qt x) (qt z) := by
  have e : ‖qt (x⁻¹ * z) - 1‖ = ‖qt x - qt z‖ := by
    rw [← norm_qt_mul (qt (x⁻¹ * z) - 1) x, mul_sub, ← qt_mul, mul_inv_cancel_left, mul_one, norm_sub_rev]
  have h2 : ‖qt x - qt z‖ ^ 2 = ‖qt x‖ ^ 2 - 2 * inner ℝ (qt x) (qt z) + ‖qt z‖ ^ 2 := norm_sub_sq_real _ _
  rw [ss, e, h2, norm_qt, norm_qt]; ring

theorem conv_wilson {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : S2) : ∃ r : ℝ, 0 ≤ r ∧
    r ^ 2 = (a + b) ^ 2 - 2 * (a * b) * ss z ∧ Iw a b z = Real.exp (-(a + b - r)) * jr r := by
  set w : ℍ[ℝ] := a • 1 + b • qt z with hw
  have hr2 : ‖w‖ ^ 2 = (a + b) ^ 2 - 2 * (a * b) * ss z := by
    rw [hw, norm_add_sq_real, norm_smul, norm_smul, norm_one, norm_qt, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ss_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
    ring
  refine ⟨‖w‖, norm_nonneg _, hr2, ?_⟩
  have h1 : ∀ x : S2, Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) =
      Real.exp (-(a + b)) * Real.exp (inner ℝ (qt x) w) := fun x => by
    rw [← Real.exp_add, ss_eq, ss_inv_mul, hw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    congr 1; ring
  have hv : ∃ v : S2, w = ‖w‖ • qt v := by
    by_cases h0 : w = 0
    · exact ⟨1, by rw [h0]; simp⟩
    · obtain ⟨v, hv⟩ := exists_qt (q := ‖w‖⁻¹ • w) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
      exact ⟨v, by rw [hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]⟩
  obtain ⟨v, hv⟩ := hv
  have h2 : ∀ x : S2, Real.exp (inner ℝ (qt x) w) = Real.exp ‖w‖ * Real.exp (-(‖w‖ * ss (v⁻¹ * x))) := fun x => by
    rw [← Real.exp_add, ss_inv_mul]
    congr 1
    conv_lhs => rw [hv, real_inner_smul_right, real_inner_comm]
    ring
  unfold Iw
  simp only [h1, h2]
  rw [integral_const_mul, integral_const_mul,
    integral_mul_left_eq_self (μ := sig) (fun x => Real.exp (-(‖w‖ * ss x))) v⁻¹, ← mul_assoc, ← Real.exp_add, jr]
  congr 2; ring

end YangMills.TrackWC
