import YangMills.TrackWC.Far

/-!
# Track WC, part 14: the asymptotic of the partition function on a fixed box

`asymp`: `Zup β / Wm β → 1`, with `Wm β = cH^(4+m) β^(-3m/2) AN (Jc β 1)`. All constants except `AN` and the exponent
`m` depend on the box only through its shape, so they cancel between a box and its multiple.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- The leading term. -/
def Wm (β : ℝ) : ℝ≥0∞ := cH ^ 4 * (cH ^ nO N * (gN N β * Jc N β 1))

theorem Jc_ne_top {β ρ : ℝ} (hβ : 0 ≤ β) : Jc N β ρ ≠ ∞ := by
  have h1 : volume (Rg ρ) ≠ ∞ := by
    rw [Rg_eq_pi, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => vol_Bl_ne_top ρ
  refine ne_top_of_le_ne_top h1 ?_
  refine (setLIntegral_mono' (measurableSet_Rg ρ) (g := fun _ => 1) fun h _ => ex_le_one ?_).trans ?_
  · have := mul_nonneg (by linarith : 0 ≤ β / 2) (Wh_nonneg (N := N) h); linarith
  · rw [setLIntegral_const, one_mul]

theorem Wm_ne_top {β : ℝ} (hβ : 0 ≤ β) : Wm N β ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) (ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top)
    (ENNReal.mul_ne_top (gN_ne_top _) (Jc_ne_top hβ)))

theorem Zup_le_one (β : ℝ) (hβ : 0 ≤ β) : Zup N β ≤ 1 := by
  have h1 : ∀ h : Fin 4 → S2, G0 N β h ≤ 1 := fun h => by
    refine (lintegral_mono fun v => ex_le_one (x := -(β / 2 * En (cfg 1 h v))) ?_).trans ?_
    · have := mul_nonneg (by linarith : 0 ≤ β / 2) (En_nonneg (cfg 1 h v)); linarith
    · rw [lintegral_one, measure_univ]
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono h1).trans ?_)
  rw [lintegral_one, measure_univ]

theorem exp_small {c : ℝ} (hc : 0 < c) (k : ℕ) : ∀ᶠ β : ℝ in atTop, Real.exp (-(c * β)) ≤ (β ^ k)⁻¹ := by
  have h := (isLittleO_pow_exp_pos_mul_atTop k hc).bound (one_pos)
  filter_upwards [h, eventually_gt_atTop 0] with β hβ h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _), one_mul] at hβ
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hβ

theorem Pw_pos {m : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < Pw m β :=
  mul_pos (inv_pos.2 (pow_pos (Real.sqrt_pos.2 hβ) _)) (inv_pos.2 (pow_pos hβ _))

theorem exp_le_Pw {c : ℝ} (hc : 0 < c) (m : ℕ) : ∀ᶠ β : ℝ in atTop, Real.exp (-(c * β)) ≤ Pw m β := by
  filter_upwards [exp_small hc (3 * m + 3), eventually_ge_atTop 1] with β hβ h1
  refine hβ.trans ?_
  have hs : √β ≤ β := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [Pw, ← mul_inv, pow_add]
  have h0 : 0 < β := by linarith
  have := Real.sqrt_pos.2 h0
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ this.le hs _) (by positivity))

/-- **The leading term dominates.** -/
theorem Wm_large (C : ℝ) : ∀ᶠ β : ℝ in atTop, ENNReal.ofReal (C * Pw (nO N) β) ≤ Wm N β := by
  set K : ℝ≥0∞ := cH ^ 4 * (cH ^ nO N * AN N) with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) AN_ne_top)
  have hK0 : K ≠ 0 := mul_ne_zero (pow_ne_zero _ cH_pos) (mul_ne_zero (pow_ne_zero _ cH_pos) AN_ne_zero)
  have hKr : 0 < K.toReal := ENNReal.toReal_pos hK0 hKt
  filter_upwards [Jc_div (N := N) one_pos (C / K.toReal), eventually_gt_atTop 0] with β hβ h0
  have h1 : 0 < √β := Real.sqrt_pos.2 h0
  calc ENNReal.ofReal (C * Pw (nO N) β) =
        K * (ENNReal.ofReal ((√β ^ (3 * nO N))⁻¹) * ENNReal.ofReal (C / K.toReal / β ^ 3)) := by
        rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal hKr.le]
        congr 1; rw [Pw]; field_simp
    _ ≤ K * (ENNReal.ofReal ((√β ^ (3 * nO N))⁻¹) * Jc N β 1) := by gcongr
    _ = Wm N β := by rw [Wm, gN, hK]; ring

theorem gN_mul {t β : ℝ} (ht : 0 < t) : gN N (t * β) = ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * gN N β := by
  have := Real.sqrt_pos.2 ht
  rw [gN, gN, Real.sqrt_mul ht.le, mul_pow, mul_inv, ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Correction factor above. -/
def upf (m : ℕ) (t : ℝ) : ℝ := (√t ^ (3 * m))⁻¹ * (t ^ 3)⁻¹

theorem Wm_up {t β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    cH ^ 4 * (cH ^ nO N * (gN N (t * β) * Jc N (t * β) 1)) ≤ ENNReal.ofReal (upf (nO N) t) * Wm N β := by
  have h1 := Jc_scale (N := N) (β := t * β) (ρ := 1) ((one_le_inv₀ ht).2 ht1) zero_le_one
  rw [inv_mul_cancel_left₀ ht.ne'] at h1
  have h2 : Jc N (t * β) 1 ≤ ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β 1 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have : (t ^ 3)⁻¹ * ((t⁻¹) ^ 3)⁻¹ = 1 := by field_simp
    rw [this, ENNReal.ofReal_one, one_mul]
  have := Real.sqrt_pos.2 ht
  calc _ ≤ cH ^ 4 * (cH ^ nO N * (gN N (t * β) * (ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β 1))) := by gcongr
    _ = _ := by rw [gN_mul ht, upf, ENNReal.ofReal_mul (by positivity), Wm]; ring

/-- Correction factor below. -/
def lof (m : ℕ) (t : ℝ) : ℝ := √t ^ (3 * m) * t ^ 3

theorem Wm_lo {t β : ℝ} (ht : 1 ≤ t) :
    Wm N β ≤ ENNReal.ofReal (lof (nO N) t) * (cH ^ 4 * (cH ^ nO N * (gN N (t * β) * Jc N (t * β) 1))) := by
  have ht0 : 0 < t := by linarith
  have h1 := Jc_scale (N := N) (β := β) (ρ := 1) ht zero_le_one
  have h2 : Jc N β 1 ≤ ENNReal.ofReal (t ^ 3) * Jc N (t * β) 1 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
      one_mul]
  have hs := Real.sqrt_pos.2 ht0
  have h3 : gN N β = ENNReal.ofReal (√t ^ (3 * nO N)) * gN N (t * β) := by
    rw [gN_mul ht0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]
  calc _ ≤ cH ^ 4 * (cH ^ nO N * (gN N β * (ENNReal.ofReal (t ^ 3) * Jc N (t * β) 1))) := by
        unfold Wm; gcongr
    _ = _ := by rw [h3, lof, ENNReal.ofReal_mul (by positivity)]; ring

/-- **Upper half.** -/
theorem asymp_upper {η : ℝ} (hη : 0 < η) : ∀ᶠ β : ℝ in atTop, Zup N β ≤ ENNReal.ofReal (1 + η) * Wm N β := by
  -- the size of the neighbourhood
  have hcont : ContinuousAt (fun ρ : ℝ => upf (nO N) (1 - CL N * ρ)) 0 := by
    unfold upf
    refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by simp)) (ContinuousAt.inv₀ (by fun_prop) (by simp))
  have h1 : ∀ᶠ ρ : ℝ in 𝓝 0, upf (nO N) (1 - CL N * ρ) < 1 + η / 2 :=
    hcont.eventually_lt continuousAt_const (by simp [upf]; linarith)
  have h2 : ∀ᶠ ρ : ℝ in 𝓝 0, CL N * ρ < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  have h3 : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < 1 := eventually_lt_nhds one_pos
  obtain ⟨ρ, ⟨⟨h1, h2⟩, h3⟩, hρ⟩ := ((((h1.and h2).and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hρ : 0 < ρ := hρ
  have hK := KS_ge_one N
  obtain ⟨C, β₀, hC, hβ₀, hfar⟩ := far_part (N := N) (s := (ρ / 8) ^ 2 / 2) (by positivity)
  have hc : 0 < ρ ^ 2 / (32 * KS N ^ 2) := by positivity
  filter_upwards [exp_le_Pw hc (nO N), Wm_large (N := N) ((1 + C) / (η / 2)), eventually_ge_atTop β₀,
    eventually_gt_atTop 0] with β he hW hβ hβ0
  have hCL := CL_nonneg N
  have hP := Pw_pos (m := nO N) hβ0
  have hrem : ENNReal.ofReal (Pw (nO N) β) + ENNReal.ofReal (C * Pw (nO N) β) ≤
      ENNReal.ofReal (η / 2) * Wm N β := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hW _)
    rw [← ENNReal.ofReal_add hP.le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hup := core_upper (N := N) hβ0 (s := ρ / 8) (by positivity) (by linarith) h3.le h2
  have hmono : Jc N ((1 - CL N * ρ) * β) (ρ / 8) ≤ Jc N ((1 - CL N * ρ) * β) 1 :=
    lintegral_mono_set (Rg_mono (by positivity) (by linarith))
  have hmain : Ic N β (ρ / 8) ρ ≤ ENNReal.ofReal (1 + η / 2) * Wm N β := by
    refine hup.trans (le_trans ?_ ((Wm_up (N := N) (t := 1 - CL N * ρ) (by linarith)
      (by have := mul_nonneg hCL hρ.le; linarith)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1.le) _)))
    gcongr
  refine (Zup_split hρ h3.le hβ0.le).trans ?_
  calc _ ≤ ENNReal.ofReal (1 + η / 2) * Wm N β + ENNReal.ofReal (η / 2) * Wm N β :=
        add_le_add hmain ((add_le_add (ENNReal.ofReal_le_ofReal he) (hfar β hβ)).trans hrem)
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

theorem absorb {W Z a : ℝ≥0∞} {ε : ℝ} (hW : W ≠ ∞) (h0 : 0 < ε) (hε1 : ε < 1)
    (h : W ≤ a * Z + ENNReal.ofReal ε * W) : W ≤ ENNReal.ofReal ((1 - ε)⁻¹) * (a * Z) := by
  have hpos : 0 < 1 - ε := by linarith
  have h1 : ENNReal.ofReal (1 - ε) * W ≤ a * Z := by
    have e : ENNReal.ofReal (1 - ε) * W + ENNReal.ofReal ε * W = W := by
      rw [← add_mul, ← ENNReal.ofReal_add hpos.le h0.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    have ht : ENNReal.ofReal ε * W ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
    exact ENNReal.le_of_add_le_add_right ht (e.trans_le h)
  calc W = ENNReal.ofReal ((1 - ε)⁻¹) * (ENNReal.ofReal (1 - ε) * W) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

/-- The Gaussian integral over all constant modes in `Rg s` and all link variables, minus its tail. -/
theorem gauss_lower {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    gN N β * Jc N β 1 ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N ρ, ex (-(β / 2 * Qd h y))) +
      ENNReal.ofReal (C * Pw (nO N) β) := by
  obtain ⟨C1, hC1, h1⟩ := Jc_far (N := N) hs one_pos
  obtain ⟨c, C2, hc, hC2, h2⟩ := qd_tail (N := N)
  have hvol : volume (Rg s) ≠ ∞ := by
    rw [Rg_eq_pi, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => vol_Bl_ne_top s
  set v := (volume (Rg s)).toReal with hv
  set a := (AN N).toReal with ha
  refine ⟨a * C1 + C2 * v + 1, by positivity, ?_⟩
  filter_upwards [exp_small (c := c * ρ ^ 2) (by positivity) 3, eventually_gt_atTop 0] with β he hβ
  have hq : 0 < √β := Real.sqrt_pos.2 hβ
  have e1 : Jc N β 1 ≤ Jc N β s + ENNReal.ofReal (C1 / β ^ 3) := by
    refine le_trans ?_ (add_le_add le_rfl (h1 β hβ))
    unfold Jc
    refine le_trans (lintegral_mono_set ?_) (lintegral_union_le _ _ _)
    intro x hx
    by_cases h : x ∈ Rg s
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have e2 : gN N β * Jc N β s ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N ρ, ex (-(β / 2 * Qd h y))) +
      ENNReal.ofReal (C2 * v * Pw (nO N) β) := by
    unfold Jc
    rw [← lintegral_const_mul' _ _ (gN_ne_top _)]
    have e3 : ∀ h ∈ Rg s, gN N β * ex (-(β / 2 * Wh N h)) ≤ (∫⁻ y in Sm N ρ, ex (-(β / 2 * Qd h y))) +
        ENNReal.ofReal (C2 * Pw (nO N) β) := fun h _ => by
      rw [mul_comm, gN, ← qd_int hβ h, ← lintegral_add_compl _ (measurableSet_Sm ρ)]
      refine add_le_add le_rfl ((h2 β ρ h hβ).trans (ENNReal.ofReal_le_ofReal ?_))
      have : Real.exp (-(c * β * ρ ^ 2)) ≤ (β ^ 3)⁻¹ := by
        have e : c * β * ρ ^ 2 = c * ρ ^ 2 * β := by ring
        rw [e]; exact he
      calc _ ≤ (β ^ 3)⁻¹ * (C2 * (√β ^ (3 * nO N))⁻¹) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by rw [Pw]; ring
    refine (setLIntegral_mono' (measurableSet_Rg s) e3).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine add_le_add le_rfl (le_of_eq ?_)
    rw [← ENNReal.ofReal_toReal hvol, ← hv, ← ENNReal.ofReal_mul (mul_nonneg hC2.le (Pw_pos hβ).le)]
    congr 1; ring
  calc _ ≤ gN N β * (Jc N β s + ENNReal.ofReal (C1 / β ^ 3)) := by gcongr
    _ = gN N β * Jc N β s + gN N β * ENNReal.ofReal (C1 / β ^ 3) := mul_add _ _ _
    _ ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N ρ, ex (-(β / 2 * Qd h y))) + ENNReal.ofReal (C2 * v * Pw (nO N) β) +
        ENNReal.ofReal (a * C1 * Pw (nO N) β) := by
        refine add_le_add e2 (le_of_eq ?_)
        rw [gN, ← ENNReal.ofReal_toReal (AN_ne_top (N := N)), ← ha, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Pw]; field_simp
    _ ≤ _ := by
        have := Pw_pos (m := nO N) hβ
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        nlinarith

/-- **Lower half.** -/
theorem asymp_lower {η : ℝ} (hη : 0 < η) : ∀ᶠ β : ℝ in atTop, Wm N β ≤ ENNReal.ofReal (1 + η) * Zup N β := by
  set m := nO N with hm
  let f : ℝ → ℝ := fun ρ => lof m (1 + CL N * ρ) * ((1 + ρ ^ 2) ^ 2) ^ (4 + m)
  have hcont : ContinuousAt f 0 := by
    have : Continuous f := by simp only [f]; unfold lof; fun_prop
    exact this.continuousAt
  -- the size of the neighbourhood
  have h1 : ∀ᶠ ρ : ℝ in 𝓝 0, f ρ < 1 + η / 2 :=
    hcont.eventually_lt continuousAt_const (by simp [f, lof]; linarith)
  have h3 : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < 1 := eventually_lt_nhds one_pos
  obtain ⟨ρ, ⟨h1, h3⟩, hρ⟩ := (((h1.and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hρ : 0 < ρ := hρ
  have hCL := CL_nonneg N
  set t := 1 + CL N * ρ with ht
  have ht1 : 1 ≤ t := by have := mul_nonneg hCL hρ.le; linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨C, hC, hg⟩ := gauss_lower (N := N) (s := ρ / 2) (ρ := ρ / 2) (by positivity) (by positivity)
  have hg' := (tendsto_id.const_mul_atTop ht0).eventually hg
  set k : ℝ≥0∞ := cH ^ 4 * cH ^ m with hk
  have hkt : k ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) (ENNReal.pow_ne_top cH_ne_top)
  have hlo : 0 ≤ lof m t := by unfold lof; positivity
  -- the absorbed error
  set ε : ℝ := 1 - (1 + η / 2) / (1 + η) with hε
  have hε0 : 0 < ε := by rw [hε, sub_pos, div_lt_one (by positivity)]; linarith
  have hε1 : ε < 1 := by have : 0 < (1 + η / 2) / (1 + η) := by positivity
                         linarith
  filter_upwards [hg', Wm_large (N := N) (lof m t * (k.toReal * C) / ε), eventually_gt_atTop 0] with β hgβ hW hβ
  have hPt : Pw m (t * β) ≤ Pw m β := by
    have h0 := Real.sqrt_pos.2 hβ
    have h5 : β ≤ t * β := le_mul_of_one_le_left hβ.le ht1
    unfold Pw
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (Real.sqrt_le_sqrt h5) _))
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hβ.le h5 _)) (by positivity) (by positivity)
  have hP := Pw_pos (m := m) hβ
  set X := ∫⁻ h in Rg (ρ / 2), ∫⁻ y in Sm N (ρ / 2), ex (-(t * β / 2 * Qd h y)) with hX
  have hcl := (core_lower (N := N) hβ (s := ρ / 2) (by positivity) le_rfl h3.le).trans (Ic_le_Zup β _ _)
  rw [← ht, ← hX] at hcl
  have hdpos : (0 : ℝ) < ((1 + ρ ^ 2) ^ 2) ^ (4 + m) := by positivity
  have hkX : k * X ≤ ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * Zup N β := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hcl _)
    have : ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * (dn ρ ^ 4 * dn ρ ^ m) = 1 := by
      rw [← pow_add, dn, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        mul_inv_cancel₀ (by positivity), one_pow, ENNReal.ofReal_one]
    calc k * X = ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * (dn ρ ^ 4 * dn ρ ^ m) * (k * X) := by
          rw [this, one_mul]
      _ = _ := by rw [hk]; ring
  have hmain : Wm N β ≤ ENNReal.ofReal (1 + η / 2) * Zup N β + ENNReal.ofReal ε * Wm N β := by
    refine (Wm_lo ht1).trans ?_
    calc _ ≤ ENNReal.ofReal (lof m t) * (cH ^ 4 * (cH ^ m * (X + ENNReal.ofReal (C * Pw m (t * β))))) := by
          gcongr; exact hgβ
      _ = ENNReal.ofReal (lof m t) * (k * X) + ENNReal.ofReal (lof m t) * (k * ENNReal.ofReal (C * Pw m (t * β))) := by
          rw [hk]; ring
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · refine (mul_le_mul_right hkX _).trans ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul hlo]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1.le) _
          · refine le_trans ?_ (mul_le_mul_right hW _)
            rw [← ENNReal.ofReal_toReal hkt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hlo,
              ← ENNReal.ofReal_mul hε0.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ lof m t * (k.toReal * (C * Pw m β)) := by gcongr
              _ = _ := by have := hε0.ne'; rw [← hm]; field_simp
  refine (absorb (Wm_ne_top hβ.le) hε0 hε1 hmain).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith)]
  congr 2
  rw [hε, sub_sub_cancel]; field_simp

end YangMills.TrackWC
