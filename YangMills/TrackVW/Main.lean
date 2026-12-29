import YangMills.TrackVW.Core
import YangMills.TrackVW.Weights
import YangMills.TrackVL.Assemble

/-!
# Track VW, part 9: the step inequality on boxes up to a power of `β`

`step_beta`: the conclusion of Track VL's `step_power`, with no hypothesis, for every scale factor and box with the gap `Gap b L₀`.
`step_beta_two`, `step_beta_three`: the two cases in which the gap is proved.

`ValleyLaw` is not proved and not used. It asks for an error `β^(-a)`; an error `1/Q` with `Q = 2^31 (b L)^8` is enough, because the core of the
constant modes is the same integral for the two boxes.

This is weak coupling. The boxes are a small power of `β`, far below the correlation length `exp (const β)`. It says nothing about the
infrared problem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackWC YangMills.TrackD YangMills.TrackVL YangMills.TrackF
open scoped ENNReal

namespace YangMills.TrackVW

/-! ## Two boxes of the same shape -/

theorem dB_pt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {L b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (hB : Bx L N)
    {φ : Fin 4 → ℝ} (h3 : ∀ μ, |φ μ| ≤ Real.pi) (h2 : ∀ μ, φ μ ≠ 0) :
    |(rho (fun μ => b * N μ) φ ^ 2)⁻¹ - (rho N φ ^ 2)⁻¹| ≤ 2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2 * mj φ := by
  have h0 : φ ≠ 0 := fun h => h2 0 (congrFun h 0)
  set S := ∑ μ, φ μ ^ 2 with hS
  have hS0 : 0 < S := lt_of_lt_of_le (by have := h2 0; positivity)
    (single_le_sum (f := fun μ => φ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  have hK := K3_pos
  refine (inv_sq_sub (m := S / 144) (by positivity) (rho_ge hB h3 h0)
    (rho_ge (hB.scale (NeZero.ne b)) h3 h0) (rho_compare hB h3 h0)).trans ?_
  calc _ = 2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2 * S⁻¹ := by rw [← hS]; field_simp
    _ ≤ _ := by gcongr; exact inv_le_mj h2

theorem lint_mj : ∫⁻ θ in Ub, ENNReal.ofReal (mj fun μ => 2 * θ μ) ≠ ∞ := by
  have hm : Measurable fun φ : Fin 4 → ℝ => ENNReal.ofReal (mj φ) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold mj
    exact Finset.measurable_fun_prod _ fun μ _ => ((measurable_pi_apply μ).norm.sqrt).inv
  have h1 : ∫⁻ φ in Hb, ENNReal.ofReal (mj φ) ≠ ∞ := integrableOn_mj.lintegral_lt_top.ne
  have h2 := lintegral_scale (volume : Measure (Fin 4 → ℝ)) (hm.indicator measurableSet_Hb) (two_pos)
  rw [lintegral_indicator measurableSet_Hb] at h2
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1) (le_trans ?_ h2.le)
  rw [← lintegral_indicator measurableSet_Ub]
  refine lintegral_mono fun θ => ?_
  by_cases h : θ ∈ Ub
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (2 : ℝ) • θ ∈ Hb from mem_Hb.2 (two_mem h))]
    exact le_rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le

/-- **The valley in two boxes of the same shape.** -/
theorem V_cmp : ∃ K : ℝ, 0 < K ∧ ∀ (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (L b : ℕ) [NeZero b],
    (N' = fun μ => b * N μ) → Bx L N → ∀ s, Vv N' s ≤ Vv N s + ENNReal.ofReal (K / (L : ℝ) ^ 2) ∧
      Vv N s ≤ Vv N' s + ENNReal.ofReal (K / (L : ℝ) ^ 2) := by
  set I := (∫⁻ θ in Ub, ENNReal.ofReal (mj fun μ => 2 * θ μ)).toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hK := K3_pos
  refine ⟨2 * 144 ^ 2 * K3 * (I + 1), by positivity, fun N N' _ _ L b _ e hB s => ?_⟩
  subst e
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  set C := 2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hS : MeasurableSet (Ub ∩ RR s) := measurableSet_Ub.inter (measurableSet_RR s)
  have hJ : ∫⁻ θ in Ub ∩ RR s, ENNReal.ofReal (C * mj fun μ => 2 * θ μ) ≤ ENNReal.ofReal (2 * 144 ^ 2 * K3 * (I + 1) / (L : ℝ) ^ 2) := by
    simp only [ENNReal.ofReal_mul hC0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_mono_set Set.inter_subset_left) _).trans ?_
    rw [← ENNReal.ofReal_toReal lint_mj, ← hI, ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC, div_mul_eq_mul_div]; gcongr; linarith
  have key : ∀ (f g : (Fin 4 → ℝ) → ℝ), Measurable (fun θ => ENNReal.ofReal (g θ)) →
      (∀ᵐ θ ∂(volume.restrict (Ub ∩ RR s)), f θ - g θ ≤ C * mj fun μ => 2 * θ μ) → (∀ θ, 0 ≤ g θ) →
        ∫⁻ θ in Ub ∩ RR s, ENNReal.ofReal (f θ) ≤ (∫⁻ θ in Ub ∩ RR s, ENNReal.ofReal (g θ)) +
          ENNReal.ofReal (2 * 144 ^ 2 * K3 * (I + 1) / (L : ℝ) ^ 2) := fun f g hg h h0 => by
    refine le_trans ?_ (add_le_add le_rfl hJ)
    rw [← lintegral_add_left hg]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with θ hθ
    rw [← ENNReal.ofReal_add (h0 θ) (mul_nonneg hC0 (mj_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hae : ∀ᵐ θ ∂(volume.restrict (Ub ∩ RR s)), |(rho (fun μ => b * N μ) (fun μ => 2 * θ μ) ^ 2)⁻¹ - (rho N (fun μ => 2 * θ μ) ^ 2)⁻¹| ≤
      C * mj fun μ => 2 * θ μ := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_ne] with θ h1 h2
    exact dB_pt hB (two_mem h1.1) fun μ => mul_ne_zero two_ne_zero (h2 μ)
  constructor
  · refine key _ _ (measurable_Rw N) ?_ fun θ => by positivity
    filter_upwards [hae] with θ hθ using (abs_le.1 hθ).2
  · refine key _ _ (measurable_Rw _) ?_ fun θ => by positivity
    filter_upwards [hae] with θ hθ
    linarith [(abs_le.1 hθ).1]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- Constant modes: core plus valley. -/
def Tz (β s : ℝ) : ℝ≥0∞ := Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * Vv N s

/-- **The constant modes in two boxes of the same shape.** The core is the same integral. -/
theorem T_cmp {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (L b : ℕ) [NeZero b],
    (N' = fun μ => b * N μ) → Bx L N → kap N' = kap N → kap N ≤ 4 * (2 * Real.pi) ^ 4 → ∀ β s : ℝ, 0 < β → 0 < s → 1 ≤ Real.log β →
      ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) ≤ Jc N β s →
        0 < (Tz N β s).toReal ∧ 0 < (Tz N' β s).toReal ∧
          |Real.log (Tz N' β s).toReal - Real.log (Tz N β s).toReal| ≤ K / ((L : ℝ) ^ 2 * Real.log β) := by
  obtain ⟨K, hK, hV⟩ := V_cmp
  have hp := Real.pi_pos
  refine ⟨4 * (2 * Real.pi) ^ 4 * K * (2 / c), by positivity, fun N N' _ _ L b _ e hB hk hk1 β s hβ hs hy hJ => ?_⟩
  obtain ⟨v1, v2⟩ := hV N N' L b e hB s
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  have hJe : Jc N' β s = Jc N β s := Jc_mul e β s
  have hB' : Bx (b * L) N' := by subst e; exact hB.scale (NeZero.ne b)
  have hkp := kap_pos (N := N)
  set η := 4 * (2 * Real.pi) ^ 4 * K * (2 / c) / ((L : ℝ) ^ 2 * Real.log β) with hη
  have hη0 : 0 < η := by positivity
  have hJ0 : 0 < ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) := ENNReal.ofReal_pos.2 (by positivity)
  have hf : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (l : ℕ), Bx l M → Tz M β s ≠ ∞ := fun M _ l hM =>
    ENNReal.add_ne_top.2 ⟨Jc_ne_top hβ.le, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Vv_ne_top hM hs)⟩
  have small : ∀ X, Jc N β s ≤ X → ENNReal.ofReal (kap N / β ^ 3) * ENNReal.ofReal (K / (L : ℝ) ^ 2) ≤ ENNReal.ofReal η * X := fun X hX => by
    refine le_trans ?_ (mul_le_mul_right (hJ.trans hX) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ 4 * (2 * Real.pi) ^ 4 / β ^ 3 * (K / (L : ℝ) ^ 2) := by gcongr
      _ = _ := by rw [hη]; field_simp
  have step : ∀ (V V' : ℝ≥0∞), V' ≤ V + ENNReal.ofReal (K / (L : ℝ) ^ 2) → Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * V' ≤
      ENNReal.ofReal (1 + η) * (Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * V) := fun V V' h => by
    rw [ENNReal.ofReal_add zero_le_one hη0.le, ENNReal.ofReal_one, add_mul, one_mul]
    calc _ ≤ Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * (V + ENNReal.ofReal (K / (L : ℝ) ^ 2)) := by gcongr
      _ = Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * V + ENNReal.ofReal (kap N / β ^ 3) * ENNReal.ofReal (K / (L : ℝ) ^ 2) := by ring
      _ ≤ _ := add_le_add le_rfl (small _ le_self_add)
  have t1 : Tz N' β s ≤ ENNReal.ofReal (1 + η) * Tz N β s := by unfold Tz; rw [hJe, hk]; exact step _ _ v1
  have t2 : Tz N β s ≤ ENNReal.ofReal (1 + η) * Tz N' β s := by unfold Tz; rw [hJe, hk]; exact step _ _ v2
  have p1 : 0 < (Tz N β s).toReal := ENNReal.toReal_pos ((hJ0.trans_le (hJ.trans le_self_add)).ne') (hf N L hB)
  obtain ⟨p2, p3⟩ := ratio_log hη0 (hf N L hB) (hf N' _ hB') p1 t1 t2
  exact ⟨p1, p2, p3⟩

/-! ## Logarithms -/

theorem Bq.mono {Q Q' : ℝ} (h : Bq Q N) (hQ : Q ≤ Q') : Bq Q' N :=
  ⟨h.one.trans hQ, h.links.trans hQ, h.ks.trans hQ, h.cl.trans hQ, h.plaq.trans hQ⟩

theorem Gx.mono {k k' Q β : ℝ} (h : Gx k Q β) (hQ : 1 ≤ Q) (hk : k' ≤ k) : Gx k' Q β where
  pos := h.pos
  one := h.one
  box := by
    have := h.one
    refine le_trans ?_ h.box
    gcongr

/-- Couplings within a factor 2. -/
theorem Gx.near {k Q β β' : ℝ} (h : Gx (4 * k) Q β) (hk : 0 ≤ k) (hQ : 1 ≤ Q) (h2l : 2 ≤ Real.log β) (h1 : β / 2 ≤ β') (h2 : β' ≤ 2 * β) :
    Gx k Q β' := by
  have hβ := h.pos
  have hβ' : 0 < β' := by linarith
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have a1 : Real.log β - 1 ≤ Real.log β' := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div hβ.ne' two_ne_zero] at this; linarith
  have a2 : Real.log β' ≤ Real.log β + 1 := by
    have := Real.log_le_log hβ' h2
    rw [Real.log_mul two_ne_zero hβ.ne'] at this; linarith
  refine ⟨hβ', by linarith, ?_⟩
  have h3 : β ^ (1 / 5 : ℝ) / 2 ≤ β' ^ (1 / 5 : ℝ) := by
    have h4 : (β / 2) ^ (1 / 5 : ℝ) ≤ β' ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    refine le_trans ?_ h4
    rw [Real.div_rpow hβ.le (by norm_num)]
    have h5 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    gcongr
  have h4 := h.box
  have h5 : 0 ≤ k * Q ^ 10 := by positivity
  have h6 : k * Q ^ 10 * Real.log β' ≤ k * Q ^ 10 * (2 * Real.log β) := by gcongr; linarith
  linarith

theorem Wz_Tz (β s : ℝ) : Wz N β s = cH ^ 4 * (Gf N β * Tz N β s) := rfl

theorem Wz_pos {L : ℕ} (hB : Bx L N) {c β s : ℝ} (hc : 0 < c) (hβ : 0 < β) (hs : 0 < s) (hy : 1 ≤ Real.log β)
    (hJ : ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) ≤ Jc N β s) : 0 < (Wz N β s).toReal := by
  have hJ0 : 0 < ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) := ENNReal.ofReal_pos.2 (by positivity)
  exact ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero _ cH_pos) (mul_ne_zero (Gf_ne_zero hβ) (hJ0.trans_le (hJ.trans le_self_add)).ne'))
    (Wz_ne_top hB hβ hs)

/-- **Logarithm of the partition function**, boxes up to a power of `β`. -/
theorem logs_w {c : ℝ} (hc : 0 < c) : ∃ k : ℝ, 2 ^ 40 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) (Q β : ℝ),
    Bxs L c Q N → 8 ≤ Q → Gx k Q β → ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) ≤ Jc N β (sq' Q) ∧
      0 < (Wz N β (sq' Q)).toReal ∧ |Real.log (zR N β) - (Real.log 16 + Real.log (Wz N β (sq' Q)).toReal)| ≤ 9 / Q := by
  obtain ⟨k₁, hk₁, h1⟩ := Zup_hi hc
  obtain ⟨k₂, hk₂, h2⟩ := Zup_lo hc
  have he := Real.exp_pos 16
  refine ⟨2 ^ 40 + Real.exp 16 + k₁ + k₂, by linarith, fun N _ L Q β hN hQ8 hG => ?_⟩
  have hQ1 := hN.2.2.one
  have hβ := hG.pos
  have h := hG.nm (by linarith) hQ1
  obtain ⟨c1, c2⟩ := h.core hQ1 (by linarith) (by linarith) (by linarith)
  have hs := sq_pos hQ1
  have hJ := Jc_ge hN.2.1 hc hβ hs c1 c2
  have hW := Wz_pos hN.1 hc hβ hs hG.one hJ
  refine ⟨hJ, hW, ?_⟩
  have a1 := h1 N L Q β hN hQ8 (hG.mono hQ1 (by linarith))
  have a2 := h2 N L Q β hN hQ8 (hG.mono hQ1 (by linarith))
  have hZ : Zup N β ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zup_le_one β hβ.le)
  have hWt := Wz_ne_top hN.1 hβ hs
  have b1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ex_ne_top _) hWt) a1
  have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ex_ne_top _) hZ) a2
  rw [ENNReal.toReal_mul, ex_ofReal, ENNReal.toReal_ofReal (Real.exp_pos _).le] at b1 b2
  have hZ0 : 0 < (Zup N β).toReal := by
    by_contra h0
    have : (Zup N β).toReal = 0 := le_antisymm (not_lt.1 h0) ENNReal.toReal_nonneg
    rw [this, mul_zero] at b2; linarith
  have d1 := Real.log_le_log hZ0 b1
  have d2 := Real.log_le_log hW b2
  rw [Real.log_mul (Real.exp_pos _).ne' hW.ne', Real.log_exp] at d1
  rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at d2
  have d3 : 7 / Q ≤ 9 / Q := by gcongr; norm_num
  rw [zR, Zl_eq, ENNReal.toReal_mul, Real.log_mul (by norm_num) hZ0.ne', show (16 : ℝ≥0∞).toReal = 16 by norm_num]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem zR_up_w {L : ℕ} (hB : Bx L N) {t β s e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ : 0 < β) (hs : 0 < s) (b3 : 0 < (Wz N (t * β) s).toReal)
    (b4 : 0 < (Wz N β s).toReal)
    (b2 : |Real.log (zR N (t * β)) - (Real.log 16 + Real.log (Wz N (t * β) s).toReal)| ≤ e)
    (b1 : |Real.log (zR N β) - (Real.log 16 + Real.log (Wz N β s).toReal)| ≤ e) :
    Real.log (zR N (t * β)) ≤ Real.log (zR N β) + Real.log (upf (nO N) t) + 2 * e := by
  have h1 := Wz_up (N := N) (β := β) ht ht1 hs.le
  have hst := Real.sqrt_pos.2 ht
  have hu : 0 < upf (nO N) t := by unfold upf; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wz_ne_top hB hβ hs)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b3 h2
  rw [Real.log_mul hu.ne' b4.ne'] at h3
  have := (abs_le.1 b1).1
  have := (abs_le.1 b2).2
  linarith

theorem zR_lo_w {L : ℕ} (hB : Bx L N) {t β s e : ℝ} (ht : 1 ≤ t) (hβ : 0 < β) (hs : 0 < s) (b3 : 0 < (Wz N (t * β) s).toReal)
    (b4 : 0 < (Wz N β s).toReal)
    (b2 : |Real.log (zR N (t * β)) - (Real.log 16 + Real.log (Wz N (t * β) s).toReal)| ≤ e)
    (b1 : |Real.log (zR N β) - (Real.log 16 + Real.log (Wz N β s).toReal)| ≤ e) :
    Real.log (zR N β) ≤ Real.log (zR N (t * β)) + Real.log (lof (nO N) t) + 2 * e := by
  have ht0 : 0 < t := by linarith
  have h1 := Wz_lo (N := N) (β := β) ht hs.le
  have hst := Real.sqrt_pos.2 ht0
  have hu : 0 < lof (nO N) t := by unfold lof; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wz_ne_top hB (by positivity) hs)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b4 h2
  rw [Real.log_mul hu.ne' b3.ne'] at h3
  have := (abs_le.1 b1).2
  have := (abs_le.1 b2).1
  linarith

set_option maxHeartbeats 800000 in
/-- **Comparison with the Wilson weight**, boxes up to a power of `β`. -/
theorem compare_w {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ k : ℝ, 2 ^ 40 ≤ k ∧
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) (Q β ε δ : ℝ), Bxs L c₀ Q N → 8 ≤ Q → Gx k Q β → 2 ≤ Real.log β →
      0 < ε → ε ≤ 1 / Q ^ 2 → 1 / √β ≤ δ → ∀ (g : TrackD.S2 → ℝ) (c : ℝ), Continuous g → (∀ u, 0 < g u) → 0 < c →
        Bd ε δ β c g → |Real.log (ZW UGroup.su2 g 1 N) - (cP N * Real.log c + Real.log (zR N β))| ≤ 28 / Q := by
  obtain ⟨k, hk, hL⟩ := logs_w hc₀
  refine ⟨4 * k, by linarith, fun N _ L Q β ε δ hN hQ8 hG hy2 hε hεQ hδ g c hg hg0 hc hB => ?_⟩
  obtain ⟨hBx, hJ, hQ⟩ := id hN
  have hQ1 := hQ.one
  have hβ := hG.pos
  have hm := hQ.links
  have hQ0 : 0 < Q := by linarith
  have hs := sq_pos hQ1
  have hQi : 1 / Q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQ8
  have hεQ' : ε * Q ≤ 1 / Q := by
    calc ε * Q ≤ 1 / Q ^ 2 * Q := by gcongr
      _ = _ := by field_simp
  have hε8 : ε ≤ 1 / 8 := by nlinarith
  -- size of the coupling
  have hβQ : (14 * Q) ^ 2 ≤ β := by
    have h := hG.nm (by linarith) hQ1
    have h1 := h.xk hQ1 (by linarith) (a := 2) (by norm_num)
    have h2 := h.xβ hQ1 (by linarith)
    have h3 : 196 * Q ^ 2 ≤ 4 * k * Q ^ 2 := by gcongr; linarith
    nlinarith
  have hk0 : 0 ≤ k := by linarith
  have g0 : Gx k Q β := hG.near hk0 hQ1 hy2 (by linarith) (by linarith)
  have g1 : Gx k Q ((1 - ε) * β) := hG.near hk0 hQ1 hy2 (by nlinarith) (by nlinarith)
  have g2 : Gx k Q ((1 + ε) * β) := hG.near hk0 hQ1 hy2 (by nlinarith) (by nlinarith)
  have g3 : Gx k Q (1 / 2 * ((1 + ε) * β)) := hG.near hk0 hQ1 hy2 (by nlinarith) (by nlinarith)
  obtain ⟨-, w0, l0⟩ := hL N L Q _ hN hQ8 g0
  obtain ⟨-, w1, l1⟩ := hL N L Q _ hN hQ8 g1
  obtain ⟨-, w2, l2⟩ := hL N L Q _ hN hQ8 g2
  obtain ⟨-, w3, l3⟩ := hL N L Q _ hN hQ8 g3
  have hup := zR_up_w (N := N) hBx (t := 1 - ε) (by linarith) (by linarith) hβ hs w1 w0 l1 l0
  have hlo := zR_lo_w (N := N) hBx (t := 1 + ε) (by linarith) hβ hs w2 w0 l2 l0
  have hhalf := zR_up_w (N := N) hBx (t := 1 / 2) (β := (1 + ε) * β) (by norm_num) (by norm_num) (by positivity) hs w3 w2 l3 l2
  have b1 := log_upf_le hQ8 hm hε.le hεQ
  have b2 := log_lof_le hQ8 hm hε.le hεQ
  have hcPε : cP N * ε ≤ 1 / Q := by
    refine le_trans ?_ hεQ'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by have := hQ.plaq; unfold cP; linarith) hε.le
  have hκ : 0 ≤ (1 + ε) * β := by positivity
  have u1 := ZW_upper (N := N) hg hg0 hB
  have v1 := ZW_lower (N := N) hg hg0 hc hκ hB
  have hZ : 0 < ZW UGroup.su2 g 1 N := by
    rw [ZW_int]; exact integral_pos_of_cont _ (cont_prod hg) fun U => Finset.prod_pos fun p _ => hg0 _
  have z0 := zR_pos (N := N) β
  have z1 := zR_pos (N := N) ((1 - ε) * β)
  have z2 := zR_pos (N := N) ((1 + ε) * β)
  have hcP : 0 < c ^ cP N := by positivity
  have e6 : 6 / Q = 6 * (1 / Q) := by ring
  have e9 : 9 / Q = 9 * (1 / Q) := by ring
  have e28 : 28 / Q = 28 * (1 / Q) := by ring
  rw [e6] at b1 b2
  rw [e9] at hup hlo hhalf
  -- upper
  have u2 := Real.log_le_log hZ u1
  rw [Real.log_mul (by positivity) z1.ne', Real.log_mul hcP.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at u2
  -- lower
  set D := upf (nO N) (1 / 2) * Real.exp 3 with hD
  have hD0 : 0 < upf (nO N) (1 / 2) := by unfold upf; have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2); positivity
  have h4 : zR N ((1 + ε) * β / 2) ≤ D * zR N ((1 + ε) * β) := by
    rw [show 1 / 2 * ((1 + ε) * β) = (1 + ε) * β / 2 by ring] at hhalf
    have h5 := Real.exp_le_exp.2 (hhalf.trans (by linarith :
      _ ≤ Real.log (zR N ((1 + ε) * β)) + (Real.log (upf (nO N) (1 / 2)) + 3)))
    rw [Real.exp_log (zR_pos _), Real.exp_add, Real.exp_add, Real.exp_log z2, Real.exp_log hD0] at h5
    exact h5.trans_eq (mul_comm _ _)
  have hs0 := Real.sqrt_pos.2 hβ
  have herr : Real.exp (-((1 + ε) * β * δ / 2)) * D ≤ 3 * (1 / (2 * Q)) := by
    have h5 : √β ≤ β * δ := by
      calc √β = β * (1 / √β) := by rw [mul_one_div, Real.div_sqrt]
        _ ≤ _ := by gcongr
    have h6 : Real.exp (-((1 + ε) * β * δ / 2)) ≤ Real.exp (-(√β / 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (by nlinarith [mul_nonneg hε.le (hs0.le.trans h5)]))
    have h7 : D = upf (nO N) (1 / 2) * Real.exp 2 * Real.exp 1 := by
      rw [hD, mul_assoc, ← Real.exp_add]; norm_num
    have h8 := exp_err (m := nO N) hQ8 hm hβQ
    have h9 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc _ ≤ Real.exp (-(√β / 2)) * D := by gcongr
      _ = Real.exp (-(√β / 2)) * (upf (nO N) (1 / 2) * Real.exp 2) * Real.exp 1 := by rw [h7]; ring
      _ ≤ 1 / (2 * Q) * 3 := by gcongr
      _ = _ := by ring
  have hx : 1 / (2 * Q) = 1 / 2 * (1 / Q) := by field_simp
  have hx0 : 0 < 1 / Q := by positivity
  have h6 : (1 - 3 * (1 / (2 * Q))) * zR N ((1 + ε) * β) ≤ zR N ((1 + ε) * β) -
      Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) := by
    have h7 : Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) ≤ 3 * (1 / (2 * Q)) * zR N ((1 + ε) * β) := by
      calc _ ≤ Real.exp (-((1 + ε) * β * δ / 2)) * (D * zR N ((1 + ε) * β)) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = Real.exp (-((1 + ε) * β * δ / 2)) * D * zR N ((1 + ε) * β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right herr z2.le
    linarith
  have hx1 : 0 < 1 - 3 * (1 / (2 * Q)) := by rw [hx]; linarith
  have h8 : -(3 * (1 / Q)) ≤ Real.log (1 - 3 * (1 / (2 * Q))) := by
    have := log_inv_le (x := 3 * (1 / (2 * Q))) (by positivity) (by rw [hx]; linarith)
    rw [Real.log_inv, hx] at this
    rw [hx]; linarith
  have v2 := (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c ^ cP N * Real.exp (cP N * -ε))).trans v1
  have v3 := Real.log_le_log (by positivity) v2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hcP.ne' (Real.exp_pos _).ne',
    Real.log_mul hx1.ne' z2.ne', Real.log_pow, Real.log_exp] at v3
  rw [e28]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The boxes of the defect -/

theorem Jl_bx : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L] [NeZero (2 * L)], Jl c (bx L (2 * L)) ∧ Jl c (bx (2 * L) (2 * L)) := by
  obtain ⟨c₁, hc₁, l₁⟩ := Jc_log (N := bx 1 2)
  obtain ⟨c₂, hc₂, l₂⟩ := Jc_log (N := bx 2 2)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun L _ _ => ⟨fun β hβ => ?_, fun β hβ => ?_⟩⟩
  all_goals
    have hβ0 : 0 < β := (Real.exp_pos _).trans_le hβ
    have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  · rw [Jc_mul (N := bx 1 2) (b := L) (by rw [← bx_mul]; congr 1 <;> ring)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (l₁ β hβ)
    gcongr; exact min_le_left _ _
  · rw [Jc_mul (N := bx 2 2) (b := L) (by rw [← bx_mul]; congr 1 <;> ring)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (l₂ β hβ)
    gcongr; exact min_le_right _ _

theorem kap_bx (T M : ℕ) [NeZero T] [NeZero M] : kap (bx T M) = (2 * Real.pi) ^ 4 * ((T : ℝ) ^ 3 / (4 * (M : ℝ) ^ 3)) := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold kap
  rw [nV_bx, show ((bx T M 0 : ℕ) : ℝ) = T from rfl]
  field_simp

/-- The leading term of the defect. -/
def Dzz (β s : ℝ) (L : ℕ) [NeZero L] [NeZero (2 * L)] : ℝ :=
  2 * Real.log (Wz (bx L (2 * L)) β s).toReal - Real.log (Wz (bx (2 * L) (2 * L)) β s).toReal

/-- **The defect of a weight close to a Wilson weight.** -/
theorem defect_w {c₀ : ℝ} (hc₀ : 0 < c₀) (hJ : ∀ (L : ℕ) [NeZero L] [NeZero (2 * L)], Jl c₀ (bx L (2 * L)) ∧ Jl c₀ (bx (2 * L) (2 * L))) :
    ∃ k : ℝ, 2 ^ 40 ≤ k ∧ ∀ (L : ℕ) [NeZero L] [NeZero (2 * L)], 4 ≤ L → ∀ Q β ε δ : ℝ, qL L ≤ Q → Gx k Q β → 2 ≤ Real.log β → 0 < ε →
      ε ≤ 1 / Q ^ 2 → 1 / √β ≤ δ → ∀ (g : TrackD.S2 → ℝ) (c : ℝ), Continuous g → (∀ u, 0 < g u) → 0 < c → Bd ε δ β c g →
        ENNReal.ofReal (c₀ / 2 * Real.log β / β ^ 3) ≤ Jc (bx L (2 * L)) β (sq' Q) ∧
        ENNReal.ofReal (c₀ / 2 * Real.log β / β ^ 3) ≤ Jc (bx (2 * L) (2 * L)) β (sq' Q) ∧
          |defectW UGroup.su2 g L - (Real.log 16 + Dzz β (sq' Q) L)| ≤ 111 / Q := by
  obtain ⟨k₁, hk₁, h1⟩ := logs_w hc₀
  obtain ⟨k₂, hk₂, h2⟩ := compare_w hc₀
  refine ⟨k₁ + k₂, by linarith, fun L _ _ hL Q β ε δ hLQ hG hy2 hε hεQ hδ g c hg hg0 hc hB => ?_⟩
  obtain ⟨j1, j2⟩ := hJ L
  have q1 : Bq Q (bx L (2 * L)) := Bq.mono (Bq_bx (by omega)) hLQ
  have q2 : Bq Q (bx (2 * L) (2 * L)) := Bq.mono (Bq_bx le_rfl) hLQ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hQ8 : 8 ≤ Q := by refine le_trans ?_ hLQ; unfold qL; linarith [one_le_pow₀ hL1 (n := 8)]
  have s1 : Bxs L c₀ Q (bx L (2 * L)) := ⟨Bx_one hL, j1, q1⟩
  have s2 : Bxs L c₀ Q (bx (2 * L) (2 * L)) := ⟨Bx_two hL, j2, q2⟩
  have g1 := hG.mono q1.one (by linarith : k₁ ≤ _)
  have g2 := hG.mono q1.one (by linarith : k₂ ≤ _)
  obtain ⟨p1, -, l1⟩ := h1 _ L Q β s1 hQ8 g1
  obtain ⟨p2, -, l2⟩ := h1 _ L Q β s2 hQ8 g1
  have a1 := h2 _ L Q β ε δ s1 hQ8 g2 hy2 hε hεQ hδ g c hg hg0 hc hB
  have a2 := h2 _ L Q β ε δ s2 hQ8 g2 hy2 hε hεQ hδ g c hg hg0 hc hB
  refine ⟨p1, p2, ?_⟩
  rw [cP_bx] at a1 a2
  unfold defectW YangMillsMassGap.E8.seed0 Dzz
  dsimp only
  rw [← bx_eq, ← bx_eq]
  push_cast at a1 a2
  have e : 6 * (2 * (L : ℝ) * (2 * L) ^ 3) = 2 * (6 * (L * (2 * (L : ℝ)) ^ 3)) := by ring
  rw [e] at a2
  have e1 : 28 / Q = 28 * (1 / Q) := by ring
  have e2 : 111 / Q = 111 * (1 / Q) := by ring
  have e3 : 9 / Q = 9 * (1 / Q) := by ring
  rw [e1] at a1 a2
  rw [e3] at l1 l2
  rw [e2]
  obtain ⟨u1, u2⟩ := abs_le.1 a1
  obtain ⟨r1, r2⟩ := abs_le.1 a2
  obtain ⟨u3, u4⟩ := abs_le.1 l1
  obtain ⟨r3, r4⟩ := abs_le.1 l2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem log_parts {β s : ℝ} (hβ : 0 < β) (hT : 0 < (Tz N β s).toReal) (hJ : 0 < (Jc N β 1).toReal) :
    0 < (Wm N β).toReal ∧ Real.log (Wz N β s).toReal =
      Real.log (Wm N β).toReal - Real.log (Jc N β 1).toReal + Real.log (Tz N β s).toReal := by
  have hc : 0 < (cH ^ 4).toReal := ENNReal.toReal_pos (pow_ne_zero _ cH_pos) (ENNReal.pow_ne_top cH_ne_top)
  have hG : 0 < (Gf N β).toReal := ENNReal.toReal_pos (Gf_ne_zero hβ) (Gf_ne_top β)
  rw [Wz_Tz, Wm_Gf]
  simp only [ENNReal.toReal_mul]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hG.ne' hT.ne', Real.log_mul hc.ne' (by positivity),
    Real.log_mul hG.ne' hJ.ne']
  ring

/-- **The leading terms of the two boxes.** -/
theorem Dzz_sub {c₀ : ℝ} (hc₀ : 0 < c₀) (hJ : ∀ (L : ℕ) [NeZero L] [NeZero (2 * L)], Jl c₀ (bx L (2 * L)) ∧ Jl c₀ (bx (2 * L) (2 * L))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b L : ℕ) [NeZero b] [NeZero L] [NeZero (2 * L)] [NeZero (b * L)] [NeZero (2 * (b * L))], 4 ≤ L → ∀ β s : ℝ,
      Real.exp 16 ≤ β → 0 < s → ENNReal.ofReal (c₀ / 2 * Real.log β / β ^ 3) ≤ Jc (bx L (2 * L)) β s →
        ENNReal.ofReal (c₀ / 2 * Real.log β / β ^ 3) ≤ Jc (bx (2 * L) (2 * L)) β s →
          |Dzz β s (b * L) - Dzz β s L - (hS (b * L) - hS L)| ≤ K / ((L : ℝ) ^ 2 * Real.log β) := by
  obtain ⟨K, hK, hT⟩ := T_cmp hc₀
  refine ⟨3 * K, by positivity, fun b L _ _ _ _ _ hL β s hβ16 hs j1 j2 => ?_⟩
  have hβ : 0 < β := (Real.exp_pos _).trans_le hβ16
  have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ).2 hβ16
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hp := Real.pi_pos
  have hpp : 0 < (2 * Real.pi) ^ 4 := by positivity
  have e1 : bx (b * L) (2 * (b * L)) = fun μ => b * bx L (2 * L) μ := by rw [← bx_mul]; congr 1; ring
  have e2 : bx (2 * (b * L)) (2 * (b * L)) = fun μ => b * bx (2 * L) (2 * L) μ := by rw [← bx_mul]; congr 1 <;> ring
  obtain ⟨p1, p1', d1⟩ := hT _ _ L b e1 (Bx_one hL) (by rw [kap_bx, kap_bx]; push_cast; congr 1; field_simp) (by
    rw [kap_bx, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ hpp.le
    push_cast; rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hL0 3]) β s hβ hs (by linarith) j1
  obtain ⟨p2, p2', d2⟩ := hT _ _ L b e2 (Bx_two hL) (by rw [kap_bx, kap_bx]; push_cast; congr 1; field_simp) (by
    rw [kap_bx, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ hpp.le
    push_cast; rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hL0 3]) β s hβ hs (by linarith) j2
  have pos : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], Jl c₀ M → 0 < (Jc M β 1).toReal := fun M _ h =>
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 (by positivity)).trans_le (h β hβ16)).ne' (Jc_ne_top hβ.le)
  obtain ⟨w1, l1⟩ := log_parts hβ p1 (pos _ (hJ L).1)
  obtain ⟨w2, l2⟩ := log_parts hβ p2 (pos _ (hJ L).2)
  obtain ⟨w3, l3⟩ := log_parts hβ p1' (pos _ (hJ (b * L)).1)
  obtain ⟨w4, l4⟩ := log_parts hβ p2' (pos _ (hJ (b * L)).2)
  have hD := Dw_sub_q (b := b) (L := L) hβ w1 w2 w3 w4
  rw [Jc_mul e1] at l3
  rw [Jc_mul e2] at l4
  unfold TrackWC.Dw at hD
  unfold Dzz
  rw [l1, l2, l3, l4]
  have e3 : 3 * K / ((L : ℝ) ^ 2 * Real.log β) = 3 * (K / ((L : ℝ) ^ 2 * Real.log β)) := by ring
  rw [e3]
  obtain ⟨a1, a2⟩ := abs_le.1 d1
  obtain ⟨a3, a4⟩ := abs_le.1 d2
  exact abs_le.2 ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- **The step inequality on boxes up to a power of `β`**, with no hypothesis beyond the gap of the one-loop constants. -/
theorem step_beta {b L₀ : ℕ} (hb : 2 ≤ b) (hL₀ : 4 ≤ L₀) (hG : Gap b L₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ,
    (n : ℝ) ≤ c * Real.log β → (m : ℝ) ≤ c * Real.log β →
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := by
  obtain ⟨c₀, hc₀, hJ⟩ := Jl_bx
  obtain ⟨k, hk, hD⟩ := defect_w hc₀ hJ
  obtain ⟨K, hK, hV⟩ := Dzz_sub hc₀ hJ
  obtain ⟨c₁, hc₁, hW⟩ := weights_w hb
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hk0 : 0 < k := by linarith
  set c := min (c₁ / 2) (1 / (1600 * Real.log b)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set Cq := 2 ^ 31 * ((b : ℝ) * L₀) ^ 8 with hCq
  have hCq0 : 0 < Cq := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 10) (by norm_num)).bound (inv_pos.2 hk0)
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hW, hlog, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually_ge_atTop Cq,
    Real.tendsto_log_atTop.eventually_ge_atTop (16 + 2 / c₁ + 40 * K), eventually_gt_atTop 1] with β hW hl hC hy hβ1 n m hn hm
  have q0 : 0 < 2 / c₁ := by positivity
  have hy16 : 16 ≤ Real.log β := by linarith [mul_pos (by norm_num : (0 : ℝ) < 40) hK]
  have hyK : 40 * K ≤ Real.log β := by linarith
  have hyc : 2 / c₁ ≤ Real.log β := by linarith [mul_pos (by norm_num : (0 : ℝ) < 40) hK]
  have hβ : 0 < β := by linarith
  have hβ16 : Real.exp 16 ≤ β := (Real.le_log_iff_exp_le hβ).1 hy16
  set y := Real.log β with hyd
  have hy0 : 0 < y := by linarith
  -- the steps
  have hn1 : (n : ℝ) ≤ c₁ * y := by
    have : c ≤ c₁ / 2 := min_le_left _ _
    nlinarith [mul_pos hc₁ hy0, mul_le_mul_of_nonneg_right this hy0.le]
  have hn2 : ((n + 1 : ℕ) : ℝ) ≤ c₁ * y := by
    have h1 : 1 ≤ c₁ / 2 * y := by rw [div_le_iff₀ hc₁] at hyc; linarith
    have : c * y ≤ c₁ / 2 * y := mul_le_mul_of_nonneg_right (min_le_left _ _) hy0.le
    push_cast; linarith
  -- the boxes
  have hbm : b ^ m ≠ 0 := pow_ne_zero m (by omega)
  haveI i0 : NeZero b := ⟨by omega⟩
  haveI i1 : NeZero (b ^ m * L₀) := ⟨Nat.mul_ne_zero hbm (by omega)⟩
  haveI i3 : NeZero (b * (b ^ m * L₀)) := ⟨Nat.mul_ne_zero i0.ne i1.ne⟩
  haveI i4 : NeZero (2 * (b ^ m * L₀)) := ⟨Nat.mul_ne_zero two_ne_zero i1.ne⟩
  haveI i5 : NeZero (2 * (b * (b ^ m * L₀))) := ⟨Nat.mul_ne_zero two_ne_zero i3.ne⟩
  have eL : b ^ (m + 1) * L₀ = b * (b ^ m * L₀) := by ring
  rw [eL]
  have hgap := hG (b ^ m * L₀) (Nat.le_mul_of_pos_left L₀ (Nat.pos_of_ne_zero hbm)) i1 i3
  have hL4 : 4 ≤ b ^ m * L₀ := hL₀.trans (Nat.le_mul_of_pos_left L₀ (Nat.pos_of_ne_zero hbm))
  have hbL4 : 4 ≤ b * (b ^ m * L₀) := hL4.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hLe : ((b ^ m * L₀ : ℕ) : ℝ) = (b : ℝ) ^ m * L₀ := by push_cast; ring
  have hbLe : ((b * (b ^ m * L₀) : ℕ) : ℝ) = (b : ℝ) ^ m * (b * L₀) := by push_cast; ring
  set Q := qL (b * (b ^ m * L₀)) with hQ
  have hQe : Q = Cq * ((b : ℝ) ^ m) ^ 8 := by rw [hQ, qL, hbLe, hCq]; ring
  have hY : (b : ℝ) ^ m ≤ β ^ (1 / 1600 : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hβ]
    calc m * Real.log b ≤ (1 / (1600 * Real.log b) * y) * Real.log b := by
          gcongr; exact hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0.le)
      _ = _ := by field_simp; exact hyd
  have hQ100 : Q ≤ β ^ (1 / 100 : ℝ) := by
    rw [hQe]
    calc _ ≤ β ^ (1 / 200 : ℝ) * (β ^ (1 / 1600 : ℝ)) ^ 8 := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]; norm_num
  have hL1 : (1 : ℝ) ≤ ((b ^ m * L₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b ^ m * L₀)
  set L := ((b ^ m * L₀ : ℕ) : ℝ) with hLd
  have hLQ : qL (b ^ m * L₀) ≤ Q := by
    rw [hQ, qL, qL]
    have : b ^ m * L₀ ≤ b * (b ^ m * L₀) := Nat.le_mul_of_pos_left _ (by omega)
    have : ((b ^ m * L₀ : ℕ) : ℝ) ≤ ((b * (b ^ m * L₀) : ℕ) : ℝ) := by exact_mod_cast this
    gcongr
  have hQL : 2 ^ 31 * L ^ 2 ≤ Q := by
    refine le_trans ?_ hLQ
    rw [qL, ← hLd]; gcongr <;> norm_num [hL1]
  have hQ1 : 1 ≤ Q := by nlinarith [one_le_pow₀ hL1 (n := 2)]
  have hQ0 : 0 < Q := by linarith
  have gx : Gx k Q β := by
    refine ⟨hβ, by linarith, ?_⟩
    have h1 : k * y ≤ β ^ (1 / 10 : ℝ) := by
      rw [Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hk0] at hl
      linarith
    calc k * Q ^ 10 * y = Q ^ 10 * (k * y) := by ring
      _ ≤ (β ^ (1 / 100 : ℝ)) ^ 10 * β ^ (1 / 10 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]; norm_num
  have hε : β ^ (-(1 / 48) : ℝ) ≤ 1 / Q ^ 2 := by
    rw [Real.rpow_neg hβ.le, one_div (Q ^ 2)]
    refine inv_anti₀ (show (0 : ℝ) < Q ^ 2 by positivity) ?_
    calc Q ^ 2 ≤ (β ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
      _ = β ^ (1 / 50 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ1.le (by norm_num)
  have hε0 : 0 < β ^ (-(1 / 48) : ℝ) := by positivity
  -- the two defects
  obtain ⟨u, hu, hB⟩ := hW n hn1
  obtain ⟨u', hu', hB'⟩ := hW (n + 1) hn2
  obtain ⟨f1, f2⟩ := decW_cont hb β n
  obtain ⟨f1', f2'⟩ := decW_cont hb β (n + 1)
  obtain ⟨-, -, a1⟩ := hD (b * (b ^ m * L₀)) hbL4 Q β _ _ le_rfl gx (by linarith) hε0 hε le_rfl _ u f1 f2 hu hB
  obtain ⟨j1, j2, a2⟩ := hD (b ^ m * L₀) hL4 Q β _ _ hLQ gx (by linarith) hε0 hε le_rfl _ u' f1' f2' hu' hB'
  have a3 := hV b (b ^ m * L₀) hL4 β (sq' Q) hβ16 (sq_pos hQ1) j1 j2
  rw [← hLd] at a3
  have hL2 : 0 < L ^ 2 := by positivity
  have e1 : K / (L ^ 2 * y) ≤ 1 / (40 * L ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hyK hL2.le]
  have e2 : 111 / Q ≤ 1 / (160 * L ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]; linarith
  have e3 : 1 / (20 * L ^ 2) = 8 * (1 / (160 * L ^ 2)) := by field_simp; norm_num
  have e4 : 1 / (40 * L ^ 2) = 4 * (1 / (160 * L ^ 2)) := by field_simp; norm_num
  have e5 : 0 < 1 / (160 * L ^ 2) := by positivity
  rw [e3] at hgap
  rw [e4] at e1
  have b1 := (abs_le.1 a1).2
  have b2 := (abs_le.1 a2).1
  have b3 := (abs_le.1 a3).2
  linarith

/-- Scale factor 3, every `L₀ ≥ 8`. -/
theorem step_beta_three {L₀ : ℕ} (hL₀ : 8 ≤ L₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ,
    (n : ℝ) ≤ c * Real.log β → (m : ℝ) ≤ c * Real.log β →
      defectW UGroup.su2 (decW UGroup.su2 3 β n) (3 ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 3 β (n + 1)) (3 ^ m * L₀) :=
  step_beta (by norm_num) (by omega) fun L h => gap_three L (hL₀.trans h)

/-- Scale factor 2, every `L₀ ≥ 8`. -/
theorem step_beta_two {L₀ : ℕ} (hL₀ : 8 ≤ L₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ,
    (n : ℝ) ≤ c * Real.log β → (m : ℝ) ≤ c * Real.log β →
      defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) :=
  step_beta le_rfl (by omega) fun L h => gap_two L (hL₀.trans h)

end YangMills.TrackVW
