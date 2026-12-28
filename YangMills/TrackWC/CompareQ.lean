import YangMills.TrackWC.Explicit
import YangMills.TrackWC.Compare

/-!
# Track WC, part 32: logarithms and comparison of weights with an explicit error

`logs_q`: `log Z = log 16 + log Wm + O(1/Q)`. `compare_q`: a weight within the bounds `Bd ε δ β c` with `ε ≤ 1/Q²` and
`δ ≥ β^(-1/2)` has the partition function of the Wilson weight up to `c^(number of plaquettes)` and `exp (10/Q)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD YangMills.TrackF
open scoped ENNReal

namespace YangMills.TrackWC

/-- The coupling is large compared with the box. -/
structure Good (k Q β : ℝ) : Prop where
  pos : 0 < β
  box : k * Q ^ 28 ≤ Real.log β
  exp : k * Real.log β ^ 11 ≤ β

theorem Good.mono {k k' Q β : ℝ} (h : Good k Q β) (hQ : 1 ≤ Q) (hk : k' ≤ k) (h1 : 1 ≤ k) : Good k' Q β where
  pos := h.pos
  box := (mul_le_mul_of_nonneg_right hk (by positivity)).trans h.box
  exp := by
    have : 0 ≤ Real.log β := (by positivity : 0 ≤ k * Q ^ 28).trans h.box
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans h.exp

theorem Good.log_ge {k Q β : ℝ} (h : Good k Q β) (hQ : 1 ≤ Q) (h1 : 1 ≤ k) : k ≤ Real.log β :=
  (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hQ)).trans h.box

/-- Couplings within a factor 2. -/
theorem Good.near {k Q β β' : ℝ} (h : Good (2 ^ 12 * k) Q β) (hQ : 1 ≤ Q) (hk : 1 ≤ k) (h1 : β / 2 ≤ β')
    (h2 : β' ≤ 2 * β) : Good k Q β' := by
  have hβ := h.pos
  have hβ' : 0 < β' := by linarith
  have hy := h.log_ge hQ (by linarith)
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have a1 : Real.log β - 1 ≤ Real.log β' := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div hβ.ne' two_ne_zero] at this; linarith
  have a2 : Real.log β' ≤ Real.log β + 1 := by
    have := Real.log_le_log hβ' h2
    rw [Real.log_mul two_ne_zero hβ.ne'] at this; linarith
  have hb := h.box
  have he := h.exp
  refine ⟨hβ', ?_, ?_⟩
  · have : 0 ≤ k * Q ^ 28 := by positivity
    nlinarith
  · have h3 : Real.log β' ^ 11 ≤ (2 * Real.log β) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    calc _ ≤ k * (2 * Real.log β) ^ 11 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 2 ^ 12 * k * Real.log β ^ 11 / 2 := by ring
      _ ≤ β / 2 := by linarith
      _ ≤ _ := h1

theorem Wm_pos_q {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c₀ C₀ β : ℝ} (hS : Sh c₀ C₀ N) (hc : 0 < c₀)
    (hβ : Real.exp 16 ≤ β) : 0 < (Wm N β).toReal := by
  have hβ0 : 0 < β := (Real.exp_pos _).trans_le hβ
  have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  refine ENNReal.toReal_pos ?_ (Wm_ne_top hβ0.le)
  have h1 : Jc N β 1 ≠ 0 := by
    have : 0 < ENNReal.ofReal (c₀ * Real.log β / β ^ 3) := ENNReal.ofReal_pos.2 (by positivity)
    exact (this.trans_le (hS.lo β hβ)).ne'
  have h2 : gN N β ≠ 0 := by
    have := Real.sqrt_pos.2 hβ0
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' AN_ne_zero
  exact mul_ne_zero (pow_ne_zero _ cH_pos) (mul_ne_zero (pow_ne_zero _ cH_pos) (mul_ne_zero h2 h1))

/-- **Logarithm of the partition function**, explicit error. -/
theorem logs_q {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) : ∃ k : ℝ, 16 ≤ k ∧
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β : ℝ), Sh c₀ C₀ N → Bq Q N → Good k Q β →
      0 < (Wm N β).toReal ∧ |Real.log (zR N β) - (Real.log 16 + Real.log (Wm N β).toReal)| ≤ 1 / Q := by
  obtain ⟨k₁, hk₁, h1⟩ := upper_q (C₀ := C₀) hc
  obtain ⟨k₂, hk₂, h2⟩ := lower_q hc hC
  refine ⟨16 + k₁ + k₂, by linarith, fun N _ Q β hS hQ hG => ?_⟩
  have hQ1 := hQ.one
  have g1 := hG.mono hQ1 (by linarith : k₁ ≤ _) (by linarith)
  have g2 := hG.mono hQ1 (by linarith : k₂ ≤ _) (by linarith)
  have hy := hG.log_ge hQ1 (by linarith)
  have hβ := hG.pos
  have hW := Wm_pos_q hS hc ((Real.le_log_iff_exp_le hβ).1 (by linarith : (16 : ℝ) ≤ _))
  have a1 := h1 N Q β hS hQ g1.pos g1.box g1.exp
  have a2 := h2 N Q β hS hQ g2.pos g2.box g2.exp
  have hZ : Zup N β ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zup_le_one β hβ.le)
  obtain ⟨h4, h5⟩ := ratio_log (by positivity) (Wm_ne_top hβ.le) hZ hW a1 a2
  refine ⟨hW, ?_⟩
  rw [zR, Zl_eq, ENNReal.toReal_mul, Real.log_mul (by norm_num) h4.ne']
  have : (16 : ℝ≥0∞).toReal = 16 := by norm_num
  rw [this]
  calc _ = |Real.log (Zup N β).toReal - Real.log (Wm N β).toReal| := by congr 1; ring
    _ ≤ _ := h5

theorem log_inv_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : Real.log ((1 - x)⁻¹) ≤ 2 * x := by
  have h1 : 0 < (1 - x)⁻¹ := inv_pos.2 (by linarith)
  have := Real.log_le_log h1 (inv_two h0 h)
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * x)
  linarith

theorem log_upf_le {m : ℕ} {Q ε : ℝ} (hQ : 8 ≤ Q) (hm : (m : ℝ) + 1 ≤ Q) (hε : 0 ≤ ε) (hεQ : ε ≤ 1 / Q ^ 2) :
    Real.log (upf m (1 - ε)) ≤ 6 / Q := by
  have hQ0 : 0 < Q := by linarith
  have h1 : ε * Q ≤ 1 / Q := by
    calc ε * Q ≤ 1 / Q ^ 2 * Q := by gcongr
      _ = _ := by field_simp
  have h2 : 1 / Q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQ
  have h3 : ε ≤ 1 / 8 := by nlinarith
  have h4 : ((3 * m + 3 : ℕ) : ℝ) * ε ≤ 3 * (1 / Q) := by push_cast; nlinarith
  have h5 : 0 ≤ ((3 * m + 3 : ℕ) : ℝ) * ε := by positivity
  have h7 : 1 - ε ≤ √(1 - ε) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h8 : 0 < 1 - ε := by linarith
  have h6 : upf m (1 - ε) ≤ (1 - ((3 * m + 3 : ℕ) : ℝ) * ε)⁻¹ := by
    refine le_trans ?_ (inv_pow_le (by linarith) (by linarith))
    unfold upf
    rw [pow_add, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ h8.le h7 _)) (by positivity)
  have hu : 0 < upf m (1 - ε) := by unfold upf; have := Real.sqrt_pos.2 h8; positivity
  refine (Real.log_le_log hu h6).trans ((log_inv_le h5 (by linarith)).trans ?_)
  calc _ ≤ 2 * (3 * (1 / Q)) := by linarith
    _ = _ := by ring

theorem log_lof_le {m : ℕ} {Q ε : ℝ} (hQ : 8 ≤ Q) (hm : (m : ℝ) + 1 ≤ Q) (hε : 0 ≤ ε) (hεQ : ε ≤ 1 / Q ^ 2) :
    Real.log (lof m (1 + ε)) ≤ 6 / Q := by
  have hQ0 : 0 < Q := by linarith
  have h1 : ε * Q ≤ 1 / Q := by
    calc ε * Q ≤ 1 / Q ^ 2 * Q := by gcongr
      _ = _ := by field_simp
  have h2 : 1 / Q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQ
  have h3 : ε ≤ 1 / 8 := by nlinarith
  have h4 : ((3 * m + 3 : ℕ) : ℝ) * ε ≤ 3 * (1 / Q) := by push_cast; nlinarith
  have h5 : 0 ≤ ((3 * m + 3 : ℕ) : ℝ) * ε := by positivity
  have h7 : √(1 + ε) ≤ 1 + ε := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h6 : lof m (1 + ε) ≤ (1 - ((3 * m + 3 : ℕ) : ℝ) * ε)⁻¹ := by
    refine le_trans ?_ (pow_le_inv hε (by linarith) (by linarith))
    unfold lof
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 _) (by positivity)
  have hu : 0 < lof m (1 + ε) := by unfold lof; have := Real.sqrt_pos.2 (by linarith : 0 < 1 + ε); positivity
  refine (Real.log_le_log hu h6).trans ((log_inv_le h5 (by linarith)).trans ?_)
  calc _ ≤ 2 * (3 * (1 / Q)) := by linarith
    _ = _ := by ring

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem zR_up_q {t β e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ : 0 < β) (b3 : 0 < (Wm N (t * β)).toReal)
    (b4 : 0 < (Wm N β).toReal)
    (b2 : |Real.log (zR N (t * β)) - (Real.log 16 + Real.log (Wm N (t * β)).toReal)| ≤ e)
    (b1 : |Real.log (zR N β) - (Real.log 16 + Real.log (Wm N β).toReal)| ≤ e) :
    Real.log (zR N (t * β)) ≤ Real.log (zR N β) + Real.log (upf (nO N) t) + 2 * e := by
  have h1 := Wm_up (N := N) (β := β) ht ht1
  change Wm N (t * β) ≤ _ at h1
  have hst := Real.sqrt_pos.2 ht
  have hu : 0 < upf (nO N) t := by unfold upf; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wm_ne_top hβ.le)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b3 h2
  rw [Real.log_mul hu.ne' b4.ne'] at h3
  have := (abs_le.1 b1).1
  have := (abs_le.1 b2).2
  linarith

theorem zR_lo_q {t β e : ℝ} (ht : 1 ≤ t) (hβ : 0 < β) (b3 : 0 < (Wm N (t * β)).toReal) (b4 : 0 < (Wm N β).toReal)
    (b2 : |Real.log (zR N (t * β)) - (Real.log 16 + Real.log (Wm N (t * β)).toReal)| ≤ e)
    (b1 : |Real.log (zR N β) - (Real.log 16 + Real.log (Wm N β).toReal)| ≤ e) :
    Real.log (zR N β) ≤ Real.log (zR N (t * β)) + Real.log (lof (nO N) t) + 2 * e := by
  have ht0 : 0 < t := by linarith
  have h1 := Wm_lo (N := N) (β := β) ht
  change _ ≤ _ * Wm N (t * β) at h1
  have hst := Real.sqrt_pos.2 ht0
  have hu : 0 < lof (nO N) t := by unfold lof; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wm_ne_top (by positivity))) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b4 h2
  rw [Real.log_mul hu.ne' b3.ne'] at h3
  have := (abs_le.1 b1).2
  have := (abs_le.1 b2).1
  linarith
end

/-- The exponential error of the lower bound. -/
theorem exp_err {m : ℕ} {Q β : ℝ} (hQ : 8 ≤ Q) (hm : (m : ℝ) + 1 ≤ Q) (hβ : (14 * Q) ^ 2 ≤ β) :
    Real.exp (-(√β / 2)) * (upf m (1 / 2) * Real.exp 2) ≤ 1 / (2 * Q) := by
  have hQ0 : 0 < Q := by linarith
  have h1 : 14 * Q ≤ √β := Real.le_sqrt_of_sq_le hβ
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : upf m (1 / 2) ≤ Real.exp (3 * Q) := by
    have h4 : (1 : ℝ) / 2 ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h5 : upf m (1 / 2) ≤ 8 ^ (m + 1) := by
      unfold upf
      calc _ ≤ ((1 / 2 : ℝ) ^ (3 * m))⁻¹ * ((1 / 2 : ℝ) ^ 3)⁻¹ := by gcongr
        _ = _ := by rw [pow_mul, ← inv_pow]; norm_num; ring
    refine h5.trans ?_
    calc _ ≤ Real.exp 3 ^ (m + 1) := by gcongr
      _ = Real.exp (3 * (m + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h6 : 2 * Q ≤ Real.exp (2 * Q) := by linarith [Real.add_one_le_exp (2 * Q)]
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ Real.exp (-(√β / 2)) * (Real.exp (3 * Q) * Real.exp 2) * Real.exp (2 * Q) := by gcongr
    _ = Real.exp (-(√β / 2) + (3 * Q + 2) + 2 * Q) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

set_option maxHeartbeats 800000 in
/-- **Comparison with the Wilson weight**, explicit error. -/
theorem compare_q {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) : ∃ k : ℝ, 16 ≤ k ∧
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β ε δ : ℝ), Sh c₀ C₀ N → Bq Q N → 8 ≤ Q → Good k Q β →
      0 < ε → ε ≤ 1 / Q ^ 2 → 1 / √β ≤ δ → ∀ (g : S2 → ℝ) (c : ℝ), Continuous g → (∀ u, 0 < g u) → 0 < c →
        Bd ε δ β c g → |Real.log (ZW UGroup.su2 g 1 N) - (cP N * Real.log c + Real.log (zR N β))| ≤ 10 / Q := by
  obtain ⟨k, hk, hL⟩ := logs_q hc₀ hC₀
  refine ⟨2 ^ 12 * k, by linarith, fun N _ Q β ε δ hS hQ hQ8 hG hε hεQ hδ g c hg hg0 hc hB => ?_⟩
  have hQ1 := hQ.one
  have hβ := hG.pos
  have hm := hQ.links
  have hQ0 : 0 < Q := by linarith
  have hQi : 1 / Q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQ8
  have hεQ' : ε * Q ≤ 1 / Q := by
    calc ε * Q ≤ 1 / Q ^ 2 * Q := by gcongr
      _ = _ := by field_simp
  have hε8 : ε ≤ 1 / 8 := by nlinarith
  have hy := hG.log_ge hQ1 (by linarith)
  -- size of the coupling
  have hβQ : (14 * Q) ^ 2 ≤ β := by
    have h1 : Q ^ 2 ≤ Q ^ 28 := pow_le_pow_right₀ hQ1 (by norm_num)
    have h2 : Q ^ 28 ≤ Real.log β := by
      refine le_trans (le_mul_of_one_le_left (by positivity) ?_) hG.box; linarith
    have h3 : Real.log β ≤ Real.log β ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
    have h4 : 196 * Real.log β ^ 11 ≤ β := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by have : 0 ≤ Real.log β := by linarith
                                                         positivity)) hG.exp; linarith
    nlinarith
  have g0 : Good k Q β := hG.near hQ1 (by linarith) (by linarith) (by linarith)
  have g1 : Good k Q ((1 - ε) * β) := hG.near hQ1 (by linarith) (by nlinarith) (by nlinarith)
  have g2 : Good k Q ((1 + ε) * β) := hG.near hQ1 (by linarith) (by nlinarith) (by nlinarith)
  have g3 : Good k Q (1 / 2 * ((1 + ε) * β)) := hG.near hQ1 (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨w0, l0⟩ := hL N Q _ hS hQ g0
  obtain ⟨w1, l1⟩ := hL N Q _ hS hQ g1
  obtain ⟨w2, l2⟩ := hL N Q _ hS hQ g2
  obtain ⟨w3, l3⟩ := hL N Q _ hS hQ g3
  have hup := zR_up_q (N := N) (t := 1 - ε) (by linarith) (by linarith) hβ w1 w0 l1 l0
  have hlo := zR_lo_q (N := N) (t := 1 + ε) (by linarith) hβ w2 w0 l2 l0
  have hhalf := zR_up_q (N := N) (t := 1 / 2) (β := (1 + ε) * β) (by norm_num) (by norm_num) (by positivity) w3 w2 l3 l2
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
  have e10 : 10 / Q = 10 * (1 / Q) := by ring
  rw [e6] at b1 b2
  -- upper
  have u2 := Real.log_le_log hZ u1
  rw [Real.log_mul (by positivity) z1.ne', Real.log_mul hcP.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at u2
  -- lower
  set D := upf (nO N) (1 / 2) * Real.exp 2 with hD
  have hD0 : 0 < upf (nO N) (1 / 2) := by unfold upf; have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2); positivity
  have h4 : zR N ((1 + ε) * β / 2) ≤ D * zR N ((1 + ε) * β) := by
    rw [show 1 / 2 * ((1 + ε) * β) = (1 + ε) * β / 2 by ring] at hhalf
    have h5 := Real.exp_le_exp.2 (hhalf.trans (by linarith :
      _ ≤ Real.log (zR N ((1 + ε) * β)) + (Real.log (upf (nO N) (1 / 2)) + 2)))
    rw [Real.exp_log (zR_pos _), Real.exp_add, Real.exp_add, Real.exp_log z2, Real.exp_log hD0] at h5
    exact h5.trans_eq (mul_comm _ _)
  have herr : Real.exp (-((1 + ε) * β * δ / 2)) * D ≤ 1 / (2 * Q) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)) (exp_err hQ8 hm hβQ)
    have hs := Real.sqrt_pos.2 hβ
    have h5 : √β ≤ β * δ := by
      calc √β = β * (1 / √β) := by rw [mul_one_div, Real.div_sqrt]
        _ ≤ _ := by gcongr
    nlinarith [mul_nonneg hε.le (hs.le.trans h5)]
  have h6 : (1 - 1 / (2 * Q)) * zR N ((1 + ε) * β) ≤ zR N ((1 + ε) * β) -
      Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) := by
    have h7 : Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) ≤ 1 / (2 * Q) * zR N ((1 + ε) * β) := by
      calc _ ≤ Real.exp (-((1 + ε) * β * δ / 2)) * (D * zR N ((1 + ε) * β)) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = Real.exp (-((1 + ε) * β * δ / 2)) * D * zR N ((1 + ε) * β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right herr z2.le
    linarith
  have hx : 1 / (2 * Q) = 1 / 2 * (1 / Q) := by field_simp
  have hx0 : 0 < 1 / Q := by positivity
  have hx1 : 0 < 1 - 1 / (2 * Q) := by rw [hx]; linarith
  have h8 : -(1 / Q) ≤ Real.log (1 - 1 / (2 * Q)) := by
    have := log_inv_le (x := 1 / (2 * Q)) (by positivity) (by rw [hx]; linarith)
    rw [Real.log_inv, hx] at this
    rw [hx]; linarith
  have v2 := (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c ^ cP N * Real.exp (cP N * -ε))).trans v1
  have v3 := Real.log_le_log (by positivity) v2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hcP.ne' (Real.exp_pos _).ne',
    Real.log_mul hx1.ne' z2.ne', Real.log_pow, Real.log_exp] at v3
  rw [e10]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The boxes of the defect -/

/-- The bound for the boxes of side `L`. -/
def qL (L : ℕ) : ℝ := 2 ^ 31 * (L : ℝ) ^ 8

theorem Bq_bx {T L : ℕ} [NeZero T] [NeZero L] [NeZero (2 * L)] (hT : T ≤ 2 * L) : Bq (qL L) (bx T (2 * L)) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hTr : (T : ℝ) ≤ 2 * L := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hV : (nV (bx T (2 * L)) : ℝ) ≤ 16 * (L : ℝ) ^ 4 := by
    rw [nV_bx]; push_cast
    calc _ ≤ 2 * (L : ℝ) * (2 * L) ^ 3 := by gcongr
      _ = _ := by ring
  have h4 : 1 ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have h2 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have h48 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have h28 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have h8 : 1 ≤ (L : ℝ) ^ 8 := one_le_pow₀ hL1
  have hP : (Fintype.card (Plaquette (QTorus (bx T (2 * L)))) : ℝ) ≤ 96 * (L : ℝ) ^ 4 := by
    have h := cP_bx T (2 * L)
    unfold cP at h
    rw [h, ← nV_bx]; linarith
  have hK : KS (bx T (2 * L)) ≤ 81 * (L : ℝ) ^ 2 := by
    unfold KS
    have e : ((∑ μ, bx T (2 * L) μ : ℕ) : ℝ) = T + 6 * L := by
      rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => show bx T (2 * L) (Fin.succ i) = 2 * L from rfl]
      simp [bx]; ring
    rw [e]
    calc _ ≤ (9 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hK1 := KS_ge_one (bx T (2 * L))
  refine ⟨by unfold qL; linarith, ?_, by unfold qL; linarith, ?_, by unfold qL; linarith⟩
  · have h := nO_eq (N := bx T (2 * L))
    have h' : (nO (bx T (2 * L)) : ℝ) + 3 = 3 * nV (bx T (2 * L)) := by exact_mod_cast h
    unfold qL; linarith
  · have h5 : 2 + 40 * KS (bx T (2 * L)) ≤ 3242 * (L : ℝ) ^ 2 := by linarith
    have h6 : 2 + (2 + 40 * KS (bx T (2 * L))) ≤ 3244 * (L : ℝ) ^ 2 := by linarith
    have h7 : CL (bx T (2 * L)) ≤ 96 * (L : ℝ) ^ 4 * (3242 * (L : ℝ) ^ 2 * (3244 * (L : ℝ) ^ 2)) := by
      unfold CL
      gcongr
    have e : 96 * (L : ℝ) ^ 4 * (3242 * (L : ℝ) ^ 2 * (3244 * (L : ℝ) ^ 2)) = 96 * 3242 * 3244 * (L : ℝ) ^ 8 := by ring
    rw [e] at h7
    unfold qL
    linarith

theorem Sh.mono {c c' C C' : ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Sh c C N) (hc : c' ≤ c) (hC : C ≤ C') :
    Sh c' C' N where
  lo β hβ := by
    have hβ0 : 0 < β := (Real.exp_pos _).trans_le hβ
    have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
    refine (ENNReal.ofReal_le_ofReal ?_).trans (h.lo β hβ)
    gcongr
  far ρ β hρ hβ := (h.far ρ β hρ hβ).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  even := h.even

/-- **Constants of the shape**, for all the boxes of the defect with even side. -/
theorem Sh_bx : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] [NeZero (2 * L)], Even L →
    Sh c C (bx L (2 * L)) ∧ Sh c C (bx (2 * L) (2 * L)) := by
  obtain ⟨c₁, hc₁, l₁⟩ := Jc_log (N := bx 1 2)
  obtain ⟨c₂, hc₂, l₂⟩ := Jc_log (N := bx 2 2)
  obtain ⟨C₁, hC₁, f₁⟩ := Jc_far_q (N := bx 1 2)
  obtain ⟨C₂, hC₂, f₂⟩ := Jc_far_q (N := bx 2 2)
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, fun L _ _ hL => ?_⟩
  have e1 : bx L (2 * L) = fun μ => L * bx 1 2 μ := by rw [← bx_mul]; congr 1 <;> ring
  have e2 : bx (2 * L) (2 * L) = fun μ => L * bx 2 2 μ := by rw [← bx_mul]; congr 1 <;> ring
  obtain ⟨l, hl⟩ := hL
  have hl1 : 1 ≤ l := by have := NeZero.ne L; omega
  have w1 : Wh (bx L (2 * L)) = Wh (bx 1 2) := by
    funext h
    have : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], (N' = fun μ => L * bx 1 2 μ) → Wh N' h = Wh (bx 1 2) h := by
      intro N' _ e; subst e; exact Wh_double h
    exact this _ e1
  have w2 : Wh (bx (2 * L) (2 * L)) = Wh (bx 2 2) := by
    funext h
    have : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], (N' = fun μ => L * bx 2 2 μ) → Wh N' h = Wh (bx 2 2) h := by
      intro N' _ e; subst e; exact Wh_double h
    exact this _ e2
  constructor
  · refine Sh.mono (c := c₁) (C := C₁) ⟨fun β hβ => ?_, fun ρ β hρ hβ => ?_, fun μ => ?_⟩ (min_le_left _ _) (le_max_left _ _)
    · rw [Jc_mul e1]; exact l₁ β hβ
    · rw [w1]; exact f₁ ρ β hρ hβ
    · refine Fin.cases ⟨l, hl1, ?_⟩ (fun i => ⟨L, by omega, rfl⟩) μ
      show L = 2 * l
      omega
  · refine Sh.mono (c := c₂) (C := C₂) ⟨fun β hβ => ?_, fun ρ β hρ hβ => ?_, fun μ => ?_⟩ (min_le_right _ _)
      (le_max_right _ _)
    · rw [Jc_mul e2]; exact l₂ β hβ
    · rw [w2]; exact f₂ ρ β hρ hβ
    · exact Fin.cases ⟨L, by omega, rfl⟩ (fun i => ⟨L, by omega, rfl⟩) μ

/-- Leading terms, exactly. -/
theorem Dw_sub_q {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] {β : ℝ} (h0 : 0 < β)
    (h1 : 0 < (Wm (bx L (2 * L)) β).toReal) (h2 : 0 < (Wm (bx (2 * L) (2 * L)) β).toReal)
    (h3 : 0 < (Wm (bx (b * L) (2 * (b * L))) β).toReal) (h4 : 0 < (Wm (bx (2 * (b * L)) (2 * (b * L))) β).toReal) :
    Dw β (b * L) - Dw β L = hS (b * L) - hS L := by
  have j1 : Jc (bx (b * L) (2 * (b * L))) β 1 = Jc (bx L (2 * L)) β 1 :=
    Jc_mul (b := b) (by rw [← bx_mul]; congr 1; ring) β 1
  have j2 : Jc (bx (2 * (b * L)) (2 * (b * L))) β 1 = Jc (bx (2 * L) (2 * L)) β 1 :=
    Jc_mul (b := b) (by rw [← bx_mul]; congr 1 <;> ring) β 1
  have e : Dw β (b * L) - Dw β L = HA (b * L) - HA L := by
    unfold Dw HA
    rw [log_Wm h0 h1, log_Wm h0 h2, log_Wm h0 h3, log_Wm h0 h4, j1, j2]
    simp only [nV_bx]
    push_cast
    ring
  rw [e, HA_eq, HA_eq]; ring

/-- **The defect of a weight close to a Wilson weight**, explicit error. -/
theorem defect_q : ∃ k : ℝ, 16 ≤ k ∧ ∀ (L : ℕ) [NeZero L], Even L → ∀ β ε δ : ℝ, Good k (qL L) β → 0 < ε →
    ε ≤ 1 / qL L ^ 2 → 1 / √β ≤ δ → ∀ (g : S2 → ℝ) (c : ℝ), Continuous g → (∀ u, 0 < g u) → 0 < c → Bd ε δ β c g →
      0 < (Wm (bx L (2 * L)) β).toReal ∧ 0 < (Wm (bx (2 * L) (2 * L)) β).toReal ∧
        |defectW UGroup.su2 g L - (Real.log 16 + Dw β L)| ≤ 33 / qL L := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hSh⟩ := Sh_bx
  obtain ⟨k₁, hk₁, h1⟩ := logs_q hc₀ hC₀
  obtain ⟨k₂, hk₂, h2⟩ := compare_q hc₀ hC₀
  refine ⟨k₁ + k₂, by linarith, fun L _ hL β ε δ hG hε hεQ hδ g c hg hg0 hc hB => ?_⟩
  obtain ⟨s1, s2⟩ := hSh L hL
  have q1 : Bq (qL L) (bx L (2 * L)) := Bq_bx (by omega)
  have q2 : Bq (qL L) (bx (2 * L) (2 * L)) := Bq_bx le_rfl
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hQ8 : 8 ≤ qL L := by unfold qL; linarith [one_le_pow₀ hL1 (n := 8)]
  have g1 := hG.mono q1.one (by linarith : k₁ ≤ _) (by linarith)
  have g2 := hG.mono q1.one (by linarith : k₂ ≤ _) (by linarith)
  obtain ⟨w1, l1⟩ := h1 _ _ _ s1 q1 g1
  obtain ⟨w2, l2⟩ := h1 _ _ _ s2 q2 g1
  have a1 := h2 _ _ _ _ _ s1 q1 hQ8 g2 hε hεQ hδ g c hg hg0 hc hB
  have a2 := h2 _ _ _ _ _ s2 q2 hQ8 g2 hε hεQ hδ g c hg hg0 hc hB
  refine ⟨w1, w2, ?_⟩
  rw [cP_bx] at a1 a2
  unfold defectW YangMillsMassGap.E8.seed0 Dw
  dsimp only
  rw [← bx_eq, ← bx_eq]
  push_cast at a1 a2
  have e : 6 * (2 * (L : ℝ) * (2 * L) ^ 3) = 2 * (6 * (L * (2 * (L : ℝ)) ^ 3)) := by ring
  rw [e] at a2
  have e1 : 10 / qL L = 10 * (1 / qL L) := by ring
  have e2 : 33 / qL L = 33 * (1 / qL L) := by ring
  rw [e1] at a1 a2
  rw [e2]
  obtain ⟨p1, p2⟩ := abs_le.1 a1
  obtain ⟨r1, r2⟩ := abs_le.1 a2
  obtain ⟨p3, p4⟩ := abs_le.1 l1
  obtain ⟨r3, r4⟩ := abs_le.1 l2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills.TrackWC
