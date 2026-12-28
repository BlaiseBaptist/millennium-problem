import YangMills.TrackWC.Bounds

/-!
# Track WC, part 30: the asymptotic of the partition function with an explicit error

`upper_q`, `lower_q`: there is a constant `k`, the same for all boxes of a given shape, such that `Zup β` and `Wm β` agree up to a
factor `1 + 1/Q` whenever `k Q^28 ≤ log β` and `k (log β)^11 ≤ β`. So the box may grow like a power of `log β`.
The power of the logarithm, not of `β`, comes from the region of the constant modes away from the centre: its
contribution relative to the leading term is of order `1 / log β`, and here it is bounded, not computed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c₀ C₀ Q β : ℝ}

theorem rem_le (hS : Sh c₀ C₀ N) (hc : 0 < c₀) (hβ : Real.exp 16 ≤ β) {r e : ℝ} (hr : 0 ≤ r)
    (h : r ≤ c₀ * Real.log β * e) :
    ENNReal.ofReal (r * (β ^ 3)⁻¹) * (cH ^ 4 * Gf N β) ≤ ENNReal.ofReal e * Wm N β := by
  have hβ0 : 0 < β := (Real.exp_pos _).trans_le hβ
  have hy : 16 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  have he : 0 ≤ e := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (by positivity : 0 < c₀ * Real.log β) (not_le.1 hn)
    linarith
  have h1 := hS.lo β hβ
  calc _ ≤ ENNReal.ofReal (e * (c₀ * Real.log β / β ^ 3)) * (cH ^ 4 * Gf N β) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [div_eq_mul_inv, ← mul_assoc, mul_comm e]
        exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = ENNReal.ofReal e * (cH ^ 4 * (Gf N β * ENNReal.ofReal (c₀ * Real.log β / β ^ 3))) := by
        rw [ENNReal.ofReal_mul he]; ring
    _ ≤ _ := by rw [Wm_Gf]; gcongr

/-- The radius of the neighbourhood. -/
def rq (Q : ℝ) : ℝ := (128 * Q ^ 3)⁻¹

theorem rq_pos (h : 1 ≤ Q) : 0 < rq Q := by unfold rq; positivity
theorem rq_le (h : 1 ≤ Q) : rq Q ≤ 1 :=
  inv_le_one_of_one_le₀ (by have : 1 ≤ Q ^ 3 := one_le_pow₀ h; linarith)

/-- `CL ρ` is small. -/
theorem uq_le (hQ : Bq Q N) : CL N * rq Q ≤ (128 * Q ^ 2)⁻¹ := by
  have h1 := hQ.one
  have h2 := hQ.cl
  calc _ ≤ Q * rq Q := mul_le_mul_of_nonneg_right (by linarith) (rq_pos h1).le
    _ = _ := by unfold rq; field_simp

/-- The exponents are large. -/
theorem ex_ge {k A y : ℝ} (hQ : Bq Q N) (hy : 1 ≤ y) (hQy : Q ≤ y) (hA : 0 ≤ A) (hk : A ≤ k)
    (hβ : k * y ^ 11 ≤ β) : A * Q ^ 2 * y * (Q ^ 6 * KS N ^ 2) ≤ β := by
  have h1 := hQ.one
  have hK := KS_ge_one N
  have h2 : KS N ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hQ.ks 2
  have h3 : Q ^ 10 ≤ y ^ 10 := pow_le_pow_left₀ (by linarith) hQy 10
  calc _ ≤ A * Q ^ 2 * y * (Q ^ 6 * Q ^ 2) := by gcongr
    _ = A * (Q ^ 10 * y) := by ring
    _ ≤ k * (y ^ 10 * y) := mul_le_mul hk (mul_le_mul_of_nonneg_right h3 (by linarith)) (by positivity) (by linarith)
    _ = k * y ^ 11 := by ring
    _ ≤ β := hβ

end

theorem inv_two {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ 1 + 2 * x := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

set_option maxHeartbeats 1600000 in
/-- **Upper half.** -/
theorem upper_q {c₀ C₀ : ℝ} (hc : 0 < c₀) : ∃ k : ℝ, 1 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β : ℝ),
    Sh c₀ C₀ N → Bq Q N → 0 < β → k * Q ^ 28 ≤ Real.log β → k * Real.log β ^ 11 ≤ β →
      Zup N β ≤ ENNReal.ofReal (1 + 1 / Q) * Wm N β := by
  obtain ⟨C1, hC1, hfar⟩ := far_q
  obtain ⟨k₁, hk₁, hex⟩ := ex_le_Gf
  set κ := (cH ^ 4).toReal with hκ
  have hκt : cH ^ 4 ≠ ∞ := ENNReal.pow_ne_top cH_ne_top
  have hκ0 : 0 < κ := ENNReal.toReal_pos (pow_ne_zero _ cH_pos) hκt
  set k₂ : ℝ := 3600 * 2 ^ 21 with hk₂
  set R : ℝ := κ⁻¹ * (1 + 3 * (C1 * k₂ ^ 3)) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨16 + 2 ^ 20 * k₁ + 2 * R / c₀, by
    have : 0 < 2 * R / c₀ := by positivity
    nlinarith, fun N _ Q β hS hQ hβ h1 h2 => ?_⟩
  set y := Real.log β with hy
  have hQ1 := hQ.one
  have hR1 : 0 < 2 * R / c₀ := by positivity
  have hQ28 : Q ≤ Q ^ 28 := le_self_pow₀ hQ1 (by norm_num)
  have hy28 : 16 * Q ^ 28 ≤ y := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1; nlinarith
  have hy16 : 16 ≤ y := by nlinarith
  have hQy : Q ≤ y := by nlinarith
  have hβ16 : Real.exp 16 ≤ β := (Real.le_log_iff_exp_le hβ).1 hy16
  have hβ1 : 1 ≤ β := (Real.one_le_exp (by norm_num)).trans hβ16
  have hK := KS_ge_one N
  set ρ := rq Q with hρ
  have hρ0 : 0 < ρ := rq_pos hQ1
  have hρ1 : ρ ≤ 1 := rq_le hQ1
  have hu0 : 0 ≤ CL N * ρ := mul_nonneg (CL_nonneg N) hρ0.le
  have hu := uq_le hQ
  set u := CL N * ρ with hud
  have hu128 : u ≤ 1 / 128 := hu.trans (by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith [one_le_pow₀ hQ1 (n := 2)]))
  have hm := hQ.links
  have hm0 : (0 : ℝ) ≤ nO N := Nat.cast_nonneg _
  have huQ : u * Q ≤ 1 / 128 * (1 / Q) := by
    calc u * Q ≤ (128 * Q ^ 2)⁻¹ * Q := mul_le_mul_of_nonneg_right hu (by linarith)
      _ = _ := by field_simp
  have hQi : 1 / Q ≤ 1 := by rw [div_le_one (by linarith)]; exact hQ1
  have hQi0 : 0 < 1 / Q := by positivity
  set a := ρ ^ 2 / (32 * KS N ^ 2) with ha
  have ha' : a = (2 ^ 19 * (Q ^ 6 * KS N ^ 2))⁻¹ := by rw [ha, hρ, rq]; field_simp; norm_num
  -- the exponentially small terms
  have hE : ∀ t : ℝ, 1 / 2 ≤ t → ex (-(a * (t * β))) ≤ ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β := fun t ht => by
    refine hex N Q β _ hQ hβ (by linarith) ?_
    have h3 := ex_ge (N := N) (β := β) (k := 16 + 2 ^ 20 * k₁ + 2 * R / c₀) (A := 2 ^ 20 * k₁) hQ (by linarith) hQy
      (by linarith) (by linarith) h2
    have h4 : k₁ * Q ^ 2 * y ≤ a * (1 / 2 * β) := by
      rw [ha', inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc _ = 1 / 2 * (2 ^ 20 * k₁ * Q ^ 2 * y * (Q ^ 6 * KS N ^ 2)) := by ring
        _ ≤ _ := by linarith
    refine h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hβ.le) (by rw [ha]; positivity))
  -- the main term
  have hmain : Ic N β (ρ / 8) ρ ≤ ENNReal.ofReal (1 + 1 / 2 * (1 / Q)) * Wm N β := by
    refine (core_upper (N := N) hβ (s := ρ / 8) (by positivity) (by linarith) hρ1 (by linarith)).trans ?_
    have h3 : Jc N ((1 - u) * β) (ρ / 8) ≤ Jc N ((1 - u) * β) 1 :=
      lintegral_mono_set (Rg_mono (by positivity) (by linarith))
    refine le_trans ?_ ((Wm_up (N := N) (β := β) (t := 1 - u) (by linarith) (by linarith)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    · gcongr
    · have h4 : ((1 - u) ^ (3 * nO N + 3))⁻¹ ≤ (1 - (3 * nO N + 3 : ℕ) * u)⁻¹ :=
        inv_pow_le (by push_cast; nlinarith) (by linarith)
      have h5 : ((3 * nO N + 3 : ℕ) : ℝ) * u ≤ 3 / 128 * (1 / Q) := by push_cast; nlinarith
      have h6 : 0 ≤ ((3 * nO N + 3 : ℕ) : ℝ) * u := by positivity
      refine le_trans ?_ (h4.trans ((inv_two h6 (by linarith)).trans (by linarith)))
      unfold upf
      have h7 : 1 - u ≤ √(1 - u) := Real.le_sqrt_of_sq_le (by nlinarith)
      have h8 : 0 < 1 - u := by linarith
      rw [pow_add, mul_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ h8.le h7 _)) (by positivity)
  -- the far region
  set θ := (12 * Q)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 12 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  set s := (ρ / 8) ^ 2 / 2 with hs
  have hG : G0 N ((1 - θ) * β) 1 ≤ ENNReal.ofReal 3 * Gf N β := by
    refine (G0_one_le (N := N) (mul_pos (by linarith) hβ) hρ0 hρ1 (by linarith)).trans ?_
    have h3 : Gf N ((1 - u) * ((1 - θ) * β)) ≤ ENNReal.ofReal 2 * Gf N β := by
      unfold Gf
      rw [← mul_assoc, mul_left_comm]
      refine mul_le_mul_right (gN_near (mul_pos (by linarith) (by linarith)) (by nlinarith) ?_) _
      have e1 : 1 - (1 - u) * (1 - θ) ≤ u + θ := by nlinarith
      have e2 : ((nO N : ℝ) + 1) * (1 - (1 - u) * (1 - θ)) ≤ Q * (u + θ) :=
        mul_le_mul hm e1 (by nlinarith) (by linarith)
      have e3 : Q * θ = 1 / 12 := by rw [hθ]; field_simp
      nlinarith
    have h4 := hE (1 - θ) (by linarith)
    have h5 : ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β ≤ ENNReal.ofReal 1 * Gf N β :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ hβ1))) _
    refine (add_le_add h3 (h4.trans h5)).trans (le_of_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hF : ∫⁻ h in Fr s, G0 N β h ∂(Measure.pi fun _ => sig) ≤
      ENNReal.ofReal (3 * (C1 * k₂ ^ 3) * Q ^ 27 * (β ^ 3)⁻¹) * Gf N β := by
    refine (hfar N hS.even β s θ hβ (by positivity) hθ0 (by linarith)).trans
      ((mul_le_mul_right hG _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : β / (k₂ * Q ^ 9) ≤ θ * β / (300 * KS N ^ 2) * s := by
      have e2 : θ * β / (300 * KS N ^ 2) * s = β / (k₂ * (Q ^ 7 * KS N ^ 2)) := by
        rw [hθ, hs, hρ, rq, hk₂]; field_simp; norm_num
      rw [e2]
      refine div_le_div_of_nonneg_left hβ.le (by positivity) ?_
      have : KS N ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hQ.ks 2
      calc _ ≤ k₂ * (Q ^ 7 * Q ^ 2) := by gcongr
        _ = _ := by ring
    calc _ ≤ C1 / (β / (k₂ * Q ^ 9)) ^ 3 * 3 := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC1.le (by positivity) ?_) (by norm_num)
          exact pow_le_pow_left₀ (by positivity) e1 3
      _ = _ := by field_simp
  have hrem : ex (-(a * β)) + ∫⁻ h in Fr s, G0 N β h ∂(Measure.pi fun _ => sig) ≤
      ENNReal.ofReal (1 / 2 * (1 / Q)) * Wm N β := by
    have h3 := hE 1 (by norm_num)
    rw [one_mul] at h3
    refine le_trans ?_ (rem_le hS hc hβ16 (r := R * Q ^ 27) (by positivity) ?_)
    · refine (add_le_add h3 hF).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have e : cH ^ 4 = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hκt).symm
      rw [e, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h27 : 1 ≤ Q ^ 27 := one_le_pow₀ hQ1
      have hb : 0 < (β ^ 3)⁻¹ := by positivity
      calc _ = (1 + 3 * (C1 * k₂ ^ 3) * Q ^ 27) * (β ^ 3)⁻¹ := by ring
        _ ≤ ((1 + 3 * (C1 * k₂ ^ 3)) * Q ^ 27) * (β ^ 3)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ hb.le; linarith
        _ = _ := by rw [hR]; field_simp
    · have h4 : 2 * R / c₀ * Q ^ 28 ≤ y := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1; nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h4
      calc R * Q ^ 27 = 2 * R * Q ^ 28 * (1 / 2 * (1 / Q)) := by field_simp
        _ ≤ y * c₀ * (1 / 2 * (1 / Q)) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by ring
  refine (Zup_split hρ0 hρ1 hβ.le).trans ((add_le_add hmain hrem).trans (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring

/-- The Gaussian integral minus its tails. -/
theorem gauss_q {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c₀ C₀ β t s : ℝ} (hS : Sh c₀ C₀ N) (hC : 0 < C₀) (hβ : 0 < β)
    (ht : 1 ≤ t) (hs : 0 < s) (hs1 : s ≤ 1)
    (hE : 3 * Real.log β + 3 * nO N ≤ t * β * s ^ 2 / (4 * KS N ^ 2)) :
    gN N (t * β) * Jc N (t * β) 1 ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N s, ex (-(t * β / 2 * Qd h y))) +
      ENNReal.ofReal ((C₀ / s ^ 6 + (volume (Rg 1)).toReal) * (β ^ 3)⁻¹) * gN N β := by
  have ht0 : 0 < t := by linarith
  have htβ : 0 < t * β := by positivity
  have hle : β ≤ t * β := le_mul_of_one_le_left hβ.le ht
  have hvol : volume (Rg 1) ≠ ∞ := by
    rw [Rg_eq_pi, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => vol_Bl_ne_top 1
  set v := (volume (Rg 1)).toReal with hv
  have e1 : Jc N (t * β) 1 ≤ Jc N (t * β) s + ENNReal.ofReal (C₀ / s ^ 6 * (β ^ 3)⁻¹) := by
    have h1 : ENNReal.ofReal (C₀ / (s ^ 6 * (t * β) ^ 3)) ≤ ENNReal.ofReal (C₀ / s ^ 6 * (β ^ 3)⁻¹) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left hC.le (by positivity) (by gcongr)
    refine le_trans ?_ (add_le_add le_rfl ((hS.far s _ hs htβ).trans h1))
    unfold Jc
    refine le_trans (lintegral_mono_set ?_) (lintegral_union_le _ _ _)
    intro x hx
    by_cases h : x ∈ Rg s
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hT : ex (-(t * β * s ^ 2 / (4 * KS N ^ 2))) * gN N (t * β / 2) ≤ ENNReal.ofReal ((β ^ 3)⁻¹) * gN N β := by
    refine (mul_le_mul_right ((gN_half (N := N) (t * β)).trans (mul_le_mul_right (gN_anti hβ hle) _)) _).trans ?_
    rw [← mul_assoc, ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h8 : (8 : ℝ) ^ nO N ≤ Real.exp (3 * nO N) := by
      have : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
      calc _ ≤ Real.exp 3 ^ nO N := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have hb : (β ^ 3)⁻¹ = Real.exp (-(3 * Real.log β)) := by
      rw [Real.exp_neg, show 3 * Real.log β = ((3 : ℕ) : ℝ) * Real.log β by norm_num, Real.exp_nat_mul, Real.exp_log hβ]
    calc _ ≤ Real.exp (-(t * β * s ^ 2 / (4 * KS N ^ 2))) * Real.exp (3 * nO N) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, hb]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : gN N (t * β) * Jc N (t * β) s ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N s, ex (-(t * β / 2 * Qd h y))) +
      ENNReal.ofReal (v * (β ^ 3)⁻¹) * gN N β := by
    unfold Jc
    rw [← lintegral_const_mul' _ _ (gN_ne_top _)]
    have e3 : ∀ h ∈ Rg s, gN N (t * β) * ex (-(t * β / 2 * Wh N h)) ≤
        (∫⁻ y in Sm N s, ex (-(t * β / 2 * Qd h y))) + ENNReal.ofReal ((β ^ 3)⁻¹) * gN N β := fun h _ => by
      rw [mul_comm, gN, ← qd_int htβ h, ← lintegral_add_compl _ (measurableSet_Sm s)]
      exact add_le_add le_rfl ((tail_q htβ h).trans hT)
    refine (setLIntegral_mono' (measurableSet_Rg s) e3).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine add_le_add le_rfl ((mul_le_mul_right (measure_mono (Rg_mono hs.le hs1)) _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_toReal hvol, ← hv, ENNReal.ofReal_mul ENNReal.toReal_nonneg]; ring
  calc _ ≤ gN N (t * β) * (Jc N (t * β) s + ENNReal.ofReal (C₀ / s ^ 6 * (β ^ 3)⁻¹)) := by gcongr
    _ = gN N (t * β) * Jc N (t * β) s + ENNReal.ofReal (C₀ / s ^ 6 * (β ^ 3)⁻¹) * gN N (t * β) := by ring
    _ ≤ ((∫⁻ h in Rg s, ∫⁻ y in Sm N s, ex (-(t * β / 2 * Qd h y))) + ENNReal.ofReal (v * (β ^ 3)⁻¹) * gN N β) +
        ENNReal.ofReal (C₀ / s ^ 6 * (β ^ 3)⁻¹) * gN N β :=
        add_le_add e2 (mul_le_mul_right (gN_anti hβ hle) _)
    _ = _ := by
        rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3; ring

set_option maxHeartbeats 1600000 in
/-- **Lower half.** -/
theorem lower_q {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) : ∃ k : ℝ, 1 ≤ k ∧
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β : ℝ), Sh c₀ C₀ N → Bq Q N → 0 < β → k * Q ^ 28 ≤ Real.log β →
      k * Real.log β ^ 11 ≤ β → Wm N β ≤ ENNReal.ofReal (1 + 1 / Q) * Zup N β := by
  set v := (volume (Rg 1)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  set R : ℝ := C₀ * 256 ^ 6 + v with hR
  have hR0 : 0 < R := by positivity
  refine ⟨16 + 2 ^ 21 + 16 * R / c₀, by
    have : 0 < 16 * R / c₀ := by positivity
    linarith, fun N _ Q β hS hQ hβ h1 h2 => ?_⟩
  set y := Real.log β with hy
  have hQ1 := hQ.one
  have hR1 : 0 < 16 * R / c₀ := by positivity
  have hQ28 : Q ≤ Q ^ 28 := le_self_pow₀ hQ1 (by norm_num)
  have hy28 : 16 * Q ^ 28 ≤ y := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1; linarith
  have hy16 : 16 ≤ y := by nlinarith
  have hQy : Q ≤ y := by nlinarith
  have hβ16 : Real.exp 16 ≤ β := (Real.le_log_iff_exp_le hβ).1 hy16
  have hK := KS_ge_one N
  set ρ := rq Q with hρ
  have hρ0 : 0 < ρ := rq_pos hQ1
  have hρ1 : ρ ≤ 1 := rq_le hQ1
  have hu0 : 0 ≤ CL N * ρ := mul_nonneg (CL_nonneg N) hρ0.le
  have hu := uq_le hQ
  set u := CL N * ρ with hud
  set w := (128 * Q ^ 2)⁻¹ with hw
  have hw0 : 0 < w := by positivity
  have hw128 : w ≤ 1 / 128 := by
    rw [hw, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith [one_le_pow₀ hQ1 (n := 2)])
  have hwQ : w * Q = 1 / 128 * (1 / Q) := by rw [hw]; field_simp
  have hQi : 1 / Q ≤ 1 := by rw [div_le_one (by linarith)]; exact hQ1
  have hQi0 : 0 < 1 / Q := by positivity
  have hm := hQ.links
  have hm0 : (0 : ℝ) ≤ nO N := Nat.cast_nonneg _
  have hρw : ρ ^ 2 ≤ w := by
    have h3 : ρ ≤ w := by
      rw [hρ, rq, hw]
      exact inv_anti₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hQ1 (sq_nonneg Q)])
    nlinarith
  set m := nO N with hmd
  -- the correction factors
  have h5 : ((5 * m + 11 : ℕ) : ℝ) * w ≤ 11 / 128 * (1 / Q) := by push_cast; nlinarith
  have hpow : (1 + w) ^ (5 * m + 11) ≤ (1 - 11 / 128 * (1 / Q))⁻¹ := by
    refine (pow_le_inv hw0.le (by linarith) (by linarith)).trans (inv_anti₀ (by linarith) (by linarith))
  have hlof : lof m (1 + u) ≤ (1 + w) ^ (3 * m + 3) := by
    unfold lof
    have h6 : √(1 + u) ≤ 1 + w := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 _)
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by positivity)
  have hlof0 : 0 ≤ lof m (1 + u) := by unfold lof; positivity
  have hdn : ((1 + ρ ^ 2) ^ 2) ^ (4 + m) ≤ (1 + w) ^ (2 * m + 8) := by
    rw [← pow_mul, show 2 * (4 + m) = 2 * m + 8 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hL1 : lof m (1 + u) * ((1 + ρ ^ 2) ^ 2) ^ (4 + m) ≤ (1 - 11 / 128 * (1 / Q))⁻¹ := by
    refine le_trans (mul_le_mul hlof hdn (by positivity) (by positivity)) (le_trans (le_of_eq ?_) hpow)
    rw [← pow_add]; congr 1; ring
  have hlof2 : lof m (1 + u) ≤ 2 := by
    refine hlof.trans ((pow_le_pow_right₀ (by linarith) (by omega : 3 * m + 3 ≤ 5 * m + 11)).trans (hpow.trans ?_))
    exact (inv_two (by positivity) (by linarith)).trans (by linarith)
  -- the Gaussian integral
  have hE : 3 * Real.log β + 3 * nO N ≤ (1 + u) * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) := by
    have h3 := ex_ge (N := N) (β := β) (k := 16 + 2 ^ 21 + 16 * R / c₀) (A := 2 ^ 21) hQ (by linarith) hQy
      (by norm_num) (by linarith) h2
    have h4 : β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) = β / (2 ^ 18 * (Q ^ 6 * KS N ^ 2)) := by
      rw [hρ, rq]; field_simp; norm_num
    have h6 : 8 * Q ^ 2 * y ≤ β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) := by
      rw [h4, le_div_iff₀ (by positivity)]
      calc _ = 2 ^ 21 * Q ^ 2 * y * (Q ^ 6 * KS N ^ 2) := by ring
        _ ≤ β := h3
    have h7 : β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) ≤ (1 + u) * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) := by
      gcongr; nlinarith
    have h8 : y ≤ Q ^ 2 * y := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hQ1)
    have h9 : (m : ℝ) ≤ Q ^ 2 * y := by linarith
    linarith
  have hg := gauss_q (N := N) (t := 1 + u) hS hC hβ (by linarith) (s := ρ / 2) (by positivity) (by linarith) hE
  set X := ∫⁻ h in Rg (ρ / 2), ∫⁻ y in Sm N (ρ / 2), ex (-((1 + u) * β / 2 * Qd h y)) with hX
  have hcl := (core_lower (N := N) hβ (s := ρ / 2) (by positivity) le_rfl hρ1).trans (Ic_le_Zup β _ _)
  rw [← hud, ← hX] at hcl
  set kk : ℝ≥0∞ := cH ^ 4 * cH ^ m with hkk
  have hkX : kk * X ≤ ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * Zup N β := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hcl _)
    have : ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * (dn ρ ^ 4 * dn ρ ^ m) = 1 := by
      rw [← pow_add, dn, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        mul_inv_cancel₀ (by positivity), one_pow, ENNReal.ofReal_one]
    calc kk * X = ENNReal.ofReal (((1 + ρ ^ 2) ^ 2) ^ (4 + m)) * (dn ρ ^ 4 * dn ρ ^ m) * (kk * X) := by
          rw [this, one_mul]
      _ = _ := by rw [hkk]; ring
  set r := C₀ / (ρ / 2) ^ 6 + v with hr
  have hrQ : r ≤ R * Q ^ 18 := by
    have h18 : 1 ≤ Q ^ 18 := one_le_pow₀ hQ1
    have e : C₀ / (ρ / 2) ^ 6 = C₀ * 256 ^ 6 * Q ^ 18 := by rw [hρ, rq]; field_simp; norm_num
    rw [hr, e, hR]; nlinarith
  have hr0 : 0 ≤ r := by positivity
  have hrem : ENNReal.ofReal (2 * r * (β ^ 3)⁻¹) * (cH ^ 4 * Gf N β) ≤ ENNReal.ofReal (1 / 8 * (1 / Q)) * Wm N β := by
    refine rem_le hS hc hβ16 (by positivity) ?_
    have h4 : 16 * R / c₀ * Q ^ 28 ≤ y := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h4
    have h19 : Q ^ 19 ≤ Q ^ 28 := pow_le_pow_right₀ hQ1 (by norm_num)
    calc 2 * r ≤ 2 * (R * Q ^ 18) := by linarith
      _ = 16 * R * Q ^ 19 * (1 / 8 * (1 / Q)) := by field_simp; norm_num
      _ ≤ 16 * R * Q ^ 28 * (1 / 8 * (1 / Q)) := by gcongr
      _ ≤ y * c₀ * (1 / 8 * (1 / Q)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  have hmain : Wm N β ≤ ENNReal.ofReal ((1 - 11 / 128 * (1 / Q))⁻¹) * Zup N β +
      ENNReal.ofReal (1 / 8 * (1 / Q)) * Wm N β := by
    refine (Wm_lo (N := N) (β := β) (t := 1 + u) (by linarith)).trans ?_
    calc _ ≤ ENNReal.ofReal (lof m (1 + u)) * (cH ^ 4 * (cH ^ m * (X + ENNReal.ofReal (r * (β ^ 3)⁻¹) * gN N β))) := by
          gcongr
      _ = ENNReal.ofReal (lof m (1 + u)) * (kk * X) +
          ENNReal.ofReal (lof m (1 + u)) * ENNReal.ofReal (r * (β ^ 3)⁻¹) * (cH ^ 4 * Gf N β) := by
          rw [hkk, Gf]; ring
      _ ≤ _ := by
          refine add_le_add ?_ (le_trans (mul_le_mul_left ?_ _) hrem)
          · refine (mul_le_mul_right hkX _).trans ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul hlof0]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hL1) _
          · rw [← ENNReal.ofReal_mul hlof0]
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ 2 * (r * (β ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hlof2 (by positivity)
              _ = _ := by ring
  refine (absorb (Wm_ne_top hβ.le) (by positivity) (by linarith) hmain).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  set x := 1 / Q
  rw [← mul_inv, inv_le_iff_one_le_mul₀ (mul_pos (by linarith) (by linarith))]
  nlinarith [mul_nonneg hQi0.le hQi0.le, mul_nonneg (mul_nonneg hQi0.le hQi0.le) hQi0.le]

end YangMills.TrackWC
