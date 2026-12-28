import YangMills.TrackWC.Weights

/-!
# Track WC, part 33: the decimated weights with explicit bounds

One step multiplies the relative error `ε` by at most a constant `A` and the radius `δ` of the lower bound by at least
`ε^J / A` (`step_q`). So after `n ≤ log log β` steps the weight is still within the bounds `Bd (1/log β) (1/√β) β`
(`weights_q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackD YangMills.TrackF

namespace YangMills.TrackWC

theorem Bd.mono {ε ε' δ δ' κ c : ℝ} {f : S2 → ℝ} (h : Bd ε δ κ c f) (hc : 0 < c) (hκ : 0 ≤ κ) (hε : ε ≤ ε')
    (hδ : δ' ≤ δ) : Bd ε' δ' κ c f := by
  refine ⟨fun u => (h.1 u).trans ?_, fun u hu => le_trans ?_ (h.2 u (hu.trans hδ))⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    have := mul_le_mul_of_nonneg_right hε (mul_nonneg hκ (ss_nonneg u)); linarith
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    have := mul_le_mul_of_nonneg_right hε (mul_nonneg hκ (ss_nonneg u)); linarith

/-! ## One link -/

theorem jr_exp_q : ∃ A : ℝ, 1 ≤ A ∧ ∀ c ε r : ℝ, 0 < c → 0 < ε → 1 ≤ r → A ≤ c ^ 3 * ε * r →
    Real.exp (-(c * r)) ≤ ε * jr r := by
  obtain ⟨k, hk, h⟩ := jr_lower
  refine ⟨max 1 (6 / k), le_max_left _ _, fun c ε r hc hε hr hA => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 : 6 / k ≤ c ^ 3 * ε * r := (le_max_right _ _).trans hA
  rw [div_le_iff₀ hk] at h1
  have h2 := Real.pow_div_factorial_le_exp (c * r) (by positivity) 3
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h2
  have hs : √r ≤ r := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hs2 : √r ^ 3 ≤ r ^ 2 := by
    have : √r ^ 2 = r := Real.sq_sqrt hr0.le
    calc √r ^ 3 = √r ^ 2 * √r := by ring
      _ ≤ r * r := by rw [this]; gcongr
      _ = _ := by ring
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) hs2) hk.le).trans (h r hr)) hε.le)
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity) h2).trans ?_
  rw [inv_div, div_le_iff₀ (by positivity)]
  calc (6 : ℝ) ≤ c ^ 3 * ε * r * k := h1
    _ = _ := by field_simp

theorem jr_slow_q : ∃ D : ℝ, 1 ≤ D ∧ ∀ ε r t : ℝ, 0 < ε → ε ≤ 1 → 4 ≤ r → 1 - ε / (2 * D) ≤ t → t ≤ 1 →
    jr (t * r) ≤ Real.exp ε * jr r := by
  obtain ⟨D, hD, h⟩ := jr_double
  refine ⟨D, hD, fun ε r t hε hε1 hr ht ht1 => ?_⟩
  have hD0 : 0 < D := by linarith
  have hκ2 : 2 * (1 - t) * D ≤ ε := by
    have h2 : 1 - t ≤ ε / (2 * D) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hκ1 : 1 - t ≤ 1 / 2 := by nlinarith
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

theorem jr_grow_q : ∃ A : ℝ, 1 ≤ A ∧ ∀ ε R : ℝ, 0 < ε → ε ≤ 1 → A ≤ ε ^ 6 * R → ∀ r : ℝ, 0 ≤ r → r ≤ R →
    jr r ≤ Real.exp (ε + ε * (R - r)) * jr R := by
  obtain ⟨D, hD, h⟩ := jr_slow_q
  obtain ⟨A, hA, he⟩ := jr_exp_q
  have hD0 : 0 < D := by linarith
  refine ⟨4 + A * (2 * D) ^ 3, by have : 0 < A * (2 * D) ^ 3 := by positivity
                                  linarith, fun ε R hε hε1 hR r hr hrR => ?_⟩
  have h6 : 0 < ε ^ 6 := by positivity
  have h61 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε1
  have hAD : 0 < A * (2 * D) ^ 3 := by positivity
  have hR0 : 0 < R := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos h6.le (not_lt.1 hn); linarith
  have hR4 : 4 ≤ R := by nlinarith
  set κ := ε / (2 * D) with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 := he (ε * κ) 1 R (by positivity) one_pos (by linarith) (by
    have e : (ε * κ) ^ 3 * 1 * R = ε ^ 6 * R / (2 * D) ^ 3 := by rw [hκ]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith)
  have hj := jr_pos (r := R)
  by_cases hc : (1 - κ) * R ≤ r
  · have h2 := h ε R (r / R) hε hε1 hR4 (by rw [le_div_iff₀ hR0]; exact hc) (by rw [div_le_one hR0]; exact hrR)
    rw [div_mul_cancel₀ _ hR0.ne'] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hj.le)
    have := mul_nonneg hε.le (sub_nonneg.2 hrR); linarith
  · have h2 : κ * R ≤ R - r := by linarith [not_le.1 hc]
    have h3 : 1 ≤ Real.exp (ε * κ * R) * jr R := by
      rw [one_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h1
      rwa [mul_comm] at h1
    refine (jr_le_one hr).trans (h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hj.le))
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

theorem conv_upper_q : ∃ A : ℝ, 1 ≤ A ∧ ∀ ε a b : ℝ, 0 < ε → ε < 1 → 0 < a → 0 < b → A ≤ ε ^ 6 * (a + b) → ∀ z : S2,
    Iw a b z ≤ Real.exp (ε - (1 - ε) * (a * b / (a + b)) * ss z) * jr (a + b) := by
  obtain ⟨A, hA, h⟩ := jr_grow_q
  refine ⟨A, hA, fun ε a b hε hε1 ha hb hR z => ?_⟩
  obtain ⟨r, hr, h2, h3⟩ := conv_wilson ha hb z
  have hrR : r ≤ a + b := by
    refine (sq_le_sq₀ hr (by linarith)).1 ?_
    rw [h2]; nlinarith [mul_nonneg (mul_pos ha hb).le (ss_nonneg z)]
  have hq : a * b / (a + b) * ss z ≤ a + b - r := by
    have hR0 : 0 < a + b := by linarith
    by_contra hc
    have hc := not_le.1 hc
    have e1 : a * b / (a + b) * (a + b) = a * b := by field_simp
    have e2 : (a + b - r) * (a + b + r) = 2 * (a * b) * ss z := by linear_combination -h2
    have h4 : (a + b - r) * (a + b + r) ≤ (a + b - r) * (2 * (a + b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 := mul_lt_mul_of_pos_right hc (by linarith : 0 < 2 * (a + b))
    have e3 : a * b / (a + b) * ss z * (2 * (a + b)) = 2 * (a * b) * ss z := by
      rw [show a * b / (a + b) * ss z * (2 * (a + b)) = 2 * (a * b / (a + b) * (a + b)) * ss z by ring, e1]
    linarith
  rw [h3]
  calc _ ≤ Real.exp (-(a + b - r)) * (Real.exp (ε + ε * (a + b - r)) * jr (a + b)) :=
        mul_le_mul_of_nonneg_left (h ε _ hε hε1.le hR r hr hrR) (Real.exp_pos _).le
    _ = Real.exp (ε - (1 - ε) * (a + b - r)) * jr (a + b) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) jr_pos.le
        have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1 - ε)
        linarith

theorem Iw_upper_q {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : ∃ A : ℝ, 1 ≤ A ∧ ∀ η ζ β : ℝ, 0 < η → η < 1 → 0 < ζ →
    ζ ≤ η / A → 0 < β → A ≤ η ^ 6 * β → ∀ z : S2, Iw ((1 - ζ) * (l * β)) ((1 - ζ) * (m * β)) z ≤
      Real.exp (2 * η - (1 - η) * (1 - ζ) * (l * m / (l + m) * β * ss z)) * jr ((l + m) * β) := by
  obtain ⟨D, hD, hslow⟩ := jr_slow_q
  obtain ⟨A₁, hA₁, hup⟩ := conv_upper_q
  have hR : 0 < l + m := by linarith
  have p1 : 0 < 2 * A₁ / (l + m) := by positivity
  have p2 : 0 < 8 / (l + m) := by positivity
  refine ⟨2 * D + 2 * A₁ / (l + m) + 8 / (l + m), by linarith, fun η ζ β hη hη1 hζ hζA hβ hA z => ?_⟩
  set A := 2 * D + 2 * A₁ / (l + m) + 8 / (l + m) with hAd
  have hη6 : η ^ 6 ≤ 1 := pow_le_one₀ hη.le hη1.le
  have hη60 : 0 < η ^ 6 := by positivity
  have hAβ : A ≤ β := by nlinarith
  have hζD : ζ ≤ η / (2 * D) := hζA.trans (div_le_div_of_nonneg_left hη.le (by linarith) (by linarith))
  have hζ2 : ζ ≤ 1 / 2 := by
    refine hζD.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hβ2 : 8 ≤ β * (l + m) := by
    have : 8 / (l + m) ≤ β := by linarith
    rwa [div_le_iff₀ hR] at this
  have hβ1 : 2 * A₁ ≤ η ^ 6 * β * (l + m) := by
    have : 2 * A₁ / (l + m) ≤ η ^ 6 * β := by linarith
    rwa [div_le_iff₀ hR] at this
  have h1ζ : 0 < 1 - ζ := by linarith
  have hab : (1 - ζ) * (l * β) + (1 - ζ) * (m * β) = (1 - ζ) * ((l + m) * β) := by ring
  have h4 := hup η ((1 - ζ) * (l * β)) ((1 - ζ) * (m * β)) hη hη1 (by positivity) (by positivity) (by
    rw [hab]
    have : 1 / 2 * (η ^ 6 * β * (l + m)) ≤ (1 - ζ) * (η ^ 6 * β * (l + m)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith) z
  rw [q_scale hl hm hβ h1ζ, hab] at h4
  have h5 := hslow η ((l + m) * β) (1 - ζ) hη hη1.le (by linarith) (by linarith) (by linarith)
  refine (h4.trans (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1600000 in
theorem Iw_lower_q {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : ∃ A : ℝ, 1 ≤ A ∧ ∀ η ζ δ β : ℝ, 0 < η → η < 1 → 0 < ζ →
    ζ ≤ η / A → 0 < δ → δ ≤ 1 → 0 < β → A ≤ (η * δ) ^ 6 * β → ∀ z : S2, ss z ≤ min (δ / 16) η →
      Real.exp (-(2 * η) - (1 + 3 * η) * (l * m / (l + m) * β * ss z)) * jr ((l + m) * β) ≤
        Iw ((1 + ζ) * (l * β)) ((1 + ζ) * (m * β)) z - Real.exp (-(min l m * β * δ / 2)) := by
  obtain ⟨D, hD, hslow⟩ := jr_slow_q
  obtain ⟨A₀, hA₀, hexp⟩ := jr_exp_q
  have hR : 0 < l + m := by linarith
  set A := min l m with hA
  have hA0 : 0 < A := lt_min hl hm
  set q := l * m / (l + m) with hq
  have hq0 : 0 < q := by positivity
  have hqA : q ≤ A := by
    refine le_min ?_ ?_ <;> rw [hq, div_le_iff₀ hR] <;> nlinarith [mul_pos hl hm]
  set c₁ := A / 4 / (2 * (l + m)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have p1 : 0 < A₀ / (c₁ ^ 3 * (l + m)) := by positivity
  have p2 : 0 < 4 / (l + m) := by positivity
  refine ⟨4 * D + A₀ / (c₁ ^ 3 * (l + m)) + 4 / (l + m), by linarith, fun η ζ δ β hη hη1 hζ hζA hδ hδ1 hβ hAβ z hz => ?_⟩
  set B := 4 * D + A₀ / (c₁ ^ 3 * (l + m)) + 4 / (l + m) with hBd
  have hηδ : η * δ ≤ 1 := by nlinarith
  have hηδ0 : 0 < η * δ := by positivity
  have h61 : (η * δ) ^ 6 ≤ 1 := pow_le_one₀ hηδ0.le hηδ
  have hBβ : B ≤ β := by nlinarith
  have hζκ : ζ ≤ η / (4 * D) := hζA.trans (div_le_div_of_nonneg_left hη.le (by linarith) (by linarith))
  have hζη : ζ ≤ η := hζκ.trans (div_le_self hη.le (by linarith))
  have h1e : η / 2 ≤ 1 - Real.exp (-η) := by
    have h2 := Real.exp_bound_div_one_sub_of_interval hη.le hη1
    have h3 := Real.add_one_le_exp η
    have h4 : Real.exp (-η) ≤ (1 + η)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith)
    have h5 : (1 + η)⁻¹ ≤ 1 - η / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have h1e0 : 0 < 1 - Real.exp (-η) := by linarith
  have hβ4 : 4 ≤ β * (l + m) := by
    have : 4 / (l + m) ≤ β := by linarith
    rwa [div_le_iff₀ hR] at this
  have herr := hexp (A * δ / 4 / (2 * (l + m))) (1 - Real.exp (-η)) (2 * (l + m) * β) (by positivity) h1e0 (by linarith) (by
    have e : (A * δ / 4 / (2 * (l + m))) ^ 3 = c₁ ^ 3 * δ ^ 3 := by rw [hc₁]; ring
    rw [e]
    have h2 : A₀ / (c₁ ^ 3 * (l + m)) ≤ (η * δ) ^ 6 * β := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (η * δ) ^ 6 ≤ δ ^ 3 * η := by
      have a1 : δ ^ 6 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
      have a2 : η ^ 6 ≤ η ^ 1 := pow_le_pow_of_le_one hη.le hη1.le (by norm_num)
      rw [mul_pow, mul_comm]
      rw [pow_one] at a2
      exact mul_le_mul a1 a2 (by positivity) (by positivity)
    calc A₀ ≤ (η * δ) ^ 6 * β * (c₁ ^ 3 * (l + m)) := h2
      _ ≤ δ ^ 3 * η * β * (c₁ ^ 3 * (l + m)) := by gcongr
      _ = c₁ ^ 3 * δ ^ 3 * (η / 2) * (2 * (l + m) * β) := by ring
      _ ≤ _ := by gcongr)
  have hz1 : ss z ≤ δ / 16 := hz.trans (min_le_left _ _)
  have hz2 : ss z ≤ η := hz.trans (min_le_right _ _)
  have hsz := ss_nonneg z
  have hs := mul_nonneg (mul_nonneg hq0.le hβ.le) hsz
  have h1ζ : 0 < 1 + ζ := by linarith
  have hab : (1 + ζ) * (l * β) + (1 + ζ) * (m * β) = (1 + ζ) * ((l + m) * β) := by ring
  have h4 := conv_lower (a := (1 + ζ) * (l * β)) (b := (1 + ζ) * (m * β)) (by positivity) (by positivity)
    (z := z) (by linarith)
  rw [q_scale hl hm hβ h1ζ, hab] at h4
  set X := (1 + ss z) * ((1 + ζ) * (q * β) * ss z) with hX
  set J := jr ((1 + ζ) * ((l + m) * β)) with hJ
  have hJ0 : 0 < J := jr_pos
  have hX1 : X ≤ (1 + 3 * η) * (q * β * ss z) := by
    rw [hX, show (1 + ss z) * ((1 + ζ) * (q * β) * ss z) = (1 + ss z) * (1 + ζ) * (q * β * ss z) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hs
    nlinarith [mul_le_mul hz2 (hζη.trans hη1.le) hζ.le hη.le]
  have hX2 : X ≤ A * β * δ / 4 := by
    have h1 : q * β * ss z ≤ A * β * (δ / 16) := by gcongr
    have h2 : (1 + 3 * η) * (q * β * ss z) ≤ 4 * (q * β * ss z) := mul_le_mul_of_nonneg_right (by linarith) hs
    linarith
  have h5 : Real.exp (-η) * jr ((l + m) * β) ≤ J := by
    have h6 := hslow η ((1 + ζ) * ((l + m) * β)) (1 / (1 + ζ)) hη hη1.le (by nlinarith) (by
      rw [le_div_iff₀ h1ζ]
      have e : η / (2 * D) = 2 * (η / (4 * D)) := by field_simp; norm_num
      have h7 : 0 ≤ η / (2 * D) * ζ := by positivity
      nlinarith) (by rw [div_le_one h1ζ]; linarith)
    have e : 1 / (1 + ζ) * ((1 + ζ) * ((l + m) * β)) = (l + m) * β := by field_simp
    rw [e] at h6
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h6
  have h6 : Real.exp (-(A * β * δ / 2)) ≤ (1 - Real.exp (-η)) * (Real.exp (-X) * J) := by
    have h7 : jr (2 * (l + m) * β) ≤ J := jr_anti (by nlinarith [mul_pos hR hβ])
    have h8 : Real.exp (-(A * β * δ / 4)) ≤ (1 - Real.exp (-η)) * J := by
      refine le_trans (le_of_eq ?_) (herr.trans (mul_le_mul_of_nonneg_left h7 h1e0.le))
      congr 1; field_simp
    have h9 : Real.exp (-(A * β * δ / 2)) ≤ Real.exp (-X) * Real.exp (-(A * β * δ / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ _ := h9
      _ ≤ Real.exp (-X) * ((1 - Real.exp (-η)) * J) := mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
      _ = _ := by ring
  have h7 : Real.exp (-η) * (Real.exp (-X) * (Real.exp (-η) * jr ((l + m) * β))) ≤
      Real.exp (-η) * (Real.exp (-X) * J) := by gcongr
  have h8 : Real.exp (-(2 * η) - (1 + 3 * η) * (q * β * ss z)) * jr ((l + m) * β) ≤
      Real.exp (-η) * (Real.exp (-X) * (Real.exp (-η) * jr ((l + m) * β))) := by
    rw [show Real.exp (-η) * (Real.exp (-X) * (Real.exp (-η) * jr ((l + m) * β))) =
      Real.exp (-η) * Real.exp (-X) * Real.exp (-η) * jr ((l + m) * β) by ring, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) jr_pos.le
  linarith

/-! ## One step -/

/-- **Convolution**, explicit. -/
theorem conv_q {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (ε δ β c c' : ℝ) (f g : S2 → ℝ),
    Continuous f → Continuous g → (∀ u, 0 < f u) → (∀ u, 0 < g u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < β →
      0 < c → 0 < c' → A ≤ (ε * δ) ^ 6 * β → Bd (ε / A) δ (l * β) c f → Bd (ε / A) δ (m * β) c' g →
        ∃ c'' : ℝ, 0 < c'' ∧ Bd ε (δ * ε / A) (l * m / (l + m) * β) c'' (TrackF.conv sig f g) := by
  obtain ⟨A₁, hA₁, hU⟩ := Iw_upper_q hl hm
  obtain ⟨A₂, hA₂, hL⟩ := Iw_lower_q hl hm
  have hlm : 0 < l + m := by linarith
  refine ⟨8 ^ 6 * (A₁ + A₂), by linarith, fun ε δ β c c' f g hf hg hf0 hg0 hε hε1 hδ hδ1 hβ hc hc' hA h1 h2 => ?_⟩
  set A := 8 ^ 6 * (A₁ + A₂) with hAd
  have hA0 : 0 < A := by positivity
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by linarith
  set ζ := ε / A with hζ
  have hζ0 : 0 < ζ := by positivity
  have e8 : ∀ B : ℝ, 0 < B → 8 * B ≤ A → ζ ≤ η / B := fun B hB h => by
    rw [hζ, hη, div_div]; exact div_le_div_of_nonneg_left hε.le (by positivity) h
  have hεδ : (η * δ) ^ 6 * β = (ε * δ) ^ 6 * β / 8 ^ 6 := by rw [hη]; ring
  have hc2 : A₂ ≤ (η * δ) ^ 6 * β := by rw [hεδ, le_div_iff₀ (by positivity)]; linarith
  have hc1 : A₁ ≤ η ^ 6 * β := by
    have a1 : A₁ ≤ (η * δ) ^ 6 * β := by rw [hεδ, le_div_iff₀ (by positivity)]; linarith
    have a2 : (η * δ) ^ 6 ≤ η ^ 6 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hη0.le hδ1) 6
    exact a1.trans (mul_le_mul_of_nonneg_right a2 hβ.le)
  have hU := hU η ζ β hη0 hη1 hζ0 (e8 A₁ (by linarith) (by linarith)) hβ hc1
  have hL := hL η ζ δ β hη0 hη1 hζ0 (e8 A₂ (by linarith) (by linarith)) hδ hδ1 hβ hc2
  have hζη : ζ ≤ η := (e8 A₁ (by linarith) (by linarith)).trans (div_le_self hη0.le hA₁)
  have hq0 : 0 < l * m / (l + m) := by positivity
  obtain ⟨u1, l1⟩ := h1
  obtain ⟨u2, l2⟩ := h2
  have hj := jr_pos (r := (l + m) * β)
  refine ⟨c * c' * jr ((l + m) * β), by positivity, fun z => ?_, fun z hz => ?_⟩
  · have hs := mul_nonneg (mul_nonneg hq0.le hβ.le) (ss_nonneg z)
    refine (upper_core hf hg hg0 hc u1 u2 z).trans
      ((mul_le_mul_of_nonneg_left (hU z) (by positivity)).trans ?_)
    rw [show ∀ x y : ℝ, c * c' * Real.exp (2 * ζ) * (Real.exp x * y) = c * c' * y * (Real.exp (2 * ζ) * Real.exp x) from
      fun _ _ => by ring, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h6 : 1 - ε ≤ (1 - η) * (1 - ζ) := by nlinarith [mul_nonneg hη0.le hζ0.le]
    have h7 := mul_le_mul_of_nonneg_right h6 hs
    linarith
  · have hz' : ss z ≤ min (δ / 16) η := by
      refine hz.trans (le_min ?_ ?_)
      · rw [div_le_div_iff₀ hA0 (by norm_num)]
        have : δ * ε ≤ δ := mul_le_of_le_one_right hδ.le hε1.le
        nlinarith
      · rw [hη, div_le_div_iff₀ hA0 (by norm_num)]
        have : δ * ε ≤ ε := mul_le_of_le_one_left hε.le hδ1
        nlinarith
    have hs := mul_nonneg (mul_nonneg hq0.le hβ.le) (ss_nonneg z)
    have hAβ : ∀ x, min l m ≤ x → 0 < x → min l m * β ≤ (1 + ζ) * (x * β) := fun x hx hx0 => by
      have h3 := mul_le_mul_of_nonneg_right hx hβ.le
      have h4 := mul_nonneg hζ0.le (mul_pos hx0 hβ).le
      linarith
    have hA0 : 0 < min l m := lt_min hl hm
    refine le_trans ?_ (lower_core hf hg hf0 hg0 hc hc' l1 l2 z
      (hAβ l (min_le_left _ _) hl) (hAβ m (min_le_right _ _) hm) (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hL z hz') (by positivity))
    rw [show ∀ x y : ℝ, c * c' * Real.exp (-(2 * ζ)) * (Real.exp x * y) =
      c * c' * y * (Real.exp (-(2 * ζ)) * Real.exp x) from fun _ _ => by ring, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h7 := mul_le_mul_of_nonneg_right (by linarith : 1 + 3 * η ≤ 1 + ε) hs
    linarith

theorem Bd.pow {ε δ κ c : ℝ} {f : S2 → ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : 0 < ε) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hf : ∀ u, 0 < f u) (h : Bd (ε / k) δ κ c f) : Bd ε δ (k * κ) (c ^ k) fun u => f u ^ k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hle : ε / k ≤ ε := div_le_self hε.le hk1
  have hs : ∀ u, 0 ≤ (ε - ε / k) * (k * (κ * ss u)) := fun u =>
    mul_nonneg (by linarith) (mul_nonneg hk0.le (mul_nonneg hκ (ss_nonneg u)))
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · refine (pow_le_pow_left₀ (hf u).le (h.1 u) k).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e : (k : ℝ) * (ε / k - (1 - ε / k) * κ * ss u) =
        ε - (1 - ε) * (k * κ) * ss u - (ε - ε / k) * (k * (κ * ss u)) := by field_simp; ring
    rw [e]; linarith [hs u]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.2 u hu) k)
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e : (k : ℝ) * (-(ε / k) - (1 + ε / k) * κ * ss u) =
        -ε - (1 + ε) * (k * κ) * ss u + (ε - ε / k) * (k * (κ * ss u)) := by field_simp; ring
    rw [e]; linarith [hs u]

theorem cont_convPow {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ u, 0 < f u) (j : ℕ) :
    Continuous (TrackF.convPow sig f j) ∧ ∀ u, 0 < TrackF.convPow sig f j u := by
  induction j with
  | zero => exact ⟨hf, hf0⟩
  | succ j ih => exact ⟨continuous_conv sig ih.1 hf, conv_pos sig ih.1 hf ih.2 hf0⟩

/-- **Convolution powers**, explicit. -/
theorem convPow_q {l : ℝ} (hl : 0 < l) (j : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (ε δ β c : ℝ) (f : S2 → ℝ),
    Continuous f → (∀ u, 0 < f u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < β → 0 < c →
      A ≤ (ε ^ (j + 1) * δ) ^ 6 * β → Bd (ε / A) δ (l * β) c f →
        ∃ c' : ℝ, 0 < c' ∧ Bd ε (δ * ε ^ j / A) (l / (j + 1) * β) c' (TrackF.convPow sig f j) := by
  induction j with
  | zero =>
    refine ⟨1, le_rfl, fun ε δ β c f _ _ _ _ _ _ _ hc _ h => ⟨c, hc, ?_⟩⟩
    simpa [TrackF.convPow] using h
  | succ j ih =>
    obtain ⟨A₁, hA₁, h1⟩ := ih
    have hj : (0 : ℝ) < j + 1 := by positivity
    obtain ⟨B, hB, h2⟩ := conv_q (l := l / (j + 1)) (m := l) (by positivity) hl
    have hP : 1 ≤ B ^ (j + 1) * A₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hA₁
    have hB0 : 0 < B := by linarith
    have hA0 : 0 < A₁ := by linarith
    set P := B ^ (j + 1) * A₁ with hPd
    have hP6 : P ≤ P ^ 6 := le_self_pow₀ hP (by norm_num)
    have hBP : B ≤ B ^ (j + 1) := le_self_pow₀ hB (by omega)
    refine ⟨P ^ 6 * B, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) hB,
      fun ε δ β c f hf hf0 hε hε1 hδ hδ1 hβ hc hA h => ?_⟩
    have hPA : P ≤ P ^ 6 * B := hP6.trans (le_mul_of_one_le_right (by positivity) hB)
    have hA0' : 0 < P ^ 6 * B := by positivity
    set ε₁ := ε / B with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    have hε₁ε : ε₁ ≤ ε := div_le_self hε.le hB
    set δ₁ := δ * ε₁ ^ j / A₁ with hδ₁
    have hδ₁0 : 0 < δ₁ := by positivity
    have hδ₁δ : δ₁ ≤ δ := by
      rw [hδ₁]
      refine (div_le_self (by positivity) hA₁).trans (mul_le_of_le_one_right hδ.le ?_)
      exact pow_le_one₀ hε₁0.le (by linarith)
    have hl' : 0 ≤ l * β := by positivity
    -- the first factor
    have k1 : A₁ ≤ (ε₁ ^ (j + 1) * δ) ^ 6 * β := by
      have e : (ε₁ ^ (j + 1) * δ) ^ 6 * β = (ε ^ (j + 1) * δ) ^ 6 * β / (B ^ (j + 1)) ^ 6 := by
        rw [hε₁, div_pow]; field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have a1 : A₁ * (B ^ (j + 1)) ^ 6 ≤ P ^ 6 * B := by
        calc _ ≤ A₁ ^ 6 * (B ^ (j + 1)) ^ 6 := by gcongr; exact le_self_pow₀ hA₁ (by norm_num)
          _ = P ^ 6 := by rw [hPd]; ring
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
      refine a1.trans (hA.trans (mul_le_mul_of_nonneg_right ?_ hβ.le))
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hδ.le) 6
      exact pow_le_pow_of_le_one hε.le hε1.le (by omega)
    obtain ⟨c₁, hc₁, b1⟩ := h1 ε₁ δ β c f hf hf0 hε₁0 (by linarith) hδ hδ1 hβ hc k1 (h.mono hc hl' (by
      rw [hε₁, div_div]
      refine div_le_div_of_nonneg_left hε.le (by positivity) (le_trans ?_ hPA)
      rw [hPd]; gcongr) le_rfl)
    -- the second factor
    have b2 : Bd (ε / B) δ₁ (l * β) c f := h.mono hc hl' (by
      refine div_le_div_of_nonneg_left hε.le hB0 ?_
      exact le_mul_of_one_le_left hB0.le (one_le_pow₀ hP)) hδ₁δ
    have k2 : B ≤ (ε * δ₁) ^ 6 * β := by
      have e : (ε * δ₁) ^ 6 * β = (ε ^ (j + 1) * δ) ^ 6 * β / (B ^ j * A₁) ^ 6 := by
        rw [hδ₁, hε₁, div_pow]; field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have a1 : B * (B ^ j * A₁) ^ 6 ≤ P ^ 6 * B := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) hB0.le
        rw [hPd]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega)) hA0.le
      refine a1.trans (hA.trans (mul_le_mul_of_nonneg_right ?_ hβ.le))
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hδ.le) 6
      exact pow_le_pow_of_le_one hε.le hε1.le (by omega)
    obtain ⟨g1, g2⟩ := cont_convPow hf hf0 j
    obtain ⟨c₂, hc₂, b3⟩ := h2 ε δ₁ β c₁ c _ f g1 hf g2 hf0 hε hε1 hδ₁0 (hδ₁δ.trans hδ1) hβ hc₁ hc k2 b1 b2
    have e : l / (j + 1) * l / (l / (j + 1) + l) = l / ((j + 1 : ℕ) + 1) := by push_cast; field_simp; ring
    rw [e] at b3
    refine ⟨c₂, hc₂, b3.mono hc₂ (by positivity) le_rfl ?_⟩
    have e2 : δ₁ * ε / B = δ * ε ^ (j + 1) / P := by
      rw [hδ₁, hε₁, hPd, div_pow]; field_simp; ring
    rw [e2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hPA

/-- **One decimation step**, explicit. -/
theorem step_q {b : ℕ} (hb : 2 ≤ b) : ∃ (A : ℝ) (J : ℕ), 1 ≤ A ∧ ∀ (ε δ β c : ℝ) (f : S2 → ℝ),
    Continuous f → (∀ u, 0 < f u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < β → 0 < c → A ≤ (ε ^ J * δ) ^ 6 * β →
      Bd (ε / A) δ β c f → ∃ c' : ℝ, 0 < c' ∧ Bd ε (δ * ε ^ J / A) β c' (mkStep sig b (b ^ (4 - 2)) f) := by
  have hb2 : 1 ≤ b ^ (4 - 2) := Nat.one_le_pow _ _ (by omega)
  have hk1 : (1 : ℝ) ≤ ((b ^ (4 - 2) : ℕ) : ℝ) := by exact_mod_cast hb2
  set k := b ^ (4 - 2) with hk
  obtain ⟨A, hA, h1⟩ := convPow_q (l := (k : ℝ)) (by linarith) (b ^ 2 - 1)
  have hJ : b ^ 2 - 1 + 1 = b ^ 2 := Nat.sub_add_cancel hb2
  have hA0 : 0 < A := by linarith
  refine ⟨A * k, b ^ 2, one_le_mul_of_one_le_of_one_le hA hk1,
    fun ε δ β c f hf hf0 hε hε1 hδ hδ1 hβ hc hc2 h => ?_⟩
  have h2 : Bd (ε / A) δ (k * β) (c ^ k) fun u => f u ^ k := by
    refine Bd.pow hb2 (by positivity) hβ.le hc hf0 ?_
    rwa [div_div]
  obtain ⟨c', hc', h3⟩ := h1 ε δ β (c ^ k) (fun u => f u ^ k) (hf.pow k) (fun u => pow_pos (hf0 u) k) hε hε1 hδ hδ1 hβ
    (by positivity) (by rw [hJ]; exact (le_mul_of_one_le_right hA0.le hk1).trans hc2) h2
  have e : (k : ℝ) / (((b ^ 2 - 1 : ℕ) : ℝ) + 1) * β = β := by
    have : ((b ^ 2 - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have h3 : b ^ 2 - 1 + 1 = b ^ 2 := hJ
      exact_mod_cast h3
    rw [this, div_self (by linarith), one_mul]
  rw [e] at h3
  have hI : 0 < (∫ y, f y ^ k ∂sig) ^ (b ^ 2) :=
    pow_pos (integral_pos_of_cont sig (hf.pow _) fun x => pow_pos (hf0 x) _) _
  set I := (∫ y, f y ^ k ∂sig) ^ (b ^ 2)
  have h4 := h3.mono (ε' := ε) (δ' := δ * ε ^ b ^ 2 / (A * k)) hc' hβ.le le_rfl (by
    refine div_le_div₀ (by positivity) ?_ hA0 (le_mul_of_one_le_right hA0.le hk1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1.le (by omega)) hδ.le)
  refine ⟨c' / I, by positivity, fun u => ?_, fun u hu => ?_⟩
  · unfold mkStep
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h4.1 u) hI.le
  · unfold mkStep
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h4.2 u hu) hI.le

theorem decW_cont {b : ℕ} (hb : 2 ≤ b) (β : ℝ) (n : ℕ) :
    Continuous (decW UGroup.su2 b β n) ∧ ∀ u, 0 < decW UGroup.su2 b β n u :=
  ⟨(AW_decW hb n).cont β, (AW_decW hb n).pos β⟩

/-- **`n` steps.** -/
theorem iter_q {b : ℕ} (hb : 2 ≤ b) : ∃ (A : ℝ) (J : ℕ), 1 ≤ A ∧ ∀ (n : ℕ) (ω β : ℝ), 0 < ω → ω * A ^ n < 1 → 0 < β →
    A ≤ (ω ^ J * (ω ^ J / A) ^ n) ^ 6 * β →
      ∃ c : ℝ, 0 < c ∧ Bd (ω * A ^ n) ((ω ^ J / A) ^ n) β c (decW UGroup.su2 b β n) := by
  obtain ⟨A, J, hA, h⟩ := step_q hb
  have hA0 : 0 < A := by linarith
  refine ⟨A, J, hA, fun n => ?_⟩
  induction n with
  | zero =>
    intro ω β hω _ hβ _
    refine ⟨1, one_pos, fun u => ?_, fun u _ => ?_⟩ <;>
      rw [show decW UGroup.su2 b β 0 = wilsonW UGroup.su2 β from rfl, wilson_ss, one_mul] <;>
      refine Real.exp_le_exp.2 ?_ <;> rw [pow_zero, mul_one] <;>
      nlinarith [mul_nonneg hβ.le (ss_nonneg u), mul_nonneg hω.le (mul_nonneg hβ.le (ss_nonneg u))]
  | succ n ih =>
    intro ω β hω h1 hβ h2
    have hAn : 1 ≤ A ^ n := one_le_pow₀ hA
    have hAn1 : A ^ n ≤ A ^ (n + 1) := pow_le_pow_right₀ hA (by omega)
    have hω1 : ω < 1 := by
      have := le_mul_of_one_le_right hω.le (hAn.trans hAn1); linarith
    have hr0 : 0 < ω ^ J / A := by positivity
    have hr1 : ω ^ J / A ≤ 1 := (div_le_self (by positivity) hA).trans (pow_le_one₀ hω.le hω1.le)
    have h3 : A ≤ (ω ^ J * (ω ^ J / A) ^ n) ^ 6 * β := by
      refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) hβ.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) (by positivity)
    obtain ⟨c, hc, hB⟩ := ih ω β hω (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hAn1 hω.le) h1) hβ h3
    have hωε : ω ≤ ω * A ^ (n + 1) := le_mul_of_one_le_right hω.le (hAn.trans hAn1)
    obtain ⟨g1, g2⟩ := decW_cont hb β n
    obtain ⟨c', hc', hB'⟩ := h (ω * A ^ (n + 1)) ((ω ^ J / A) ^ n) β c _ g1 g2 (by positivity) h1 (by positivity)
      (pow_le_one₀ hr0.le hr1) hβ hc (by
        refine h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) hβ.le)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω.le hωε J) (by positivity)) (by
        have e : ω * A ^ (n + 1) / A = ω * A ^ n := by rw [pow_succ]; field_simp
        rw [e]; exact hB)
    refine ⟨c', hc', hB'.mono hc' hβ.le le_rfl ?_⟩
    rw [pow_succ, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hω.le hωε J) hA0.le

/-- **The decimated weights up to `log log β` steps.** -/
theorem weights_q {b : ℕ} (hb : 2 ≤ b) : ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ Real.log (Real.log β) →
    ∃ c : ℝ, 0 < c ∧ Bd (1 / Real.log β) (1 / √β) β c (decW UGroup.su2 b β n) := by
  obtain ⟨A, J, hA, h⟩ := iter_q hb
  have hA0 : 0 < A := by linarith
  set a := Real.log A with ha
  have ha0 : 0 ≤ a := Real.log_nonneg hA
  set B := 2 * (J * (1 + a)) + a with hB
  have hB0 : 0 ≤ B := by positivity
  have hT : Tendsto (fun β : ℝ => Real.log (Real.log β)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hT.eventually_ge_atTop (1 + 6 * (a + 6 * B)), Real.tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop 1] with β ht hy hβ n hn
  set y := Real.log β with hyd
  set t := Real.log y with htd
  have hβ0 : 0 < β := by linarith
  have hy0 : 0 < y := by linarith
  have ht1 : 1 ≤ t := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (by positivity : 0 ≤ a + 6 * B)]
  have hey : Real.exp t = y := Real.exp_log hy0
  have heβ : Real.exp y = β := Real.exp_log hβ0
  have heA : Real.exp a = A := Real.exp_log hA0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- `y` against `t²`
  have hyt : a + 6 * (B * t ^ 2) ≤ y := by
    have h1 := Real.pow_div_factorial_le_exp t (by linarith) 3
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3, hey] at h1
    have h2 : (6 * (a + 6 * B)) * t ^ 2 ≤ t ^ 3 := by
      calc _ ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by ring
    have h4 : a ≤ a * t ^ 2 := le_mul_of_one_le_right ha0 (one_le_pow₀ ht1)
    linarith
  -- everything as an exponential
  set ω := (y * A ^ n)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  have eω : ω = Real.exp (-(t + n * a)) := by
    rw [hω, Real.exp_neg, Real.exp_add, hey, Real.exp_nat_mul, heA]
  have hωA : ω * A ^ n = 1 / y := by rw [hω]; field_simp
  have eδ : (ω ^ J / A) ^ n = Real.exp (-(n * (J * (t + n * a) + a))) := by
    have : ω ^ J / A = Real.exp (-(J * (t + n * a) + a)) := by
      rw [eω, ← Real.exp_nat_mul, ← heA, ← Real.exp_sub]; congr 1; ring
    rw [this, ← Real.exp_nat_mul]; congr 1; ring
  have hna : t + n * a ≤ (1 + a) * t := by nlinarith
  have k1 : J * (t + n * a) ≤ J * (1 + a) * t ^ 2 := by
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have a1 : (1 + a) * t ≤ (1 + a) * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    calc _ ≤ J * ((1 + a) * t ^ 2) := mul_le_mul_of_nonneg_left (hna.trans a1) hJ
      _ = _ := by ring
  have k2 : n * (J * (t + n * a) + a) ≤ (J * (1 + a) + a) * t ^ 2 := by
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have a1 : J * (t + n * a) + a ≤ (J * (1 + a) + a) * t := by
      have := mul_le_mul_of_nonneg_left hna hJ
      have : a ≤ a * t := le_mul_of_one_le_right ha0 ht1
      linarith
    calc _ ≤ t * ((J * (1 + a) + a) * t) := mul_le_mul hn a1 (by positivity) (by linarith)
      _ = _ := by ring
  have hBt : J * (t + n * a) + n * (J * (t + n * a) + a) ≤ B * t ^ 2 := by rw [hB]; linarith
  have hBt0 : 0 ≤ J * (t + n * a) := by positivity
  obtain ⟨c, hc, hBd⟩ := h n ω β hω0 (by rw [hωA, div_lt_one hy0]; exact hy) hβ0 (by
    rw [eδ, eω, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← heβ, ← Real.exp_add, ← heA]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith)
  refine ⟨c, hc, hBd.mono hc hβ0.le hωA.le ?_⟩
  rw [eδ]
  have e : 1 / √β = Real.exp (-(y / 2)) := by
    rw [Real.exp_neg, one_div, ← heβ, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 2; ring
  rw [e]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  linarith

end YangMills.TrackWC
