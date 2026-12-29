import YangMills.TrackWC.WeightsQ

/-!
# Track VW, part 8: the decimated weights for `n ≤ c log β` steps

In Track WC one step multiplies the radius `δ` of the lower bound by `ε^J / A`. The convolution estimate only needs the new radius to be
at most `min (δ/16) (ε/8)`. So if `δ ≤ ε`, one step costs a constant factor `1/A` (`step_w`), and after `n ≤ c log β` steps the weight is
still Wilson up to a relative error `β^(-1/48)` (`weights_w`), at the same coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackD YangMills.TrackF YangMills.TrackWC

namespace YangMills.TrackVW

/-- **Convolution**, radius up to a constant. -/
theorem conv_w {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (ε δ β c c' : ℝ) (f g : S2 → ℝ),
    Continuous f → Continuous g → (∀ u, 0 < f u) → (∀ u, 0 < g u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ ε → 0 < β →
      0 < c → 0 < c' → A ≤ (ε * δ) ^ 6 * β → Bd (ε / A) δ (l * β) c f → Bd (ε / A) δ (m * β) c' g →
        ∃ c'' : ℝ, 0 < c'' ∧ Bd ε (δ / A) (l * m / (l + m) * β) c'' (TrackF.conv sig f g) := by
  obtain ⟨A₁, hA₁, hU⟩ := Iw_upper_q hl hm
  obtain ⟨A₂, hA₂, hL⟩ := Iw_lower_q hl hm
  have hlm : 0 < l + m := by linarith
  refine ⟨8 ^ 6 * (A₁ + A₂), by linarith, fun ε δ β c c' f g hf hg hf0 hg0 hε hε1 hδ hδε hβ hc hc' hA h1 h2 => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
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
      have h16 : 16 ≤ A := by linarith
      have h3 : δ / A ≤ δ / 16 := div_le_div_of_nonneg_left hδ.le (by norm_num) h16
      refine hz.trans (le_min h3 (h3.trans ?_))
      rw [hη]; linarith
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

/-- **Convolution powers.** -/
theorem convPow_w {l : ℝ} (hl : 0 < l) (j : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (ε δ β c : ℝ) (f : S2 → ℝ),
    Continuous f → (∀ u, 0 < f u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ ε / A → 0 < β → 0 < c →
      A ≤ (ε * δ) ^ 6 * β → Bd (ε / A) δ (l * β) c f →
        ∃ c' : ℝ, 0 < c' ∧ Bd ε (δ / A) (l / (j + 1) * β) c' (TrackF.convPow sig f j) := by
  induction j with
  | zero =>
    refine ⟨1, le_rfl, fun ε δ β c f _ _ _ _ _ _ _ hc _ h => ⟨c, hc, ?_⟩⟩
    simpa [TrackF.convPow] using h
  | succ j ih =>
    obtain ⟨A₁, hA₁, h1⟩ := ih
    have hj : (0 : ℝ) < j + 1 := by positivity
    obtain ⟨B, hB, h2⟩ := conv_w (l := l / (j + 1)) (m := l) (by positivity) hl
    have hP : 1 ≤ A₁ * B := one_le_mul_of_one_le_of_one_le hA₁ hB
    have hB0 : 0 < B := by linarith
    have hA0 : 0 < A₁ := by linarith
    have hP6 : A₁ * B ≤ (A₁ * B) ^ 6 := le_self_pow₀ hP (by norm_num)
    have hBP : B ≤ A₁ * B := le_mul_of_one_le_left hB0.le hA₁
    have hA60 : 0 < (A₁ * B) ^ 6 := by positivity
    refine ⟨(A₁ * B) ^ 6, one_le_pow₀ hP, fun ε δ β c f hf hf0 hε hε1 hδ hδε hβ hc hA h => ?_⟩
    have hl' : 0 ≤ l * β := by positivity
    have hεB : 0 < ε / B := by positivity
    have hεB1 : ε / B < 1 := (div_le_self hε.le hB).trans_lt hε1
    have hP' : ε / (A₁ * B) ^ 6 ≤ ε / (A₁ * B) := div_le_div_of_nonneg_left hε.le (by positivity) hP6
    have hPe : ε / (A₁ * B) = ε / B / A₁ := by rw [div_div, mul_comm]
    -- the first factor
    obtain ⟨c₁, hc₁, b1⟩ := h1 (ε / B) δ β c f hf hf0 hεB hεB1 hδ (hδε.trans (hP'.trans hPe.le)) hβ hc (by
      have e : (ε / B * δ) ^ 6 * β = (ε * δ) ^ 6 * β / B ^ 6 := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hA
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA₁ (by norm_num)) (by positivity))
      (h.mono hc hl' (hP'.trans hPe.le) le_rfl)
    -- the second factor
    have hδ₁δ : δ / A₁ ≤ δ := div_le_self hδ.le hA₁
    have hδ1ε : δ / A₁ ≤ ε := hδ₁δ.trans (hδε.trans (div_le_self hε.le (one_le_pow₀ hP)))
    have b2 : Bd (ε / B) (δ / A₁) (l * β) c f := h.mono hc hl'
      (div_le_div_of_nonneg_left hε.le hB0 (hBP.trans hP6)) hδ₁δ
    obtain ⟨g1, g2⟩ := cont_convPow hf hf0 j
    obtain ⟨c₂, hc₂, b3⟩ := h2 ε (δ / A₁) β c₁ c _ f g1 hf g2 hf0 hε hε1 (by positivity) hδ1ε hβ hc₁ hc (by
      have e : (ε * (δ / A₁)) ^ 6 * β = (ε * δ) ^ 6 * β / A₁ ^ 6 := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hA
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hB (by norm_num)) (by positivity)) b1 b2
    have e : l / (j + 1) * l / (l / (j + 1) + l) = l / ((j + 1 : ℕ) + 1) := by push_cast; field_simp; ring
    rw [e] at b3
    refine ⟨c₂, hc₂, b3.mono hc₂ (by positivity) le_rfl ?_⟩
    rw [div_div]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) hP6

/-- **One decimation step.** -/
theorem step_w {b : ℕ} (hb : 2 ≤ b) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (ε δ β c : ℝ) (f : S2 → ℝ),
    Continuous f → (∀ u, 0 < f u) → 0 < ε → ε < 1 → 0 < δ → δ ≤ ε / A → 0 < β → 0 < c → A ≤ (ε * δ) ^ 6 * β →
      Bd (ε / A) δ β c f → ∃ c' : ℝ, 0 < c' ∧ Bd ε (δ / A) β c' (mkStep sig b (b ^ (4 - 2)) f) := by
  have hb2 : 1 ≤ b ^ (4 - 2) := Nat.one_le_pow _ _ (by omega)
  have hk1 : (1 : ℝ) ≤ ((b ^ (4 - 2) : ℕ) : ℝ) := by exact_mod_cast hb2
  set k := b ^ (4 - 2) with hk
  obtain ⟨A, hA, h1⟩ := convPow_w (l := (k : ℝ)) (by linarith) (b ^ 2 - 1)
  have hJ : b ^ 2 - 1 + 1 = b ^ 2 := Nat.sub_add_cancel hb2
  have hA0 : 0 < A := by linarith
  have hAk : A ≤ A * k := le_mul_of_one_le_right hA0.le hk1
  refine ⟨A * k, one_le_mul_of_one_le_of_one_le hA hk1,
    fun ε δ β c f hf hf0 hε hε1 hδ hδε hβ hc hc2 h => ?_⟩
  have h2 : Bd (ε / A) δ (k * β) (c ^ k) fun u => f u ^ k := by
    refine Bd.pow hb2 (by positivity) hβ.le hc hf0 ?_
    rwa [div_div]
  obtain ⟨c', hc', h3⟩ := h1 ε δ β (c ^ k) (fun u => f u ^ k) (hf.pow k) (fun u => pow_pos (hf0 u) k) hε hε1 hδ
    (hδε.trans (div_le_div_of_nonneg_left hε.le hA0 hAk)) hβ (by positivity) (hAk.trans hc2) h2
  have e : (k : ℝ) / (((b ^ 2 - 1 : ℕ) : ℝ) + 1) * β = β := by
    have : ((b ^ 2 - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have h3 : b ^ 2 - 1 + 1 = b ^ 2 := hJ
      exact_mod_cast h3
    rw [this, div_self (by linarith), one_mul]
  rw [e] at h3
  have hI : 0 < (∫ y, f y ^ k ∂sig) ^ (b ^ 2) :=
    pow_pos (integral_pos_of_cont sig (hf.pow _) fun x => pow_pos (hf0 x) _) _
  set I := (∫ y, f y ^ k ∂sig) ^ (b ^ 2)
  have h4 := h3.mono (ε' := ε) (δ' := δ / (A * k)) hc' hβ.le le_rfl (div_le_div_of_nonneg_left hδ.le hA0 hAk)
  refine ⟨c' / I, by positivity, fun u => ?_, fun u hu => ?_⟩
  · unfold mkStep
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h4.1 u) hI.le
  · unfold mkStep
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h4.2 u hu) hI.le

/-- **`n` steps.** The error grows and the radius shrinks by a constant factor per step. -/
theorem iter_w {b : ℕ} (hb : 2 ≤ b) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (ω β : ℝ), 0 < ω → ω * A ^ n < 1 → 0 < β →
    A ≤ ω ^ 12 * β → ∃ c : ℝ, 0 < c ∧ Bd (ω * A ^ n) (ω / A ^ n) β c (decW UGroup.su2 b β n) := by
  obtain ⟨A, hA, h⟩ := step_w hb
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA, fun n => ?_⟩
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
    obtain ⟨c, hc, hB⟩ := ih ω β hω (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hAn1 hω.le) h1) hβ h2
    have e : ω * A ^ (n + 1) / A = ω * A ^ n := by rw [pow_succ]; field_simp
    obtain ⟨g1, g2⟩ := decW_cont hb β n
    obtain ⟨c', hc', hB'⟩ := h (ω * A ^ (n + 1)) (ω / A ^ n) β c _ g1 g2 (by positivity) h1 (by positivity)
      (by rw [e]; exact (div_le_self hω.le hAn).trans (le_mul_of_one_le_right hω.le hAn)) hβ hc (by
        have e2 : (ω * A ^ (n + 1) * (ω / A ^ n)) ^ 6 = ω ^ 12 * A ^ 6 := by
          rw [show ω * A ^ (n + 1) * (ω / A ^ n) = ω ^ 2 * A by rw [pow_succ]; field_simp]; ring
        rw [e2]
        have : ω ^ 12 * β ≤ ω ^ 12 * A ^ 6 * β :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)) hβ.le
        exact h2.trans this) (by rw [e]; exact hB)
    refine ⟨c', hc', ?_⟩
    rw [pow_succ A n, ← div_div]
    rwa [pow_succ] at hB'

/-- **The decimated weights up to `c log β` steps**, at the same coupling. -/
theorem weights_w {b : ℕ} (hb : 2 ≤ b) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ c₀ * Real.log β →
    ∃ c : ℝ, 0 < c ∧ Bd (β ^ (-(1 / 48) : ℝ)) (1 / √β) β c (decW UGroup.su2 b β n) := by
  obtain ⟨A, hA, h⟩ := iter_w hb
  have hA0 : 0 < A := by linarith
  have ha0 : 0 ≤ Real.log A := Real.log_nonneg hA
  refine ⟨1 / (48 * (Real.log A + 1)), by positivity, ?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop A, eventually_gt_atTop 1] with β h2 hβ n hn
  have hβ0 : 0 < β := by linarith
  have hy : 0 < Real.log β := Real.log_pos hβ
  have hAn : A ^ n ≤ β ^ (1 / 48 : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hβ0]
    calc n * Real.log A ≤ 1 / (48 * (Real.log A + 1)) * Real.log β * (Real.log A + 1) := by gcongr; linarith
      _ = _ := by field_simp
  have hAn1 : 1 ≤ A ^ n := one_le_pow₀ hA
  have hω : 0 < β ^ (-(1 / 24) : ℝ) := by positivity
  have hle : β ^ (-(1 / 24) : ℝ) * A ^ n ≤ β ^ (-(1 / 48) : ℝ) := by
    calc _ ≤ β ^ (-(1 / 24) : ℝ) * β ^ (1 / 48 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hβ0]; norm_num
  obtain ⟨c, hc, hB⟩ := h n (β ^ (-(1 / 24) : ℝ)) β hω
    (hle.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hβ (by norm_num))) hβ0 (by
      have : (β ^ (-(1 / 24) : ℝ)) ^ 12 * β = β ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
        nth_rewrite 2 [← Real.rpow_one β]
        rw [← Real.rpow_add hβ0]; norm_num
      rw [this]; exact h2)
  refine ⟨c, hc, hB.mono hc hβ0.le hle ?_⟩
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hβ0.le, le_div_iff₀ (by positivity)]
  calc _ ≤ β ^ (-(1 / 2) : ℝ) * β ^ (1 / 48 : ℝ) := by gcongr
    _ = β ^ (-(1 / 2) + 1 / 48 : ℝ) := (Real.rpow_add hβ0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ.le (by norm_num)

end YangMills.TrackVW
