import YangMills.TrackWC.Link

/-!
# Track WC, part 23: weights that are Wilson weights at weak coupling

`AW l f`: up to a constant, `f β` lies between the Wilson weights at couplings `(1 ∓ ε) l β`, the lower bound only
near `1`. The class is closed under powers (`AW.pow`) and convolution (`AW.conv`), so the decimated weights at a fixed
step stay in it with the coupling unchanged (`AW_decW`), for every scale factor `b ≥ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackD YangMills.TrackF

namespace YangMills.TrackWC

/-- The bounds at one coupling. -/
def Bd (ε δ κ c : ℝ) (f : S2 → ℝ) : Prop :=
  (∀ u, f u ≤ c * Real.exp (ε - (1 - ε) * κ * ss u)) ∧
    ∀ u, ss u ≤ δ → c * Real.exp (-ε - (1 + ε) * κ * ss u) ≤ f u

/-- Asymptotically Wilson, with coupling `l β`. -/
structure AW (l : ℝ) (f : ℝ → S2 → ℝ) : Prop where
  cont : ∀ β, Continuous (f β)
  pos : ∀ β u, 0 < f β u
  bd : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ β in atTop, ∃ c : ℝ, 0 < c ∧ Bd ε δ (l * β) c (f β)

theorem AW_wilson : AW 1 (wilsonW UGroup.su2) where
  cont β := continuous_wilsonW _ β
  pos β u := wilsonW_pos _ β u
  bd ε hε hε1 := ⟨1, one_pos, by
    filter_upwards [eventually_ge_atTop 0] with β hβ
    refine ⟨1, one_pos, fun u => ?_, fun u _ => ?_⟩ <;> rw [wilson_ss, one_mul, one_mul] <;>
      refine Real.exp_le_exp.2 ?_ <;> nlinarith [mul_nonneg hβ (ss_nonneg u), mul_nonneg hε.le (mul_nonneg hβ (ss_nonneg u))]⟩

theorem AW.mul_const {l : ℝ} {f : ℝ → S2 → ℝ} (h : AW l f) {k : ℝ → ℝ} (hk : ∀ β, 0 < k β) :
    AW l fun β u => f β u / k β where
  cont β := (h.cont β).div_const _
  pos β u := div_pos (h.pos β u) (hk β)
  bd ε hε hε1 := by
    obtain ⟨δ, hδ, h1⟩ := h.bd ε hε hε1
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h1] with β ⟨c, hc, h2, h3⟩
    refine ⟨c / k β, div_pos hc (hk β), fun u => ?_, fun u hu => ?_⟩
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h2 u) (hk β).le
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h3 u hu) (hk β).le

theorem AW.pow {l : ℝ} {f : ℝ → S2 → ℝ} (h : AW l f) (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    AW (k * l) fun β u => f β u ^ k where
  cont β := (h.cont β).pow k
  pos β u := pow_pos (h.pos β u) k
  bd ε hε hε1 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hle : ε / k ≤ ε := div_le_self hε.le hk1
    obtain ⟨δ, hδ, h1⟩ := h.bd (ε / k) (by positivity) (hle.trans_lt hε1)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h1, eventually_ge_atTop 0] with β ⟨c, hc, h2, h3⟩ hβ
    have hs : ∀ u, 0 ≤ (ε - ε / k) * (k * (l * β * ss u)) := fun u =>
      mul_nonneg (by linarith) (mul_nonneg hk0.le (mul_nonneg (mul_nonneg hl.le hβ) (ss_nonneg u)))
    refine ⟨c ^ k, by positivity, fun u => ?_, fun u hu => ?_⟩
    · refine (pow_le_pow_left₀ (h.pos β u).le (h2 u) k).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have e : (k : ℝ) * (ε / k - (1 - ε / k) * (l * β) * ss u) =
          ε - (1 - ε) * (k * l * β) * ss u - (ε - ε / k) * (k * (l * β * ss u)) := by field_simp; ring
      rw [e]; linarith [hs u]
    · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h3 u hu) k)
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have e : (k : ℝ) * (-(ε / k) - (1 + ε / k) * (l * β) * ss u) =
          -ε - (1 + ε) * (k * l * β) * ss u + (ε - ε / k) * (k * (l * β * ss u)) := by field_simp; ring
      rw [e]; linarith [hs u]

/-! ## Convolution -/

/-- Exponent of the convolution: `R - r` against `ab/(a+b) · ss`. -/
theorem exponent {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hs2 : s ≤ 1) (hr : 0 ≤ r)
    (h : r ^ 2 = (a + b) ^ 2 - 2 * (a * b) * s) :
    r ≤ a + b ∧ a * b / (a + b) * s ≤ a + b - r ∧ a + b - r ≤ (1 + s) * (a * b / (a + b) * s) := by
  have hR : 0 < a + b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have h1 : r ≤ a + b := by
    refine (sq_le_sq₀ hr hR.le).1 ?_
    rw [h]; nlinarith [mul_nonneg hab.le hs]
  set q := a * b / (a + b) with hq
  have hq0 : 0 < q := by positivity
  have e1 : q * (a + b) = a * b := by rw [hq]; field_simp
  have e2 : (a + b - r) * (a + b + r) = 2 * (q * (a + b)) * s := by rw [e1]; linear_combination -h
  have h2 : q * s ≤ a + b - r := by
    by_contra hc
    have hc := not_le.1 hc
    have : (a + b - r) * (a + b + r) < q * s * (2 * (a + b)) := by
      have h3 : (a + b - r) * (a + b + r) ≤ (a + b - r) * (2 * (a + b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact h3.trans_lt (mul_lt_mul_of_pos_right hc (by linarith))
    rw [e2] at this; nlinarith
  refine ⟨h1, h2, ?_⟩
  -- `r ≥ (1 - s / 2) R`
  have h4 : (1 - s / 2) * (a + b) ≤ r := by
    refine (sq_le_sq₀ (mul_nonneg (by linarith) hR.le) hr).1 ?_
    rw [h]
    have h5 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    nlinarith [mul_le_mul_of_nonneg_right h5 hs, mul_nonneg hs (sq_nonneg (a + b)), mul_nonneg hs hs,
      mul_nonneg (mul_nonneg hs (sub_nonneg.2 hs2)) (sq_nonneg (a + b))]
  by_contra hc
  have hc := not_le.1 hc
  have h6 : (1 + s) * (q * s) * ((2 - s / 2) * (a + b)) ≤ (a + b - r) * (a + b + r) := by
    refine mul_le_mul hc.le (by linarith) (mul_nonneg (by linarith) hR.le) (by linarith)
  have h7 : (1 + s) * (q * s) * ((2 - s / 2) * (a + b)) = 2 * (q * (a + b)) * s + q * (a + b) * s * (s * (3 - s) / 2) := by
    ring
  rw [h7, e2] at h6
  have h8 : 0 ≤ q * (a + b) * s * (s * (3 - s) / 2) := by
    have : 0 ≤ s * (3 - s) / 2 := by nlinarith
    positivity
  rcases eq_or_lt_of_le hs with h0 | h0
  · rw [← h0] at hc h
    have : r = a + b := by
      have : r ^ 2 = (a + b) ^ 2 := by rw [h]; ring
      exact (sq_eq_sq₀ hr hR.le).1 this
    rw [this] at hc; simp at hc
  · have : 0 < q * (a + b) * s * (s * (3 - s) / 2) := by
      have : 0 < s * (3 - s) / 2 := by nlinarith
      positivity
    linarith

theorem conv_upper {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ R₀ : ℝ, ∀ a b : ℝ, 0 < a → 0 < b → R₀ ≤ a + b → ∀ z : S2,
    Iw a b z ≤ Real.exp (ε - (1 - ε) * (a * b / (a + b)) * ss z) * jr (a + b) := by
  obtain ⟨R₀, h⟩ := eventually_atTop.1 (jr_grow hε)
  refine ⟨R₀, fun a b ha hb hR z => ?_⟩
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
        mul_le_mul_of_nonneg_left (h _ hR r hr hrR) (Real.exp_pos _).le
    _ = Real.exp (ε - (1 - ε) * (a + b - r)) * jr (a + b) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) jr_pos.le
        have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1 - ε)
        linarith

theorem conv_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : S2} (hz : ss z ≤ 1) :
    Real.exp (-((1 + ss z) * (a * b / (a + b) * ss z))) * jr (a + b) ≤ Iw a b z := by
  obtain ⟨r, hr, h2, h3⟩ := conv_wilson ha hb z
  obtain ⟨h4, _, h5⟩ := exponent ha hb (ss_nonneg z) hz hr h2
  rw [h3]
  exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h5)) (jr_anti h4) jr_pos.le (Real.exp_pos _).le

theorem cont_conv_int (a b : ℝ) (z : S2) : Continuous fun x : S2 => Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) :=
  Real.continuous_exp.comp ((continuous_const.mul continuous_ss).neg.sub
    (continuous_const.mul (continuous_ss.comp (continuous_inv.mul continuous_const))))

/-- The part of the convolution with one factor away from `1`. -/
theorem conv_tail {a b δ : ℝ} (z : S2) {A : ℝ} (hA : A ≤ a) (hB : A ≤ b) (hA0 : 0 ≤ A) :
    Iw a b z - Real.exp (-(A * δ / 2)) ≤
      ∫ x, (if ss x ≤ δ ∧ ss (x⁻¹ * z) ≤ δ then Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) else 0) ∂sig := by
  have hS : MeasurableSet {x : S2 | ss x ≤ δ ∧ ss (x⁻¹ * z) ≤ δ} :=
    ((isClosed_le continuous_ss continuous_const).inter (isClosed_le (continuous_ss.comp
      (continuous_inv.mul continuous_const)) continuous_const)).measurableSet
  have hint := int_ss (cont_conv_int a b z)
  have hi2 : Integrable (fun x : S2 => if ss x ≤ δ ∧ ss (x⁻¹ * z) ≤ δ then
      Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) else 0) sig := by
    have := hint.indicator hS
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq]
  have hc : ∫ _x : S2, Real.exp (-(A * δ / 2)) ∂sig = Real.exp (-(A * δ / 2)) := by simp
  rw [← hc, Iw, ← integral_sub hint (integrable_const _)]
  refine integral_mono (hint.sub (integrable_const _)) hi2 fun x => ?_
  have h1 := ss_nonneg x
  have h2 := ss_nonneg (x⁻¹ * z)
  dsimp only
  split_ifs with h
  · linarith [Real.exp_pos (-(A * δ / 2))]
  · rw [sub_nonpos]
    refine Real.exp_le_exp.2 ?_
    rw [not_and_or, not_le, not_le] at h
    have h3 := mul_le_mul_of_nonneg_right hA h1
    have h4 := mul_le_mul_of_nonneg_right hB h2
    rcases h with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h.le hA0, mul_nonneg hA0 h2, mul_nonneg hA0 h1]
    · nlinarith [mul_le_mul_of_nonneg_left h.le hA0, mul_nonneg hA0 h2, mul_nonneg hA0 h1]

theorem cont_cv {φ ψ : S2 → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (z : S2) :
    Continuous fun x : S2 => φ x * ψ (x⁻¹ * z) := hφ.mul (hψ.comp (continuous_inv.mul continuous_const))

theorem upper_core {φ ψ : S2 → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (hψ0 : ∀ u, 0 < ψ u)
    {a b c c' ζ : ℝ} (hc : 0 < c) (u1 : ∀ u, φ u ≤ c * Real.exp (ζ - a * ss u))
    (u2 : ∀ u, ψ u ≤ c' * Real.exp (ζ - b * ss u)) (z : S2) :
    TrackF.conv sig φ ψ z ≤ c * c' * Real.exp (2 * ζ) * Iw a b z := by
  unfold TrackF.conv Iw
  rw [← integral_const_mul]
  refine integral_mono (int_ss (cont_cv hφ hψ z)) ((int_ss (cont_conv_int a b z)).const_mul _) fun x => ?_
  refine (mul_le_mul (u1 x) (u2 (x⁻¹ * z)) (hψ0 _).le (by positivity)).trans (le_of_eq ?_)
  have e : Real.exp (2 * ζ) * Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) =
      Real.exp (ζ - a * ss x) * Real.exp (ζ - b * ss (x⁻¹ * z)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_assoc (c * c'), e]; ring

theorem lower_core {φ ψ : S2 → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (hφ0 : ∀ u, 0 < φ u)
    (hψ0 : ∀ u, 0 < ψ u) {a b c c' ζ δ A : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (l1 : ∀ u, ss u ≤ δ → c * Real.exp (-ζ - a * ss u) ≤ φ u)
    (l2 : ∀ u, ss u ≤ δ → c' * Real.exp (-ζ - b * ss u) ≤ ψ u) (z : S2) (hA : A ≤ a) (hB : A ≤ b) (hA0 : 0 ≤ A) :
    c * c' * Real.exp (-(2 * ζ)) * (Iw a b z - Real.exp (-(A * δ / 2))) ≤ TrackF.conv sig φ ψ z := by
  refine (mul_le_mul_of_nonneg_left (conv_tail (δ := δ) z hA hB hA0) (by positivity)).trans ?_
  unfold TrackF.conv
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (int_ss (cont_cv hφ hψ z))
    (Eventually.of_forall fun x => ?_)
  · dsimp only [Pi.zero_apply]; split_ifs
    · positivity
    · simp
  · dsimp only
    split_ifs with hx
    · refine le_trans (le_of_eq ?_) (mul_le_mul (l1 x hx.1) (l2 (x⁻¹ * z) hx.2) (by positivity) (hφ0 _).le)
      have e : Real.exp (-(2 * ζ)) * Real.exp (-(a * ss x) - b * ss (x⁻¹ * z)) =
          Real.exp (-ζ - a * ss x) * Real.exp (-ζ - b * ss (x⁻¹ * z)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc (c * c'), e]; ring
    · rw [mul_zero]; exact mul_nonneg (hφ0 _).le (hψ0 _).le

theorem q_scale {l m β t : ℝ} (hl : 0 < l) (hm : 0 < m) (hβ : 0 < β) (ht : 0 < t) :
    t * (l * β) * (t * (m * β)) / (t * (l * β) + t * (m * β)) = t * (l * m / (l + m) * β) := by
  have : 0 < l + m := by linarith
  have h2 : t * (l * β) + t * (m * β) = t * β * (l + m) := by ring
  rw [h2]; field_simp

/-- Upper bound with the couplings scaled by `1 - ζ`. -/
theorem Iw_upper {l m η : ℝ} (hl : 0 < l) (hm : 0 < m) (hη : 0 < η) (hη1 : η < 1) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ κ → ∀ᶠ β : ℝ in atTop, ∀ z : S2, Iw ((1 - ζ) * (l * β)) ((1 - ζ) * (m * β)) z ≤
      Real.exp (2 * η - (1 - η) * (1 - ζ) * (l * m / (l + m) * β * ss z)) * jr ((l + m) * β) := by
  obtain ⟨κ, hκ, hκ2, hslow⟩ := jr_slow hη
  obtain ⟨R₀, hup⟩ := conv_upper hη hη1
  have hR : 0 < l + m := by linarith
  refine ⟨κ, hκ, hκ2, fun ζ hζ hζκ => ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 * R₀ / (l + m)) (8 / (l + m))), eventually_gt_atTop 0] with β hβ hβ0 z
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  rw [div_le_iff₀ hR] at hβ1 hβ2
  have h1ζ : 0 < 1 - ζ := by linarith
  have hab : (1 - ζ) * (l * β) + (1 - ζ) * (m * β) = (1 - ζ) * ((l + m) * β) := by ring
  have h4 := hup ((1 - ζ) * (l * β)) ((1 - ζ) * (m * β)) (by positivity) (by positivity) (by rw [hab]; nlinarith) z
  rw [q_scale hl hm hβ0 h1ζ, hab] at h4
  have h5 := hslow ((l + m) * β) (1 - ζ) (by linarith) (by linarith) (by linarith)
  refine (h4.trans (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Lower bound with the couplings scaled by `1 + ζ`, minus the tail. -/
theorem Iw_lower {l m η : ℝ} (hl : 0 < l) (hm : 0 < m) (hη : 0 < η) (hη1 : η < 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ κ → ζ ≤ η → ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, ∀ z : S2,
      ss z ≤ min (δ / 16) η →
      Real.exp (-(2 * η) - (1 + 3 * η) * (l * m / (l + m) * β * ss z)) * jr ((l + m) * β) ≤
        Iw ((1 + ζ) * (l * β)) ((1 + ζ) * (m * β)) z - Real.exp (-(min l m * β * δ / 2)) := by
  obtain ⟨κ, hκ, hκ2, hslow⟩ := jr_slow hη
  have hR : 0 < l + m := by linarith
  set A := min l m with hA
  have hA0 : 0 < A := lt_min hl hm
  set q := l * m / (l + m) with hq
  have hq0 : 0 < q := by positivity
  have hqA : q ≤ A := by
    refine le_min ?_ ?_ <;> rw [hq, div_le_iff₀ hR] <;> nlinarith [mul_pos hl hm]
  have h1e : 0 < 1 - Real.exp (-η) := by rw [sub_pos]; exact Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨κ / 2, by positivity, by linarith, fun ζ hζ hζκ hζη δ hδ => ?_⟩
  have herr := (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * (l + m))).eventually
    (jr_exp (c := A * δ / 4 / (2 * (l + m))) (by positivity) h1e)
  filter_upwards [eventually_ge_atTop (4 / (l + m)), eventually_gt_atTop 0, herr] with β hβ hβ0 herr z hz
  rw [div_le_iff₀ hR] at hβ
  have hz1 : ss z ≤ δ / 16 := hz.trans (min_le_left _ _)
  have hz2 : ss z ≤ η := hz.trans (min_le_right _ _)
  have hsz := ss_nonneg z
  have hs := mul_nonneg (mul_nonneg hq0.le hβ0.le) hsz
  have h1ζ : 0 < 1 + ζ := by linarith
  have hab : (1 + ζ) * (l * β) + (1 + ζ) * (m * β) = (1 + ζ) * ((l + m) * β) := by ring
  have h4 := conv_lower (a := (1 + ζ) * (l * β)) (b := (1 + ζ) * (m * β)) (by positivity) (by positivity)
    (z := z) (by linarith)
  rw [q_scale hl hm hβ0 h1ζ, hab] at h4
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
    have h6 := hslow ((1 + ζ) * ((l + m) * β)) (1 / (1 + ζ)) (by nlinarith) (by
      rw [le_div_iff₀ h1ζ]; nlinarith [mul_pos hκ hζ]) (by rw [div_le_one h1ζ]; linarith)
    have e : 1 / (1 + ζ) * ((1 + ζ) * ((l + m) * β)) = (l + m) * β := by field_simp
    rw [e] at h6
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h6
  have h6 : Real.exp (-(A * β * δ / 2)) ≤ (1 - Real.exp (-η)) * (Real.exp (-X) * J) := by
    have h7 : jr (2 * (l + m) * β) ≤ J := jr_anti (by nlinarith [mul_pos hR hβ0])
    have h8 : Real.exp (-(A * β * δ / 4)) ≤ (1 - Real.exp (-η)) * J := by
      refine le_trans (le_of_eq ?_) (herr.trans (mul_le_mul_of_nonneg_left h7 h1e.le))
      congr 1; simp only [id]; field_simp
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

/-- **Closed under convolution.** -/
theorem AW.conv {l m : ℝ} {f g : ℝ → S2 → ℝ} (hl : 0 < l) (hm : 0 < m) (hf : AW l f) (hg : AW m g) :
    AW (l * m / (l + m)) fun β => TrackF.conv sig (f β) (g β) where
  cont β := continuous_conv sig (hf.cont β) (hg.cont β)
  pos β := conv_pos sig (hf.cont β) (hg.cont β) (hf.pos β) (hg.pos β)
  bd ε hε hε1 := by
    have hlm : 0 < l + m := by linarith
    set η := ε / 8 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := by linarith
    obtain ⟨κ, hκ, hκ2, hU⟩ := Iw_upper hl hm hη0 hη1
    obtain ⟨κ', hκ', hκ'1, hL⟩ := Iw_lower hl hm hη0 hη1
    set ζ := min η (min κ κ') with hζ
    have hζ0 : 0 < ζ := lt_min hη0 (lt_min hκ hκ')
    have hζη : ζ ≤ η := min_le_left _ _
    have hζκ : ζ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
    have hζκ' : ζ ≤ κ' := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨δ₁, hδ₁, h1⟩ := hf.bd ζ hζ0 (by linarith)
    obtain ⟨δ₂, hδ₂, h2⟩ := hg.bd ζ hζ0 (by linarith)
    have hq0 : 0 < l * m / (l + m) := by positivity
    have hδ0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    refine ⟨min (min δ₁ δ₂ / 16) η, lt_min (by positivity) hη0, ?_⟩
    filter_upwards [h1, h2, hU ζ hζ0 hζκ, hL ζ hζ0 hζκ' hζη _ hδ0, eventually_gt_atTop 0] with
      β ⟨c, hc, u1, l1⟩ ⟨c', hc', u2, l2⟩ hU hL hβ
    have hj := jr_pos (r := (l + m) * β)
    refine ⟨c * c' * jr ((l + m) * β), by positivity, fun z => ?_, fun z hz => ?_⟩
    · have hs := mul_nonneg (mul_nonneg hq0.le hβ.le) (ss_nonneg z)
      refine (upper_core (hf.cont β) (hg.cont β) (hg.pos β) hc u1 u2 z).trans
        ((mul_le_mul_of_nonneg_left (hU z) (by positivity)).trans ?_)
      rw [show ∀ x y : ℝ, c * c' * Real.exp (2 * ζ) * (Real.exp x * y) = c * c' * y * (Real.exp (2 * ζ) * Real.exp x) from
        fun _ _ => by ring, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h6 : 1 - ε ≤ (1 - η) * (1 - ζ) := by nlinarith [mul_nonneg hη0.le hζ0.le]
      have h7 := mul_le_mul_of_nonneg_right h6 hs
      linarith
    · have hs := mul_nonneg (mul_nonneg hq0.le hβ.le) (ss_nonneg z)
      have hAβ : ∀ x, min l m ≤ x → 0 < x → min l m * β ≤ (1 + ζ) * (x * β) := fun x hx hx0 => by
        have h3 := mul_le_mul_of_nonneg_right hx hβ.le
        have h4 := mul_nonneg hζ0.le (mul_pos hx0 hβ).le
        linarith
      have hA0 : 0 < min l m := lt_min hl hm
      refine le_trans ?_ (lower_core (hf.cont β) (hg.cont β) (hf.pos β) (hg.pos β) hc hc'
        (fun u hu => l1 u (hu.trans (min_le_left _ _))) (fun u hu => l2 u (hu.trans (min_le_right _ _))) z
        (hAβ l (min_le_left _ _) hl) (hAβ m (min_le_right _ _) hm) (by positivity))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hL z hz) (by positivity))
      rw [show ∀ x y : ℝ, c * c' * Real.exp (-(2 * ζ)) * (Real.exp x * y) =
        c * c' * y * (Real.exp (-(2 * ζ)) * Real.exp x) from fun _ _ => by ring, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h7 := mul_le_mul_of_nonneg_right (by linarith : 1 + 3 * η ≤ 1 + ε) hs
      linarith

/-- Convolution powers. -/
theorem AW.convPow {l : ℝ} {f : ℝ → S2 → ℝ} (hl : 0 < l) (hf : AW l f) (j : ℕ) :
    AW (l / (j + 1)) fun β => TrackF.convPow sig (f β) j := by
  induction j with
  | zero => simpa [TrackF.convPow] using hf
  | succ j ih =>
    have hj : (0 : ℝ) < j + 1 := by positivity
    have h := ih.conv (by positivity) hl hf
    have e : l / (j + 1) * l / (l / (j + 1) + l) = l / ((j + 1 : ℕ) + 1) := by push_cast; field_simp; ring
    rw [e] at h
    exact h

/-- **One decimation step.** The coupling does not change. -/
theorem AW.step {f : ℝ → S2 → ℝ} (hf : AW 1 f) {b : ℕ} (hb : 2 ≤ b) :
    AW 1 fun β => mkStep sig b (b ^ (4 - 2)) (f β) := by
  have hb2 : 1 ≤ b ^ (4 - 2) := Nat.one_le_pow _ _ (by omega)
  have h1 := hf.pow one_pos hb2
  have hp : (0 : ℝ) < ((b ^ (4 - 2) : ℕ) : ℝ) * 1 := by rw [mul_one]; exact_mod_cast hb2
  have h2 := h1.convPow hp (b ^ 2 - 1)
  have e : ((b ^ (4 - 2) : ℕ) : ℝ) * 1 / (((b ^ 2 - 1 : ℕ) : ℝ) + 1) = 1 := by
    have : ((b ^ 2 - 1 : ℕ) : ℝ) + 1 = ((b ^ 2 : ℕ) : ℝ) := by
      have h3 : b ^ 2 - 1 + 1 = b ^ 2 := Nat.sub_add_cancel hb2
      exact_mod_cast h3
    rw [this, mul_one]
    exact div_self (by exact_mod_cast (by positivity : b ^ 2 ≠ 0))
  rw [e] at h2
  exact h2.mul_const (k := fun β => (∫ y, f β y ^ (b ^ (4 - 2)) ∂sig) ^ (b ^ 2)) fun β =>
    pow_pos (integral_pos_of_cont sig ((hf.cont β).pow _) fun x => pow_pos (hf.pos β x) _) _

/-- **The decimated weights at a fixed step.** -/
theorem AW_decW {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : AW 1 fun β => decW UGroup.su2 b β n := by
  induction n with
  | zero => exact AW_wilson
  | succ n ih => exact ih.step hb

end YangMills.TrackWC
