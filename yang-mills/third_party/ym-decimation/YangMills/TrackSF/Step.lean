import YangMills.TrackSF.Spread

/-!
# Track SF: one Migdal-Kadanoff step with the sharp constant

* `conv_gain_sharp`: convolution of class functions on `S³` gains the factor `1 - 2/(3 (κ₁ + κ₂ + 8))`.
* `convPow_sharp`: `m`-fold convolution of a weight with constant `K` has constant at most
  `K/m - (1 - 1/m)/3 · K/(K + 8 + N/3)` for `m ≤ N`. The heat kernel on `S³` gives `K/m - (1 - 1/m)/3`.
* `mkStep_sharp`: one step with scale factor `b`, for `ζ ≤ b²` (`d ≤ 4`), maps `κ` to
  `nxt b κ = κ - c0 b · κ/(κ + h0 b)`, `c0 b = (1 - 1/b²)/3`, `h0 b = 1/3 + 8/b²`. At `b = 2` the drop tends to
  `1/4` for large `κ`, which is the one-loop value.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackSF

open YangMills.TrackF YangMills.TrackBE

theorem gain_sharp {κ₁ κ₂ a s p I J : ℝ}
    (hM : 0 ≤ κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2)
    (hsp : 2 / (κ₁ + κ₂ + 8) * p ≤ I)
    (hJ : -((κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2) * p) +
      (κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2) / 3 * I ≤ J) :
    -((1 - 2 / (3 * (κ₁ + κ₂ + 8))) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂) * s ^ 2) * p ≤ J := by
  have h1 := mul_le_mul_of_nonneg_left hsp (div_nonneg hM (by norm_num : (0 : ℝ) ≤ 3))
  have e : 2 / (3 * (κ₁ + κ₂ + 8)) = 2 / (κ₁ + κ₂ + 8) / 3 := by rw [div_div]; ring
  rw [e]
  refine le_trans (le_of_eq ?_) ((add_le_add_right h1 _).trans hJ)
  ring

/-- **Convolution on `S³` with the sharp curvature gain** `2/(3 (κ₁ + κ₂ + 8))`; the proof is Track BE's with
`cramer_rao` for `spread`. -/
theorem conv_gain_sharp {g h : S2 → ℝ} {κ₁ κ₂ : ℝ} (hg : Continuous g)
    (hh : Continuous h) (hg0 : ∀ x, 0 < g x) (hh0 : ∀ x, 0 < h x) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (cg : IsClass g) (ch : IsClass h)
    (Cg : Curv torusSU2 g κ₁) (Ch : Curv torusSU2 h κ₂) (a : ℝ) :
    Curv torusSU2 (conv hS g h)
      ((1 - 2 / (3 * (κ₁ + κ₂ + 8))) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂)) := by
  have hK : 0 ≤ κ₁ + κ₂ := by linarith
  have hfac : 0 ≤ 1 - 2 / (3 * (κ₁ + κ₂ + 8)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine curv_of_torusCurv (mul_nonneg hfac (by positivity)) (continuous_conv hS hg hh)
    (conv_pos hS hg hh hg0 hh0) (isClass_conv cg ch) ?_
  intro t s
  set z := γsu2 t with hz
  have hLg : Continuous fun x => Real.log (g x) := hg.log fun x => (hg0 x).ne'
  have hLh : Continuous fun x => Real.log (h x) := hh.log fun x => (hh0 x).ne'
  set p := conv hS g h z with hp
  have hp0 : 0 < p := conv_pos hS hg hh hg0 hh0 z
  set w : S2 → ℝ := fun x => g x * h (x⁻¹ * z) with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ x, 0 < w x := fun x => mul_pos (hg0 _) (hh0 _)
  have cq := cont_qB
  have hsp := cramer_rao hK hwc hw0 (weight_curv hg0 hh0 Cg Ch z)
  have hpw : ∫ x, w x ∂hS = p := rfl
  rw [hpw] at hsp
  set D₁ : S2 → ℝ := fun x => Real.log (g (γsu2 (a * s) * x)) + Real.log (g (γsu2 (-(a * s)) * x))
    - 2 * Real.log (g x) with hD₁
  set D₂ : S2 → ℝ := fun x => Real.log (h (x⁻¹ * (γsu2 ((1 - a) * s) * z))) +
    Real.log (h (x⁻¹ * (γsu2 (-((1 - a) * s)) * z))) - 2 * Real.log (h (x⁻¹ * z)) with hD₂
  have cg' : ∀ k, Continuous fun x => Real.log (g (k * x)) := fun k => hLg.comp (by fun_prop)
  have ch' : ∀ y, Continuous fun x : S2 => Real.log (h (x⁻¹ * y)) :=
    fun y => hLh.comp (by fun_prop)
  have cD₁ : Continuous D₁ := ((cg' _).add (cg' _)).sub (continuous_const.mul hLg)
  have cD₂ : Continuous D₂ := ((ch' _).add (ch' _)).sub (continuous_const.mul (ch' _))
  have b₁ : ∀ x, -(κ₁ * (a * s) ^ 2 * (1 - qB x / 3)) ≤ D₁ x := fun x =>
    refined_group hκ₁ hg hg0 cg (torusCurv_of_curv Cg) (a * s) x
  have b₂ : ∀ x, -(κ₂ * ((1 - a) * s) ^ 2 * (1 - qB x / 3)) ≤ D₂ x := by
    intro x
    have h1 := refined_group hκ₂ hh hh0 ch (torusCurv_of_curv Ch) ((1 - a) * s) (z * x⁻¹)
    rw [hz, qB_phase, qB_inv, ← hz] at h1
    have e : ∀ y, h (x⁻¹ * y) = h (y * x⁻¹) := fun y => by
      rw [← ch x (x⁻¹ * y)]; congr 1; group
    simp only [hD₂, e, mul_assoc] at h1 ⊢
    exact h1
  have s₁ := conv_shift hS hg hh hg0 hh0 (γsu2 (a * s)) (γsu2 ((1 - a) * s)) z
  have s₂ := conv_shift hS hg hh hg0 hh0 (γsu2 (-(a * s))) (γsu2 (-((1 - a) * s))) z
  have k₁ : γsu2 (a * s) * γsu2 ((1 - a) * s) * z = γsu2 (t + s) := by
    rw [hz, ← γ_add, ← γ_add]; congr 1; ring
  have k₂ : γsu2 (-(a * s)) * γsu2 (-((1 - a) * s)) * z = γsu2 (t - s) := by
    rw [hz, ← γ_add, ← γ_add]; congr 1; ring
  rw [k₁] at s₁
  rw [k₂] at s₂
  set M := κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have lower : -(M * p) + M / 3 * ∫ x, w x * qB x ∂hS ≤ ∫ x, w x * (D₁ x + D₂ x) ∂hS := by
    rw [← hpw, ← integral_const_mul, ← integral_const_mul, ← integral_neg, ← integral_add
      (integrable_of_cont hS (by fun_prop)) (integrable_of_cont hS (by fun_prop))]
    refine integral_mono (integrable_of_cont hS (by fun_prop)) (integrable_of_cont hS (by fun_prop))
      fun x => ?_
    have h1 : -(M * (1 - qB x / 3)) ≤ D₁ x + D₂ x := by
      have := b₁ x; have := b₂ x; rw [hM]; linarith
    have := mul_le_mul_of_nonneg_left h1 (hw0 x).le
    simp only
    linarith
  have sum : (∫ x, w x * (D₁ x + D₂ x) ∂hS) / p ≤
      Real.log (conv hS g h (γsu2 (t + s))) + Real.log (conv hS g h (γsu2 (t - s)))
        - 2 * Real.log p := by
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add s₁ s₂) (le_of_eq (by ring)))
    rw [← hp, ← add_div, ← integral_add]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hD₁, hD₂, hw]
      ring
    · exact integrable_of_cont hS (hwc.mul (((cg' _).sub hLg).add ((ch' _).sub (ch' _))))
    · exact integrable_of_cont hS (hwc.mul (((cg' _).sub hLg).add ((ch' _).sub (ch' _))))
  refine le_trans ?_ sum
  rw [le_div_iff₀ hp0]
  exact gain_sharp hM0 hsp lower

/-- The constant after `m` factors, valid for `m ≤ N`. -/
def cst (K N m : ℝ) : ℝ := K / m - (m - 1) / (3 * m) * (K / (K + 8 + N / 3))

theorem cst_nonneg {K N m : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    0 ≤ cst K N m := by
  have hm0 : 0 < m := by linarith
  have hD : 0 < K + 8 + N / 3 := by positivity
  have e : cst K N m = K / m * (1 - (m - 1) / 3 / (K + 8 + N / 3)) := by
    unfold cst; field_simp
  rw [e]
  refine mul_nonneg (by positivity) ?_
  rw [sub_nonneg, div_le_one hD]; linarith

theorem cst_le {K N m : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hm : 1 ≤ m) : cst K N m ≤ K / m := by
  have h1 : 0 ≤ m - 1 := by linarith
  have h2 : 0 < m := by linarith
  have : 0 ≤ (m - 1) / (3 * m) * (K / (K + 8 + N / 3)) := by positivity
  unfold cst; linarith

theorem cst_step {K N m : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (1 - 2 / (3 * (cst K N m + K + 8))) *
      ((m / (m + 1)) ^ 2 * cst K N m + (1 - m / (m + 1)) ^ 2 * K) ≤ cst K N (m + 1) := by
  have hm0 : 0 < m := by linarith
  have hD : 0 < K + 8 + N / 3 := by positivity
  have hc0 := cst_nonneg hK hN hm hmN
  have hc1 := cst_le hK hN hm
  set S := K / (K + 8 + N / 3) with hS
  have hS0 : 0 ≤ S := by positivity
  have hKS : K = S * (K + 8 + N / 3) := by rw [hS]; field_simp
  set T := (m + 1) * K - S * m * (m - 1) / 3 with hT
  have eT : (m / (m + 1)) ^ 2 * cst K N m + (1 - m / (m + 1)) ^ 2 * K = T / (m + 1) ^ 2 := by
    unfold cst; rw [← hS, hT]; field_simp; ring
  have eR : cst K N (m + 1) = (T - 2 * S * m / 3) / (m + 1) ^ 2 := by
    unfold cst; rw [← hS, hT]; field_simp; ring
  have hT0 : S * ((m + 1) * K + 8 * m) ≤ T := by
    have h1 : (m + 1) * K = (m + 1) * (S * (K + 8 + N / 3)) := by rw [← hKS]
    have h2 : 0 ≤ S * ((m + 1) * (8 + N / 3) - 8 * m - m * (m - 1) / 3) :=
      mul_nonneg hS0 (by nlinarith)
    linarith [h1, h2]
  have hTn : 0 ≤ T := le_trans (by positivity) hT0
  have hg : 2 * m / (3 * ((m + 1) * K + 8 * m)) ≤ 2 / (3 * (cst K N m + K + 8)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : cst K N m * m ≤ K := by rwa [le_div_iff₀ hm0] at hc1
    nlinarith
  have hgT : 2 * S * m / 3 ≤ 2 / (3 * (cst K N m + K + 8)) * T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hTn)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT0 (by positivity))
    field_simp
  rw [eT, eR, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **`m`-fold convolution with the sharp curvature term** (`m = j + 1 ≤ N`). -/
theorem convPow_sharp {g : S2 → ℝ} {K : ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 < g x)
    (cg : IsClass g) (hK : 0 ≤ K) (C : Curv torusSU2 g K) {N : ℕ} (j : ℕ) (hj : j + 1 ≤ N) :
    Curv torusSU2 (convPow hS g j) (cst K N (j + 1)) := by
  induction j with
  | zero => simpa [convPow, cst] using C
  | succ j ih =>
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : (j : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : j + 1 ≤ N)
    have hc := convPow_cont_pos hS hg hg0 j
    have h := conv_gain_sharp hc.1 hg hc.2 hg0 (cst_nonneg hK hN h1 h2) hK (isClass_convPow cg j) cg
      (ih (by omega)) C (((j : ℝ) + 1) / ((j : ℝ) + 1 + 1))
    refine h.mono ?_
    push_cast
    exact cst_step hK hN h1 h2

/-- The one-loop drop of the coupling per step: `(1 - 1/b²)/3`. -/
def c0 (b : ℕ) : ℝ := (1 - 1 / (b : ℝ) ^ 2) / 3

/-- The constant of the correction. -/
def h0 (b : ℕ) : ℝ := 1 / 3 + 8 / (b : ℝ) ^ 2

theorem c0_two : c0 2 = 1 / 4 := by unfold c0; norm_num
theorem h0_two : h0 2 = 7 / 3 := by unfold h0; norm_num

theorem c0_pos {b : ℕ} (hb : 2 ≤ b) : 0 < c0 b := by
  have : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h : 1 / (b : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  unfold c0; linarith

theorem c0_lt_h0 (b : ℕ) : c0 b < h0 b ∨ b = 0 := by
  rcases Nat.eq_zero_or_pos b with h | h
  · exact Or.inr h
  · left
    have : (0 : ℝ) < b := by exact_mod_cast h
    have h1 : 0 < 1 / (b : ℝ) ^ 2 := by positivity
    have h2 : 0 < 8 / (b : ℝ) ^ 2 := by positivity
    unfold c0 h0; linarith

/-- The one-step map of the curvature constant. -/
def nxt (b : ℕ) (κ : ℝ) : ℝ := κ - c0 b * (κ / (κ + h0 b))

/-- **One SU(2) step with the sharp constant**, for `ζ ≤ b²`, that is `d ≤ 4`. -/
theorem mkStep_sharp {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 ≤ κ) (C : Curv torusSU2 f κ) {b ζ : ℕ} (hb : 2 ≤ b)
    (hζ : ζ ≤ b ^ 2) : Curv torusSU2 (mkStep hS b ζ f) (nxt b κ) := by
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hζR : (ζ : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hζ
  have hc : Continuous fun y => f y ^ ζ := by fun_prop
  have hp : ∀ x, 0 < f x ^ ζ := fun x => pow_pos (hf0 x) _
  have hcl : IsClass fun y => f y ^ ζ := fun k u => by simp only [cf k u]
  have C1 := (C.pow ζ).mono (mul_le_mul_of_nonneg_right hζR hκ)
  have h1 := convPow_sharp hc hp hcl (by positivity) C1 (N := b ^ 2) (b ^ 2 - 1) (by omega)
  have h2 := h1.div_const (convPow_cont_pos hS hc hp (b ^ 2 - 1)).2
    (pow_pos (integral_pos_of_cont hS hc hp) (b ^ 2))
  unfold mkStep
  refine h2.mono (le_of_eq ?_)
  have e : ((b ^ 2 - 1 : ℕ) : ℝ) + 1 = (b : ℝ) ^ 2 := by
    rw [Nat.cast_sub hb2]; push_cast; ring
  rw [e]
  have hh : 0 < κ + h0 b := by unfold h0; positivity
  have e2 : (b : ℝ) ^ 2 * κ + 8 + ((b ^ 2 : ℕ) : ℝ) / 3 = (b : ℝ) ^ 2 * (κ + h0 b) := by
    unfold h0; push_cast; field_simp; ring
  unfold cst nxt
  rw [e2, mul_div_mul_left _ _ (by positivity : (b : ℝ) ^ 2 ≠ 0)]
  unfold c0
  field_simp

end YangMills.TrackSF

#print axioms YangMills.TrackSF.mkStep_sharp
