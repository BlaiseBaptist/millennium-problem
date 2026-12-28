import YangMills.TrackBE.Gain

/-!
# Track BE: the one-step inequality for SU(2)

* `conv_gain`: convolution of class functions with constants `κ₁`, `κ₂` has the Euclidean constant
  times `1 - 1/(20 (2 + κ₁ + κ₂))`.
* `mkStep_curv`: for `ζ ≤ b²` (`d ≤ 4`) one Migdal–Kadanoff step maps the constant `κ` to
  `next b κ = κ - 3κ/(120 + 80 b² κ)`. For large `κ` this is `κ - 3/(80 b²)`: a constant decrease of
  the inverse coupling squared, which is asymptotic freedom.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

theorem qB_phase (s : ℝ) (x : S2) : qB (γsu2 s * x) = qB x := by
  have h1 := qA_add_qB x
  have h2 := qA_add_qB (γsu2 s * x)
  rw [qA_phase] at h2
  linarith

theorem qB_inv (x : S2) : qB x⁻¹ = qB x := by
  have h1 := qA_add_qB x
  have h2 := qA_add_qB x⁻¹
  have : qA x⁻¹ = qA x := by
    unfold qA ea
    rw [UGroup.coe_inv, star_apply]
    exact Complex.normSq_conj _
  linarith

theorem isClass_conv {g h : S2 → ℝ} (cg : IsClass g) (ch : IsClass h) : IsClass (conv hS g h) := by
  intro k z
  unfold conv
  rw [← integral_mul_left_eq_self (μ := hS) (fun x => g x * h (x⁻¹ * (k * z * k⁻¹))) k,
    ← integral_mul_right_eq_self (μ := hS) (fun x => g (k * x) * h ((k * x)⁻¹ * (k * z * k⁻¹))) k⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show k * (x * k⁻¹) = k * x * k⁻¹ by group, cg,
    show (k * x * k⁻¹)⁻¹ * (k * z * k⁻¹) = k * (x⁻¹ * z) * k⁻¹ by group, ch]

theorem γ_inv (s : ℝ) : (γsu2 s)⁻¹ = γsu2 (-s) := by
  rw [inv_eq_iff_mul_eq_one, ← γ_add, add_neg_cancel]
  have := γ_add 0 0
  rw [add_zero] at this
  exact (mul_eq_left (a := γsu2 0)).1 this.symm

/-- The integrand of the convolution has constant `κ₁ + κ₂`. -/
theorem weight_curv {g h : S2 → ℝ} {κ₁ κ₂ : ℝ} (hg0 : ∀ x, 0 < g x) (hh0 : ∀ x, 0 < h x)
    (Cg : Curv torusSU2 g κ₁) (Ch : Curv torusSU2 h κ₂) (z u : S2) (s : ℝ) (x : S2) :
    -((κ₁ + κ₂) * s ^ 2) ≤
      Real.log (g (u * γsu2 s * u⁻¹ * x) * h ((u * γsu2 s * u⁻¹ * x)⁻¹ * z)) +
      Real.log (g (u * γsu2 (-s) * u⁻¹ * x) * h ((u * γsu2 (-s) * u⁻¹ * x)⁻¹ * z)) -
      2 * Real.log (g x * h (x⁻¹ * z)) := by
  have h1 := Cg u s x
  have h2 := Ch (x⁻¹ * u) (-s) (x⁻¹ * z)
  have e : ∀ r, (u * γsu2 r * u⁻¹ * x)⁻¹ * z =
      x⁻¹ * u * γsu2 (-r) * (x⁻¹ * u)⁻¹ * (x⁻¹ * z) := fun r => by
    rw [← γ_inv]; group
  rw [Real.log_mul (hg0 _).ne' (hh0 _).ne', Real.log_mul (hg0 _).ne' (hh0 _).ne',
    Real.log_mul (hg0 _).ne' (hh0 _).ne', e, e]
  change _ ≤ Real.log (g (u * γsu2 s * u⁻¹ * x)) + Real.log (g (u * γsu2 (-s) * u⁻¹ * x)) - _ at h1
  change _ ≤ Real.log (h (x⁻¹ * u * γsu2 (-s) * (x⁻¹ * u)⁻¹ * (x⁻¹ * z))) +
    Real.log (h (x⁻¹ * u * γsu2 (- -s) * (x⁻¹ * u)⁻¹ * (x⁻¹ * z))) - _ at h2
  rw [neg_sq] at h2
  linarith

theorem gain_algebra {κ₁ κ₂ a s p I J : ℝ}
    (hM : 0 ≤ κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2)
    (hsp : 3 / (20 * (2 + (κ₁ + κ₂))) * p ≤ I)
    (hJ : -((κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2) * p) +
      (κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2) / 3 * I ≤ J) :
    -((1 - 1 / (20 * (2 + (κ₁ + κ₂)))) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂) * s ^ 2) * p ≤ J := by
  have h1 := mul_le_mul_of_nonneg_left hsp (div_nonneg hM (by norm_num : (0 : ℝ) ≤ 3))
  have e : 3 / (20 * (2 + (κ₁ + κ₂))) = 3 * (1 / (20 * (2 + (κ₁ + κ₂)))) := by ring
  rw [e] at h1
  refine le_trans (le_of_eq ?_) ((add_le_add_right h1 _).trans hJ)
  ring

/-- **Convolution on `S³` with the curvature gain.** -/
theorem conv_gain {g h : S2 → ℝ} {κ₁ κ₂ : ℝ} (hg : Continuous g)
    (hh : Continuous h) (hg0 : ∀ x, 0 < g x) (hh0 : ∀ x, 0 < h x) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (cg : IsClass g) (ch : IsClass h)
    (Cg : Curv torusSU2 g κ₁) (Ch : Curv torusSU2 h κ₂) (a : ℝ) :
    Curv torusSU2 (conv hS g h)
      ((1 - 1 / (20 * (2 + (κ₁ + κ₂)))) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂)) := by
  have hK : 0 ≤ κ₁ + κ₂ := by linarith
  have hfac : 0 ≤ 1 - 1 / (20 * (2 + (κ₁ + κ₂))) := by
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
  have hsp := spread hK hwc hw0 (weight_curv hg0 hh0 Cg Ch z)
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
  exact gain_algebra hM0 hsp lower

theorem isClass_convPow {g : S2 → ℝ} (cg : IsClass g) (j : ℕ) : IsClass (convPow hS g j) := by
  induction j with
  | zero => exact cg
  | succ j ih => exact isClass_conv ih cg

theorem isClass_mkStep {f : S2 → ℝ} (cf : IsClass f) (b ζ : ℕ) : IsClass (mkStep hS b ζ f) := by
  intro k u
  unfold mkStep
  rw [isClass_convPow (fun k u => by simp only [cf k u])]

theorem isClass_mkFlow {f : S2 → ℝ} (cf : IsClass f) (b d n : ℕ) :
    IsClass (mkFlow hS b d f n) := by
  induction n with
  | zero => exact cf
  | succ n ih => exact isClass_mkStep ih _ _

/-- The one-step map of the curvature constant. -/
def next (b : ℕ) (κ : ℝ) : ℝ := κ - 3 * κ / (120 + 80 * (b : ℝ) ^ 2 * κ)

/-- **One SU(2) step.** `κ ↦ κ - 3κ/(120 + 80 b² κ)`, for `ζ ≤ b²`, that is `d ≤ 4`. -/
theorem mkStep_curv {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 ≤ κ) (C : Curv torusSU2 f κ) {b ζ : ℕ} (hb : 2 ≤ b)
    (hζ : ζ ≤ b ^ 2) : Curv torusSU2 (mkStep hS b ζ f) (next b κ) := by
  obtain ⟨j, hj⟩ : ∃ j, b ^ 2 - 1 = j + 1 := ⟨b ^ 2 - 2, by
    have : 4 ≤ b ^ 2 := by nlinarith
    omega⟩
  have hb2 : b ^ 2 = j + 2 := by
    have : 4 ≤ b ^ 2 := by nlinarith
    omega
  have hj2 : (2 : ℝ) ≤ j := by
    have : 4 ≤ b ^ 2 := by nlinarith
    have : 2 ≤ j := by omega
    exact_mod_cast this
  have hbR : (b : ℝ) ^ 2 = j + 2 := by exact_mod_cast hb2
  have hζR : (ζ : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hζ
  have hc : Continuous fun y => f y ^ ζ := by fun_prop
  have hp : ∀ x, 0 < f x ^ ζ := fun x => pow_pos (hf0 x) _
  have hcl : IsClass fun y => f y ^ ζ := fun k u => by simp only [cf k u]
  have hκg : 0 ≤ (b : ℝ) ^ 2 * κ := by positivity
  have C1 := (C.pow ζ).mono (mul_le_mul_of_nonneg_right hζR hκ)
  have hcp := convPow_cont_pos hS hc hp j
  have h1 := conv_gain hcp.1 hc hcp.2 hp (by positivity) hκg (isClass_convPow hcl j) hcl
    (Curv.convPow hS hc hp hκg C1 j) C1 (((j : ℝ) + 1) / (j + 2))
  have h2 := h1.div_const (convPow_cont_pos hS hc hp (j + 1)).2
    (pow_pos (integral_pos_of_cont hS hc hp) (b ^ 2))
  unfold mkStep
  rw [hj]
  refine h2.mono ?_
  have e : (((j : ℝ) + 1) / (j + 2)) ^ 2 * ((b : ℝ) ^ 2 * κ / (j + 1)) +
      (1 - ((j : ℝ) + 1) / (j + 2)) ^ 2 * ((b : ℝ) ^ 2 * κ) = κ := by
    rw [hbR]; field_simp; ring
  rw [e]
  have hKle : (b : ℝ) ^ 2 * κ / (j + 1) + (b : ℝ) ^ 2 * κ ≤ 4 / 3 * ((b : ℝ) ^ 2 * κ) := by
    have : (b : ℝ) ^ 2 * κ / (j + 1) ≤ (b : ℝ) ^ 2 * κ / 3 :=
      div_le_div_of_nonneg_left hκg (by norm_num) (by linarith)
    linarith
  have h0 : 0 ≤ (b : ℝ) ^ 2 * κ / (j + 1) := by positivity
  have h3 : 1 / (20 * (2 + 4 / 3 * ((b : ℝ) ^ 2 * κ))) ≤
      1 / (20 * (2 + ((b : ℝ) ^ 2 * κ / (j + 1) + (b : ℝ) ^ 2 * κ))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : next b κ = (1 - 1 / (20 * (2 + 4 / 3 * ((b : ℝ) ^ 2 * κ)))) * κ := by
    unfold next; field_simp; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (by linarith) hκ

end YangMills.TrackBE

#print axioms YangMills.TrackBE.mkStep_curv
