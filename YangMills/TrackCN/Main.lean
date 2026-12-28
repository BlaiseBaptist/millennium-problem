import YangMills.TrackCN.Square
import YangMills.TrackCN.Fix
import YangMills.TrackES.Main

/-!
# Track CN, part 4: the strong-coupling end of the step up to width `1/14`

* `class_bound`: SU(2) class weight with nonnegative coefficients and width at most `κ < 1/13`: explicit bound on the defect.
* `defect_14`: width at most `1/14`: defect at most `10⁻³` on every box `L ≥ 1024`. (Track ES: `1/50`.)
* `defect_small_13`: for every `κ < 1/13` and `δ > 0` one box size serves all such weights.
* `su2ScalingSeed_of_tunedStepAbove_14`: Track ES's reduction with `w ≤ 1/14`. `TunedStepAbove` is OPEN.

Strong coupling only. Nothing here concerns the crossover or weak coupling.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackF YangMills.TrackME YangMills.TrackTD YangMills.TrackES YangMills.TrackC
open Dob.Wilson Dob.Geom Dob.Seed

namespace YangMills.TrackCN

/-- The inverse temperature that belongs to the width `κ`. -/
def bet (κ : ℝ) : ℝ := -Real.log (1 - 2 * κ) / 2

theorem bet_pos {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 2) : 0 < bet κ := by
  have := Real.log_neg (show 0 < 1 - 2 * κ by linarith) (by linarith)
  unfold bet; linarith

theorem tanh_bet {κ : ℝ} (h1 : κ < 1 / 2) : Real.tanh (bet κ) = κ / (1 - κ) := by
  have h : 0 < 1 - 2 * κ := by linarith
  have h2 : (1 : ℝ) - κ ≠ 0 := by linarith
  have h3 : (1 : ℝ) + (1 - 2 * κ) ≠ 0 := by linarith
  unfold bet
  rw [tanh_eq_ratio, Real.exp_neg, Real.exp_log h]
  field_simp
  ring

theorem class_bound {f : S2 → ℝ} (hc : Continuous f) (hf : ∀ x, 0 < f x) (cf : IsClass f) (hn : Nn f) {κ s : ℝ}
    (h0 : 0 < κ) (h1 : κ < 1 / 2) (C : Curv torusSU2 f κ) (hs : 1 ≤ s) (hθ : 12 * (κ / (1 - κ)) * s < 1)
    {L : ℕ} (hL : 6 ≤ L) :
    |defectW UGroup.su2 f L| ≤ 6 * (2 * (L : ℝ)) ^ 4 * (8 * (s⁻¹) ^ ((L - 1) / 2 - 1)) * bet κ := by
  haveI : NeZero L := ⟨by omega⟩
  have hb := bet_pos h0 h1
  have h2 : 0 < 1 - 2 * κ := by linarith
  set h : S2 → ℝ := fun x => (Real.log (f 1) - Real.log (f x)) / bet κ with hh
  have hT : Term (G := UGroup.su2) h := by
    refine ⟨(continuous_const.sub (hc.log fun x => (hf x).ne')).div_const _,
      fun x => div_nonneg (sub_nonneg.2 (Real.log_le_log (hf x) (le_one_val hn x))) hb.le, fun x => ?_⟩
    simp only [hh]
    rw [div_le_iff₀ hb]
    have h3 : (1 - 2 * κ) * f 1 ≤ f x := by linarith [drop_le hn hf C x]
    have h4 := Real.log_le_log (mul_pos h2 (hf 1)) h3
    rw [Real.log_mul h2.ne' (hf 1).ne'] at h4
    unfold bet; linarith
  have ch : Cls (G := UGroup.su2) h := fun g u => by simp only [hh, cf g u]
  have he : ∀ x, f x = Real.exp (Real.log (f 1)) * Real.exp (-(bet κ * h x)) := fun x => by
    rw [← Real.exp_add]
    simp only [hh]
    rw [mul_div_cancel₀ _ hb.ne']
    ring_nf
    exact (Real.exp_log (hf x)).symm
  have hS : ∀ k, 2 * ((L - 1) / 2) + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [defectW_eq (G := UGroup.su2) hT he L]
  refine (Fh_bound_fix hT ch (s := s) (R := (L - 1) / 2) hb.le hs (by rwa [tanh_bet h1]) (by omega)
    (by omega) hS).trans (le_of_eq ?_)
  rw [card_plaq_seed]

/-- **Any accuracy below width `1/13`**: one box size serves all these weights. -/
theorem defect_small_13 {κ δ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 13) (hδ : 0 < δ) : ∃ L₁ : ℕ, ∀ f : S2 → ℝ,
    Continuous f → (∀ x, 0 < f x) → IsClass f → Nn f → Curv torusSU2 f κ → ∀ L, L₁ ≤ L →
    |defectW UGroup.su2 f L| ≤ δ := by
  have hκ : 0 < 1 - κ := by linarith
  have ha : 12 * (κ / (1 - κ)) < 1 := by rw [mul_div_assoc', div_lt_one hκ]; linarith
  have ha0 : 0 < κ / (1 - κ) := by positivity
  set a := 12 * (κ / (1 - κ)) with had
  set s := 1 + (1 - a) / 2 with hs
  have hs1 : 1 < s := by linarith
  have hsa : a * s < 1 := by rw [hs]; nlinarith
  have hs0 : 0 < s := by linarith
  have hq : |s⁻¹| < 1 := by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hs1
  have ht := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hq).comp (tendsto_add_atTop_nat 1)).const_mul
    (6 * 4 ^ 4 * 8 * s ^ 2 * bet κ)
  rw [mul_zero] at ht
  obtain ⟨R₀, h⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hδ))
  refine ⟨2 * R₀ + 6, fun f hc hf cf hn C L hL => ?_⟩
  refine (class_bound hc hf cf hn h0 (by linarith) C hs1.le hsa (by omega)).trans ?_
  obtain ⟨k, hk⟩ : ∃ k, (L - 1) / 2 = k + 1 := ⟨(L - 1) / 2 - 1, by omega⟩
  have h3 := h (k + 1) (by omega)
  have hb := bet_pos h0 (by linarith)
  have h4 : (L : ℝ) ≤ 2 * ((k : ℝ) + 1 + 1) := by exact_mod_cast (by omega : L ≤ 2 * (k + 1 + 1))
  have h5 : (2 * (L : ℝ)) ^ 4 ≤ (4 * ((k : ℝ) + 1 + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [hk, Nat.add_sub_cancel]
  refine le_trans ?_ h3
  simp only [Function.comp]
  push_cast
  have e : (s⁻¹) ^ k = s ^ 2 * (s⁻¹) ^ (k + 1 + 1) := by
    have e2 : s ^ 2 * (s⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow]
    calc (s⁻¹) ^ k = (s ^ 2 * (s⁻¹) ^ 2) * (s⁻¹) ^ k := by rw [e2, one_mul]
      _ = _ := by ring
  rw [e]
  have h6 : 0 ≤ 8 * (s ^ 2 * (s⁻¹) ^ (k + 1 + 1)) * bet κ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h5 h6]

/-! ## The explicit form at `1/14` -/

/-- The bound for the box `2 R + 1` or `2 R + 2` at width `1/14`. -/
def er (R : ℕ) : ℝ := 960 * ((R : ℝ) + 1) ^ 4 * (25 / 27 : ℝ) ^ (R - 1)

theorem er_le {R : ℕ} (hR : 511 ≤ R) : er R ≤ 1 / 1000 := by
  induction R, hR using Nat.le_induction with
  | base =>
    have h : (25 / 27 : ℝ) ^ 510 ≤ (0.4633 : ℝ) ^ 51 := by
      rw [show 510 = 10 * 51 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 51
    calc er 511 = 960 * 512 ^ 4 * (25 / 27 : ℝ) ^ 510 := by unfold er; norm_num
      _ ≤ 960 * 512 ^ 4 * (0.4633 : ℝ) ^ 51 := by gcongr
      _ ≤ _ := by norm_num
  | succ R hR ih =>
    refine le_trans ?_ ih
    have h : (511 : ℝ) ≤ R := by exact_mod_cast hR
    have e : (25 / 27 : ℝ) ^ (R + 1 - 1) = (25 / 27 : ℝ) ^ (R - 1) * (25 / 27) := by
      rw [← pow_succ]; congr 1; omega
    unfold er
    rw [e]
    have h1 : ((R : ℝ) + 1 + 1) ^ 4 * (25 / 27) ≤ ((R : ℝ) + 1) ^ 4 := by
      have : (R : ℝ) + 1 + 1 ≤ 513 / 512 * ((R : ℝ) + 1) := by linarith
      calc ((R : ℝ) + 1 + 1) ^ 4 * (25 / 27) ≤ (513 / 512 * ((R : ℝ) + 1)) ^ 4 * (25 / 27) := by gcongr
        _ = ((513 / 512) ^ 4 * (25 / 27)) * ((R : ℝ) + 1) ^ 4 := by ring
        _ ≤ 1 * ((R : ℝ) + 1) ^ 4 := by gcongr; norm_num
        _ = _ := one_mul _
    have h2 : (0 : ℝ) < (25 / 27 : ℝ) ^ (R - 1) := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]

theorem bet_14 : bet (1 / 14) ≤ 0.078125 := by
  have h2 : Real.log (7 / 6) ≤ 0.15625 := by
    have e : Real.log (7 / 6) = 2 * Real.log (1.0802) + Real.log (7 / 6 / 1.0802 ^ 2) := by
      rw [Real.log_div (show (7 / 6 : ℝ) ≠ 0 by norm_num) (show (1.0802 ^ 2 : ℝ) ≠ 0 by norm_num), Real.log_pow]
      push_cast; ring
    have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 / 1.0802 ^ 2 by norm_num)
    have b : Real.log (1.0802) ≤ 0.0781 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.0781 by norm_num)
      norm_num at this ⊢; linarith
    norm_num at a b ⊢; linarith
  unfold bet
  rw [show (1 : ℝ) - 2 * (1 / 14) = (7 / 6)⁻¹ by norm_num, Real.log_inv]
  linarith

/-- **Width at most `1/14`: defect at most `10⁻³` on every box of side at least 1024.** -/
theorem defect_14 {f : S2 → ℝ} (hc : Continuous f) (hf : ∀ x, 0 < f x) (cf : IsClass f) (hn : Nn f) {κ : ℝ}
    (hκ : κ ≤ 1 / 14) (C : Curv torusSU2 f κ) {L : ℕ} (hL : 1024 ≤ L) : defectW UGroup.su2 f L ≤ 1 / 1000 := by
  refine (le_abs_self _).trans ((class_bound hc hf cf hn (by norm_num) (by norm_num) (C.mono hκ) (s := 27 / 25)
    (by norm_num) (by norm_num) (by omega)).trans (le_trans ?_ (er_le (R := (L - 1) / 2) (by omega))))
  set R := (L - 1) / 2 with hR
  have h1 : (L : ℝ) ≤ 2 * ((R : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 2 * (R + 1))
  have h2 : (2 * (L : ℝ)) ^ 4 ≤ (4 * ((R : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [show ((27 / 25 : ℝ))⁻¹ = 25 / 27 by norm_num]
  have hb := bet_14
  have hb0 : 0 < bet (1 / 14) := bet_pos (by norm_num) (by norm_num)
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * (25 / 27 : ℝ) ^ (R - 1)) * bet (1 / 14)
      ≤ 6 * (4 * ((R : ℝ) + 1)) ^ 4 * (8 * (25 / 27 : ℝ) ^ (R - 1)) * 0.078125 := by gcongr
    _ = er R := by unfold er; ring

variable {k₀ : ℕ} {M w δ : ℝ} {L₁ : ℕ}

/-- **T3 from the step inequality for weights wider than `w ≤ 1/14`.** `TunedStepAbove` is open. -/
theorem su2ScalingSeed_of_tunedStepAbove_14 (hM : 0 < M) (hw : 0 < w) (hw1 : w ≤ 1 / 14) (hL₁ : 1024 ≤ L₁)
    (hδ : δ ≤ 0.0385) (h : TunedStepAbove UGroup.su2 torusSU2 k₀ M δ w L₁) : SU2ScalingSeed := by
  have hT : ∀ β, 0 ≤ β → Curv torusSU2 (wilsonW UGroup.su2 β) β := fun β hβ => curv_wilson_su2 hβ
  have hL : (0 : ℝ) < L₁ := by exact_mod_cast (by omega : 0 < L₁)
  have hc := c₀_pos
  have H : ∀ᶠ β in atTop, ∃ L : ℕ, SeedAt UGroup.su2 β L ∧ (L : ℝ) ≤ 32 * L₁ * (2 ^ (k₀ + 1) *
      (2 * c₀) ^ (51 / 121 : ℝ) * Real.exp (3 * M - Psi w - M * Real.log (w / (1 + w)))) * twoLoopLength β := by
    filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
    have h0 : 0 < β := by linarith
    set N := stop UGroup.su2 torusSU2 k₀ M w β
    have hcp := orbit_cont_pos (G := UGroup.su2) (T := torusSU2) (k₀ := k₀) (M := M) (β := β) N
    have hend : defectW UGroup.su2 (orbit UGroup.su2 torusSU2 k₀ M β N) L₁ ≤ 0.0385 :=
      (defect_14 hcp.1 hcp.2 (orbit_class N) (orbit_nn h0.le N) hw1 (stop_curv hM h0 hw (hT β h0.le)) hL₁).trans
        (by norm_num)
    have hd := defect_of_steps (f := orbit UGroup.su2 torusSU2 k₀ M β) rfl hend h1
    refine ⟨32 * (2 ^ N * L₁), seedAt_of_8 h0.le
      ((show 8 ≤ L₁ by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (hd.trans (max_le le_rfl hδ)), ?_⟩
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ stepsTo k₀ M w β :=
      pow_le_pow_right₀ (by norm_num) (stop_le hM h0 hw (hT β h0.le))
    have := mul_le_mul_of_nonneg_left (h2.trans (two_pow_stepsTo_le (k₀ := k₀) hM hβ hw (by linarith)))
      (show (0 : ℝ) ≤ 32 * L₁ by positivity)
    push_cast
    calc _ = 32 * L₁ * (2 : ℝ) ^ N := by ring
      _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨b, hb⟩ := eventually_atTop.1 H
  exact ⟨_, max b 1, by positivity, by positivity, fun β hβ => hb β ((le_max_left _ _).trans hβ)⟩

end YangMills.TrackCN

#print axioms YangMills.TrackCN.defect_small_13
#print axioms YangMills.TrackCN.su2ScalingSeed_of_tunedStepAbove_14
#print axioms YangMills.TrackCN.defect_14
#print axioms YangMills.TrackCN.nn_convPow_odd
