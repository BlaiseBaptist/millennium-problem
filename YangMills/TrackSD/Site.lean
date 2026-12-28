import YangMills.TrackSD.Cov
import YangMills.TrackSC.Pert

/-!
# Track SD (2): the law of one link in a field

`sm a f` is the mean of `f` under the law `∝ e^{⟨a,u⟩} dσ(u)` on `S³`.
* `sm_sens`: a change of the field by `δ` changes the mean of a 1-Lipschitz function by at most
  `|δ|/4`, for all fields.
* `sm_lin`: the mean of `u` is `a/4` up to an error of size `|a|²/50`, for `|a| ≤ 2.7`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD TrackSC

/-- Mean under the law `∝ e^{⟨a,u⟩} dσ(u)`. -/
def sm (a : ℍ[ℝ]) (f : S2 → ℝ) : ℝ := vN a f / vN a fun _ => 1

theorem sm_sens {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s')
    (a b : ℍ[ℝ]) : |sm b f - sm a f| ≤ M * (1 / 4 * ‖b - a‖) := by
  have e : ∀ c, pm (fun _ => 1) c f = sm c f := fun c => by simp [pm, sm]
  rcases hM.eq_or_lt with rfl | hM
  · have hc' : f = fun _ => f 1 := funext fun s => by
      have := hf s 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    rw [← e, ← e, hc', pm_const continuous_const (fun _ => one_pos),
      pm_const continuous_const fun _ => one_pos]
    simp
  · have hL : Lip1 fun s => M⁻¹ * f s := fun s s' => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]; exact hf s s'
    have h := pm_sens_of_cov (K := 1 / 4) (a := a) (b := b) hL.continuous continuous_const
      (fun _ => one_pos) fun t _ e he => by simpa only [mul_one] using cov_lip hL he
    rwa [pm_smul, pm_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM,
      e, e] at h

theorem sm_add {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sm a (fun s => f s + g s) = sm a f + sm a g := by unfold sm; rw [vN_add hf hg, add_div]

theorem sm_const (a : ℍ[ℝ]) (r : ℝ) : sm a (fun _ => r) = r := by
  unfold sm; rw [vN_const, mul_div_assoc, div_self (Z_pos a).ne', mul_one]

theorem sm_abs_le {a : ℍ[ℝ]} {f : S2 → ℝ} {M : ℝ} (hf : Continuous f) (h : ∀ s, |f s| ≤ M) :
    |sm a f| ≤ M := by
  unfold sm
  rw [abs_div, abs_of_pos (Z_pos a), div_le_iff₀ (Z_pos a), ← vN_const]
  exact vN_abs_le hf continuous_const h

/-- The mean of a linear function. -/
theorem sm_inner (a y : ℍ[ℝ]) :
    sm a (fun s => ⟪y, qt s⟫_ℝ) = ⟪a, y⟫_ℝ * (g 1 (‖a‖ ^ 2) / (2 * g 0 (‖a‖ ^ 2))) := by
  have e1 : vN a (fun s => ⟪y, qt s⟫_ℝ) = wf a y 1 := by
    unfold vN wf; congr 1; funext U; rw [one_smul, mul_comm]
  have e2 : wf a a 1 = ‖a‖ ^ 2 * g 1 (‖a‖ ^ 2) / 2 := by
    have h1 := hasDerivAt_zf a 1
    have h2 : zf a = fun r => g 0 (r ^ 2 * ‖a‖ ^ 2) := by
      funext r
      have := vN_eq_g (r • a)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
      rw [← this]; unfold vN zf
      simp only [one_mul, real_inner_smul_left, inner_smul_right]
    have h3 := (hasDerivAt_g 0 (1 ^ 2 * ‖a‖ ^ 2)).comp (1 : ℝ)
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖a‖ ^ 2))
    rw [h2] at h1
    have := h1.unique h3
    rw [this]; norm_num; ring
  have hg := g_pos 0 (sq_nonneg ‖a‖)
  unfold sm
  rw [e1, vN_eq_g]
  rcases eq_or_ne a 0 with rfl | ha
  · have : wf 0 y 1 = 0 := by
      have := TrackSC.mom_odd y 0
      simpa [mom, wf] using this
    simp [this]
  · have h := wf_dir a y one_ne_zero
    rw [e2] at h
    have hA : ‖a‖ ^ 2 ≠ 0 := by positivity
    have : wf a y 1 = ⟪a, y⟫_ℝ * g 1 (‖a‖ ^ 2) / 2 := by
      apply mul_left_cancel₀ hA; rw [h]; ring
    rw [this]; field_simp

theorem quad_aux {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2.7) :
    r ≤ 0.32 * (6 + r ^ 2 / 4 + r ^ 2 / 8.729) := by
  have h := mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ 5.871 - r)
  have e : (2.7 - r) * (5.871 - r) = r ^ 2 - 8.571 * r + 15.8517 := by ring
  rw [e] at h
  have h2 : 0.32 * (6 + r ^ 2 / 4 + r ^ 2 / 8.729) = 1.92 + r ^ 2 * (0.32 * (1 / 4 + 1 / 8.729)) := by
    ring
  have h3 : (0.11665 : ℝ) ≤ 0.32 * (1 / 4 + 1 / 8.729) := by norm_num
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
  rw [h2]; linarith

theorem ratio_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2.7) :
    |g 1 (r ^ 2) / (2 * g 0 (r ^ 2)) - 1 / 4| ≤ r / 50 := by
  set t := r ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg r
  have ht1 : t ≤ 7.29 := by nlinarith
  have p0 := g_pos 0 ht0
  have p2 := g_pos 2 ht0
  have p3 := g_pos 3 ht0
  have r0 := g_rec 0 t
  have r1 := g_rec 1 t
  have r2 := g_rec 2 t
  have r4 := g_succ_le 3 ht0
  norm_num at r0 r1 r2 r4
  -- `g 2 ≤ 4.3645 g 3`
  have h3 : g 2 t ≤ 4.3645 * g 3 t := by nlinarith
  have h4 : (6 + t / 4 + t / 8.729) * g 2 t ≤ g 0 t := by
    have h := mul_le_mul_of_nonneg_left h3 ht0
    have e : (6 + t / 4 + t / 8.729) * g 2 t = 6 * g 2 t + t / 4 * g 2 t + t * g 2 t / 8.729 := by ring
    have h' : t * g 2 t / 8.729 ≤ t * g 3 t / 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    rw [e, r0, r1]; nlinarith
  have h5 : r * g 2 t ≤ 0.32 * g 0 t := by
    have : r ≤ 0.32 * (6 + t / 4 + t / 8.729) := ht ▸ quad_aux h0 h1
    nlinarith
  have e : g 1 t / (2 * g 0 t) - 1 / 4 = -(r * (r * g 2 t) / (16 * g 0 t)) := by
    rw [show r * (r * g 2 t) = t * g 2 t by rw [ht]; ring]
    field_simp; linarith
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left h5 h0]

theorem sm_lin {a : ℍ[ℝ]} (ha : ‖a‖ ≤ 2.7) (y : ℍ[ℝ]) :
    |sm a (fun s => ⟪y, qt s⟫_ℝ) - ⟪a, y⟫_ℝ / 4| ≤ ‖a‖ ^ 2 / 50 * ‖y‖ := by
  rw [sm_inner, show ∀ x k : ℝ, x * k - x / 4 = x * (k - 1 / 4) from fun x k => by ring, abs_mul]
  calc _ ≤ (‖a‖ * ‖y‖) * (‖a‖ / 50) := mul_le_mul (abs_real_inner_le_norm a y)
        (ratio_bound (norm_nonneg a) ha) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end YangMills.TrackSD
