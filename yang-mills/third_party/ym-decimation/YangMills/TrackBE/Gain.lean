import YangMills.TrackF.Characters
import YangMills.TrackBE.Angle

/-!
# Track BE: convolution on `S³` gains a constant from curvature

* `refined_group`: a class function with constant `κ` has, along the maximal torus at `x`, the better
  constant `κ (1 - |x₁₀|²/3)`.
* `spread`: a positive weight whose logarithm has second differences `≥ -K s²` cannot concentrate on
  the torus: the mean of `|x₁₀|²` is at least `3/(20 (2 + K))` (an uncertainty principle).
Together they give the gain in `Conv.lean`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

theorem cont_γ : Continuous γsu2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [ph] <;> fun_prop

theorem γ_add (s t : ℝ) : γsu2 (s + t) = γsu2 s * γsu2 t := torusSU2.map_add s t

theorem γ_period (t : ℝ) : γsu2 (t + 2 * Real.pi) = γsu2 t := by
  have h : ph (t + 2 * Real.pi) = ph t := by
    rw [ph_add]
    have : ph (2 * Real.pi) = 1 := by
      simp only [ph]; push_cast; exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  apply Subtype.ext
  simp only [γsu2, h]

/-- A class function depends on the class angle only. -/
theorem class_arccos {f : S2 → ℝ} (cf : IsClass f) (x : S2) :
    f x = f (γsu2 (Real.arccos (ht x))) := by
  have inv : ∀ s, f (γsu2 (-s)) = f (γsu2 s) := fun s => by
    have := cf (rot (Real.pi / 2)) (γsu2 s)
    rw [← this]
    congr 1
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γsu2, rot, conj_ph]
  obtain ⟨u, s, hs, rfl⟩ := su2_cover x
  rw [cf, ht_conj, ht_torus]
  rcases le_total 0 s with h | h
  · rw [Real.arccos_cos h (abs_le.1 hs).2]
  · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [(abs_le.1 hs).1]), inv]

theorem class_even {f : S2 → ℝ} (cf : IsClass f) (s : ℝ) : f (γsu2 (-s)) = f (γsu2 s) := by
  rw [class_arccos cf, class_arccos cf (γsu2 s), ht_torus, ht_torus, Real.cos_neg]

/-- `ht (γ(s) x) = |x₀₀| cos (τ + s)`. -/
theorem ht_rot (x : S2) (s : ℝ) :
    ht (γsu2 s * x) = ‖ea x‖ * Real.cos ((ea x).arg + s) := by
  have e1 : ea (γsu2 s) = ph s := rfl
  have e2 : ec (γsu2 s) = 0 := rfl
  rw [ht_eq, ea_mul, e1, e2, map_zero, zero_mul, sub_zero]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ea x)]
  rw [show ph s * (‖ea x‖ * Complex.exp ((ea x).arg * Complex.I)) =
    ((‖ea x‖ : ℝ) : ℂ) * ph ((ea x).arg + s) by rw [ph_add]; simp only [ph]; ring]
  rw [Complex.re_ofReal_mul, ph_re]

theorem norm_sq_ea (x : S2) : ‖ea x‖ ^ 2 = 1 - qB x := by
  have := qA_add_qB x
  rw [← Complex.normSq_eq_norm_sq]; change qA x = _; linarith

theorem qB_nonneg (x : S2) : 0 ≤ qB x := Complex.normSq_nonneg _

theorem qB_le_one (x : S2) : qB x ≤ 1 := by
  have := qA_add_qB x
  have : 0 ≤ qA x := Complex.normSq_nonneg _
  linarith

/-- Second differences on the torus. -/
def TorusCurv (f : S2 → ℝ) (κ : ℝ) : Prop :=
  ∀ t s : ℝ, -(κ * s ^ 2) ≤ Real.log (f (γsu2 (t + s))) + Real.log (f (γsu2 (t - s)))
    - 2 * Real.log (f (γsu2 t))

theorem torusCurv_of_curv {f : S2 → ℝ} {κ : ℝ} (h : Curv torusSU2 f κ) : TorusCurv f κ := by
  intro t s
  have := h 1 s (γsu2 t)
  simp only [one_mul, inv_one, mul_one] at this
  change _ ≤ Real.log (f (γsu2 s * γsu2 t)) + Real.log (f (γsu2 (-s) * γsu2 t)) - _ at this
  rw [← γ_add, ← γ_add, add_comm s t, neg_add_eq_sub] at this
  exact this

/-- **The curvature term.** Along the torus at `x` the constant is `κ (1 - |x₁₀|²/3)`. -/
theorem refined_group {f : S2 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (h : TorusCurv f κ) (s : ℝ) (x : S2) :
    -(κ * s ^ 2 * (1 - qB x / 3)) ≤ Real.log (f (γsu2 s * x)) + Real.log (f (γsu2 (-s) * x))
      - 2 * Real.log (f x) := by
  set φ : ℝ → ℝ := fun t => Real.log (f (γsu2 t)) with hφ
  have cφ : Continuous φ := (hf.comp cont_γ).log fun t => (hf0 _).ne'
  have hx : ht x = ‖ea x‖ * Real.cos (ea x).arg := by
    have := ht_rot x 0
    have h1 : γsu2 0 = 1 := by
      have := γ_add 0 0
      rw [add_zero] at this
      exact (mul_eq_left (a := γsu2 0)).1 this.symm
    rwa [h1, one_mul, add_zero] at this
  have e : ∀ y, Real.log (f y) = φ (Real.arccos (ht y)) := fun y => by
    simp only [hφ]; rw [class_arccos cf y]
  rw [e, e, e, ht_rot, ht_rot, hx, ← sub_eq_add_neg]
  have hn := norm_sq_ea x
  have hq := qB_nonneg x
  rcases lt_or_ge ‖ea x‖ 1 with h1 | h1
  · have := refined hκ cφ (fun t => by simp only [hφ]; rw [class_even cf])
      (fun t => by simp only [hφ]; rw [γ_period]) h (norm_nonneg (ea x)) h1 (ea x).arg s
    rw [hn] at this
    convert this using 4
    ring
  · have h2 : ‖ea x‖ = 1 := by nlinarith [norm_nonneg (ea x)]
    have h3 : qB x = 0 := by rw [h2] at hn; linarith
    have e2 : ∀ t, φ (Real.arccos (Real.cos t)) = φ t := fun t => by
      have := e (γsu2 t)
      rw [ht_torus] at this
      exact this.symm
    rw [h2, h3, one_mul, one_mul, one_mul, e2, e2, e2]
    have := h (ea x).arg s
    simpa using this

theorem curv_of_torusCurv {f : S2 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) (cf : IsClass f) (h : TorusCurv f κ) : Curv torusSU2 f κ := by
  intro u s x
  have h1 := refined_group hκ hf hf0 cf h s (u⁻¹ * x * u)
  have e : ∀ t, f (u * torusSU2.γ t * u⁻¹ * x) = f (γsu2 t * (u⁻¹ * x * u)) := fun t => by
    rw [← cf u (γsu2 t * (u⁻¹ * x * u))]
    congr 1
    change u * γsu2 t * u⁻¹ * x = _
    group
  have e2 : f (u⁻¹ * x * u) = f x := by
    rw [← cf u (u⁻¹ * x * u)]; congr 1; group
  rw [e, e, ← e2]
  refine le_trans (neg_le_neg ?_) h1
  have := qB_nonneg (u⁻¹ * x * u)
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-! ## The uncertainty principle -/

theorem rot_inv (t : ℝ) : (rot t)⁻¹ = rot (-t) := by
  rw [inv_eq_iff_mul_eq_one]
  apply Subtype.ext
  have := Real.sin_sq_add_cos_sq t
  have h : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by exact_mod_cast this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> first | linear_combination h | ring

theorem qB_rot_add (t : ℝ) (x : S2) :
    qB (rot t * x) + qB (rot (-t) * x) = 2 * (Real.sin t ^ 2 * qA x + Real.cos t ^ 2 * qB x) := by
  have e1 : ∀ t, ea (rot t) = Real.cos t := fun _ => rfl
  have e2 : ∀ t, ec (rot t) = Real.sin t := fun _ => rfl
  unfold qB qA
  rw [ec_mul, ec_mul, e1, e2, e1, e2, Complex.conj_ofReal, Complex.conj_ofReal, Real.cos_neg,
    Real.sin_neg]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `rot t = u γ(±t) u⁻¹`. -/
theorem rot_conj {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    ∃ (u : S2) (s : ℝ), s ^ 2 = t ^ 2 ∧ rot t = u * γsu2 s * u⁻¹ ∧ rot (-t) = u * γsu2 (-s) * u⁻¹ := by
  obtain ⟨u, s, hs, h⟩ := su2_cover (rot t)
  have hc : Real.cos s = Real.cos t := by
    have h2 : ht (rot t) = Real.cos t := by rw [ht_eq]; exact Complex.ofReal_re _
    rw [← h2, h, ht_conj, ht_torus]
  have hst : |s| = t := by
    rw [← Real.cos_abs] at hc
    exact Real.injOn_cos ⟨abs_nonneg _, hs⟩ ⟨h0, h1⟩ hc
  refine ⟨u, s, by rw [← hst, sq_abs], h, ?_⟩
  have hi : (γsu2 s)⁻¹ = γsu2 (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← γ_add]
    have := γ_add 0 0
    rw [add_zero] at this
    rw [add_neg_cancel]
    exact (mul_eq_left (a := γsu2 0)).1 this.symm
  rw [← rot_inv, h, ← hi]; group

theorem spread_aux {w : S2 → ℝ} {K t : ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (ht0 : 0 ≤ t) (ht1 : t ^ 2 ≤ 1 / 2)
    (h : ∀ x, -(K * t ^ 2) ≤ Real.log (w (rot t * x)) + Real.log (w (rot (-t) * x))
      - 2 * Real.log (w x)) :
    Real.sin t ^ 2 * Real.exp (-(K * t ^ 2)) / 2 * ∫ x, w x ∂hS ≤ ∫ x, w x * qB x ∂hS := by
  set E := Real.exp (-(K * t ^ 2)) with hE
  have hs : Real.sin t ^ 2 ≤ 1 / 2 := by
    have := Real.sin_le ht0
    have h2 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by
      nlinarith [Real.pi_gt_three])
    nlinarith
  have cq := cont_qB
  have pt : ∀ x, Real.sin t ^ 2 * E * (2 * w x - (w (rot t * x) + w (rot (-t) * x)) / 2) ≤
      w (rot t * x) * qB (rot t * x) + w (rot (-t) * x) * qB (rot (-t) * x) := by
    intro x
    set u := w (rot t * x) with hu
    set v := w (rot (-t) * x) with hv
    have hu0 : 0 < u := hw0 _
    have hv0 : 0 < v := hw0 _
    have hE0 : 0 < E := Real.exp_pos _
    have hAB : 2 * Real.sin t ^ 2 ≤ qB (rot t * x) + qB (rot (-t) * x) := by
      rw [qB_rot_add]
      have h1 := qA_add_qB x
      have h2 := Real.sin_sq_add_cos_sq t
      have h3 := qB_nonneg x
      have h4 : qA x = 1 - qB x := by linarith
      have h5 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
      rw [h4, h5]; nlinarith
    have huv : E * w x ^ 2 ≤ u * v := by
      rw [← Real.log_le_log_iff (by have := hw0 x; positivity) (by positivity),
        Real.log_mul hE0.ne' (by have := hw0 x; positivity), Real.log_mul hu0.ne' hv0.ne', hE,
        Real.log_exp, Real.log_pow]
      have := h x
      push_cast
      linarith
    -- `min u v ≥ E (w x - (u + v)/4)`
    have hmin : ∀ m M : ℝ, 0 < m → 0 < M → E * w x ^ 2 ≤ m * M →
        E * (w x - (m + M) / 4) ≤ m := by
      intro m M hm hM hmM
      by_contra! hc
      have h1 : m < E * (w x - M / 4) := by nlinarith
      have h2 : m * M < E * (w x - M / 4) * M := mul_lt_mul_of_pos_right h1 hM
      nlinarith [mul_nonneg hE0.le (sq_nonneg (w x - M / 2))]
    have hm1 := hmin u v hu0 hv0 huv
    have hm2 := hmin v u hv0 hu0 (by linarith)
    rw [add_comm v u] at hm2
    have a1 := mul_le_mul_of_nonneg_right hm1 (qB_nonneg (rot t * x))
    have a2 := mul_le_mul_of_nonneg_right hm2 (qB_nonneg (rot (-t) * x))
    rcases le_total 0 (w x - (u + v) / 4) with h6 | h6
    · have := mul_le_mul_of_nonneg_left hAB (mul_nonneg hE0.le h6)
      nlinarith
    · have b1 := mul_nonneg hu0.le (qB_nonneg (rot t * x))
      have b2 := mul_nonneg hv0.le (qB_nonneg (rot (-t) * x))
      have := mul_nonneg (mul_nonneg (sq_nonneg (Real.sin t)) hE0.le) (neg_nonneg.2 h6)
      nlinarith
  have c1 : ∀ k : S2, Continuous fun x => w (k * x) := fun k => by fun_prop
  have c2 : ∀ k : S2, Continuous fun x => w (k * x) * qB (k * x) := fun k => by fun_prop
  have key := integral_mono (μ := hS)
    (integrable_of_cont hS (φ := fun x => Real.sin t ^ 2 * E *
      (2 * w x - (w (rot t * x) + w (rot (-t) * x)) / 2)) (by fun_prop))
    (integrable_of_cont hS ((c2 (rot t)).add (c2 (rot (-t))))) pt
  simp only [Pi.add_apply] at key
  rw [integral_add (integrable_of_cont hS (c2 _)) (integrable_of_cont hS (c2 _)),
    integral_mul_left_eq_self (fun x => w x * qB x), integral_mul_left_eq_self (fun x => w x * qB x),
    integral_const_mul, integral_sub (integrable_of_cont hS (by fun_prop))
      (integrable_of_cont hS (by fun_prop)), integral_const_mul, integral_div,
    integral_add (integrable_of_cont hS (c1 _)) (integrable_of_cont hS (c1 _)),
    integral_mul_left_eq_self w, integral_mul_left_eq_self w] at key
  linarith

/-- **Uncertainty principle.** A weight with `log`-second differences `≥ -K s²` puts mean at least
`3/(20 (2 + K))` on `|x₁₀|²`, the squared distance from the torus. -/
theorem spread {w : S2 → ℝ} {K : ℝ} (hK : 0 ≤ K) (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h : ∀ (u : S2) (s : ℝ) (x : S2), -(K * s ^ 2) ≤ Real.log (w (u * γsu2 s * u⁻¹ * x)) +
      Real.log (w (u * γsu2 (-s) * u⁻¹ * x)) - 2 * Real.log (w x)) :
    3 / (20 * (2 + K)) * ∫ x, w x ∂hS ≤ ∫ x, w x * qB x ∂hS := by
  have hK2 : 0 < 2 + K := by linarith
  set t := Real.sqrt (1 / (2 + K)) with htd
  have ht2 : t ^ 2 = 1 / (2 + K) := Real.sq_sqrt (by positivity)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht1 : t ^ 2 ≤ 1 / 2 := by
    rw [ht2]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi : t ≤ Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨u, s, hs, e1, e2⟩ := rot_conj ht0.le hpi
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => (hw0 x).le))
    (spread_aux hw hw0 ht0.le ht1 fun x => by rw [e1, e2, ← hs]; exact h u s x)
  have hsin : 11 / 12 * t ≤ Real.sin t := by
    have := Real.sin_gt_sub_cube ht0
    nlinarith [mul_pos ht0 ht0]
  have h1 : 121 / 144 * t ^ 2 ≤ Real.sin t ^ 2 := by nlinarith
  have h2 : (0.367 : ℝ) ≤ Real.exp (-(K * t ^ 2)) := by
    have h3 : K * t ^ 2 ≤ 1 := by
      rw [ht2, mul_one_div, div_le_one hK2]; linarith
    have h4 := Real.exp_one_lt_d9
    calc (0.367 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; norm_num at h4 ⊢; linarith
      _ = Real.exp (-1) := (Real.exp_neg 1).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  calc 3 / (20 * (2 + K)) = 3 / 20 * t ^ 2 := by rw [ht2]; field_simp
    _ ≤ 121 / 144 * t ^ 2 * 0.367 / 2 := by nlinarith [sq_nonneg t]
    _ ≤ _ := by
      have := mul_le_mul h1 h2 (by norm_num) (sq_nonneg (Real.sin t))
      linarith

end YangMills.TrackBE
