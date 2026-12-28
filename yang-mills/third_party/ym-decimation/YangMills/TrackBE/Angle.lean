import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Track BE: the curvature of `S³` in one variable

`θ(v) = arccos (r cos v)` is the class angle of `γ(v - τ) x`, `r = |x₀₀|`. In flat space `θ²` would
have second derivative `2`. On `S³` it is at most `2 (1 - (1 - r²)/3)`: the deficit `(1 - r²)/3` is
the curvature term, and it is what drives asymptotic freedom in the recursion.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace YangMills.TrackBE

/-- `1 - θ cot θ ≥ sin²θ / 3` on `[0, π]`, multiplied by `sin θ`. -/
theorem cot_bound {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    t * Real.cos t ≤ Real.sin t * (1 - Real.sin t ^ 2 / 3) := by
  have hd : ∀ x, HasDerivAt (fun x => Real.sin x - Real.sin x ^ 3 / 3 - x * Real.cos x)
      (Real.sin x * (x - Real.sin x * Real.cos x)) x := fun x => by
    have h := (((Real.hasDerivAt_sin x).sub (((Real.hasDerivAt_sin x).pow 3).div_const 3)).sub
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)))
    refine h.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have hm : MonotoneOn (fun x => Real.sin x - Real.sin x ^ 3 / 3 - x * Real.cos x)
      (Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have h2 : Real.sin x ≤ x := Real.sin_le hx.1.le
    have h3 := Real.cos_le_one x
    exact mul_nonneg hs.le (by nlinarith)
  have := hm (left_mem_Icc.2 Real.pi_pos.le) ⟨h0, h1⟩ h0
  simp at this
  linarith

/-- The second difference of `arccos²` along a rotation, with the curvature gain `(1 - r²)/3`. -/
theorem arccos_sq_second_diff {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (v s : ℝ) :
    Real.arccos (r * Real.cos (v + s)) ^ 2 + Real.arccos (r * Real.cos (v - s)) ^ 2
      - 2 * Real.arccos (r * Real.cos v) ^ 2 ≤ 2 * s ^ 2 * (1 - (1 - r ^ 2) / 3) := by
  set c := 1 - (1 - r ^ 2) / 3 with hc
  have hr : ∀ x, (r * Real.cos x) ^ 2 < 1 := fun x => by
    have : Real.cos x ^ 2 ≤ 1 := Real.cos_sq_le_one x
    rw [mul_pow]; nlinarith [sq_nonneg (Real.cos x)]
  have hb : ∀ x, -1 < r * Real.cos x ∧ r * Real.cos x < 1 := fun x => abs_lt.1 (by
    have := hr x; rwa [sq_lt_one_iff_abs_lt_one] at this)
  set S : ℝ → ℝ := fun x => Real.sqrt (1 - (r * Real.cos x) ^ 2) with hS
  have hS0 : ∀ x, 0 < S x := fun x => Real.sqrt_pos.2 (by linarith [hr x])
  have hS2 : ∀ x, S x ^ 2 = 1 - (r * Real.cos x) ^ 2 := fun x =>
    Real.sq_sqrt (by linarith [hr x])
  set A : ℝ → ℝ := fun x => Real.arccos (r * Real.cos x) with hA
  have dA : ∀ x, HasDerivAt A (r * Real.sin x / S x) x := fun x => by
    have h := (Real.hasDerivAt_arccos (hb x).1.ne' (hb x).2.ne).comp x
      ((Real.hasDerivAt_cos x).const_mul r)
    refine h.congr_deriv ?_
    simp only [hS]; ring
  have dS : ∀ x, HasDerivAt S (r ^ 2 * Real.cos x * Real.sin x / S x) x := fun x => by
    have h := ((((Real.hasDerivAt_cos x).const_mul r).pow 2).const_sub 1).sqrt
      (by linarith [hr x] : (1 : ℝ) - (r * Real.cos x) ^ 2 ≠ 0)
    refine h.congr_deriv ?_
    show -(((2 : ℕ) : ℝ) * (r * Real.cos x) ^ (2 - 1) * (r * -Real.sin x)) / (2 * S x) = _
    push_cast
    field_simp
  set H : ℝ → ℝ := fun x => A x ^ 2 - c * x ^ 2 with hH
  set H' : ℝ → ℝ := fun x => 2 * A x * (r * Real.sin x / S x) - 2 * c * x with hH'
  have dH : ∀ x, HasDerivAt H (H' x) x := fun x => by
    have h := ((dA x).pow 2).sub (((hasDerivAt_id x).pow 2).const_mul c)
    refine h.congr_deriv ?_
    simp only [hH', id]; push_cast; ring
  have dH' : ∀ x, HasDerivAt H' (2 * (r * Real.sin x / S x) ^ 2 +
      2 * A x * (r * Real.cos x * (1 - r ^ 2) / S x ^ 3) - 2 * c) x := fun x => by
    have hq := ((Real.hasDerivAt_sin x).const_mul r).div (dS x) (hS0 x).ne'
    have h := (((dA x).const_mul 2).mul hq).sub ((hasDerivAt_id x).const_mul (2 * c))
    refine h.congr_deriv ?_
    have e : (r * Real.cos x * S x - r * Real.sin x * (r ^ 2 * Real.cos x * Real.sin x / S x))
        / S x ^ 2 = r * Real.cos x * (1 - r ^ 2) / S x ^ 3 := by
      have h0 := (hS0 x).ne'
      have h3 := hS2 x
      have h4 := Real.sin_sq_add_cos_sq x
      have e1 : r * Real.cos x * S x - r * Real.sin x * (r ^ 2 * Real.cos x * Real.sin x / S x) =
          r * Real.cos x * (S x ^ 2 - r ^ 2 * Real.sin x ^ 2) / S x := by field_simp
      have e2 : S x ^ 2 - r ^ 2 * Real.sin x ^ 2 = 1 - r ^ 2 := by
        rw [h3]; linear_combination (-(r ^ 2)) * h4
      rw [e1, e2]; field_simp
    rw [e, Pi.div_apply]; ring
  have neg : ∀ x, 2 * (r * Real.sin x / S x) ^ 2 +
      2 * A x * (r * Real.cos x * (1 - r ^ 2) / S x ^ 3) - 2 * c ≤ 0 := fun x => by
    have hs : Real.sin (A x) = S x := by simp only [hA, hS, Real.sin_arccos]
    have hcs : Real.cos (A x) = r * Real.cos x :=
      Real.cos_arccos (hb x).1.le (hb x).2.le
    have hk := cot_bound (Real.arccos_nonneg (r * Real.cos x)) (Real.arccos_le_pi _)
    change A x * Real.cos (A x) ≤ Real.sin (A x) * (1 - Real.sin (A x) ^ 2 / 3) at hk
    rw [hs, hcs] at hk
    have hS := hS0 x
    have hq : 0 < 1 - r ^ 2 := by nlinarith
    have e : 2 * (r * Real.sin x / S x) ^ 2 +
      2 * A x * (r * Real.cos x * (1 - r ^ 2) / S x ^ 3) - 2 * c =
      2 * (1 - r ^ 2) / S x ^ 3 * (A x * (r * Real.cos x) - S x * (1 - S x ^ 2 / 3)) := by
      have h3 := hS2 x
      have h4 := Real.sin_sq_add_cos_sq x
      have h5 : r ^ 2 * Real.sin x ^ 2 = S x ^ 2 - (1 - r ^ 2) := by
        rw [h3]; linear_combination r ^ 2 * h4
      rw [div_pow, mul_pow, h5, hc]
      field_simp
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hanti : Antitone H' := antitone_of_hasDerivAt_nonpos dH' neg
  have hconc : ConcaveOn ℝ univ H := by
    refine AntitoneOn.concaveOn_of_deriv convex_univ
      (fun x _ => (dH x).continuousAt.continuousWithinAt)
      (fun x _ => (dH x).differentiableAt.differentiableWithinAt) ?_
    have : deriv H = H' := funext fun x => (dH x).deriv
    rw [this]; exact hanti.antitoneOn _
  have := hconc.2 (mem_univ (v + s)) (mem_univ (v - s)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hH, hA] at this
  rw [show 1 / 2 * (v + s) + 1 / 2 * (v - s) = v by ring] at this
  nlinarith

/-! ## Semiconvex functions of an angle -/

/-- A continuous even function with second differences `≥ -κ s²`: moving outward costs at most the
increase of `κ θ²/2`. -/
theorem outward {φ : ℝ → ℝ} {κ : ℝ} (hc : Continuous φ) (he : ∀ t, φ (-t) = φ t)
    (h : ∀ t s, -(κ * s ^ 2) ≤ φ (t + s) + φ (t - s) - 2 * φ t) {a m : ℝ} (ha : 0 ≤ a)
    (ham : a ≤ m) : -(κ * (m ^ 2 - a ^ 2) / 2) ≤ φ m - φ a := by
  set ψ : ℝ → ℝ := fun t => φ t + κ * t ^ 2 / 2 with hψ
  have cψ : Continuous ψ := by fun_prop
  have hm : 0 ≤ m := ha.trans ham
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := -m) (b := m)).exists_isMaxOn
    ⟨0, by constructor <;> linarith⟩ cψ.continuousOn
  have mid : ∀ t s, 2 * ψ t ≤ ψ (t + s) + ψ (t - s) := fun t s => by
    have := h t s; simp only [hψ]; nlinarith
  have hend : ψ x ≤ ψ m := by
    rcases le_total 0 x with h0 | h0
    · have h1 := mid x (m - x)
      have h2 := hmax (show x - (m - x) ∈ Icc (-m) m by constructor <;> linarith [hx.2])
      rw [show x + (m - x) = m by ring] at h1
      simp only [mem_setOf_eq] at h2
      linarith
    · have h1 := mid x (m + x)
      have h2 := hmax (show x + (m + x) ∈ Icc (-m) m by constructor <;> linarith [hx.1])
      rw [show x - (m + x) = -m by ring] at h1
      have h3 : ψ (-m) = ψ m := by simp only [hψ, he, neg_sq]
      simp only [mem_setOf_eq] at h2
      linarith
  have h4 := hmax (show a ∈ Icc (-m) m by constructor <;> linarith)
  simp only [mem_setOf_eq] at h4
  have : ψ a ≤ ψ m := h4.trans hend
  simp only [hψ] at this
  linarith

/-- Three angles: the second difference of `φ` is controlled by that of `θ²`. -/
theorem three_angles {φ : ℝ → ℝ} {κ : ℝ} (hc : Continuous φ) (he : ∀ t, φ (-t) = φ t)
    (h : ∀ t s, -(κ * s ^ 2) ≤ φ (t + s) + φ (t - s) - 2 * φ t) {a p q : ℝ} (ha : 0 ≤ a)
    (hm : 2 * a ≤ p + q) :
    -(κ * (p ^ 2 + q ^ 2 - 2 * a ^ 2) / 2) ≤ φ p + φ q - 2 * φ a := by
  have h1 := h ((p + q) / 2) ((p - q) / 2)
  have h2 := outward hc he h ha (show a ≤ (p + q) / 2 by linarith)
  rw [show (p + q) / 2 + (p - q) / 2 = p by ring, show (p + q) / 2 - (p - q) / 2 = q by ring] at h1
  nlinarith

/-- **The refined second difference.** `φ` even, `2π`-periodic, second differences `≥ -κ s²`.
Along a rotation at distance `r = |x₀₀|` the constant improves to `κ (1 - (1 - r²)/3)`. -/
theorem refined {φ : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hc : Continuous φ) (he : ∀ t, φ (-t) = φ t)
    (hp : ∀ t, φ (t + 2 * Real.pi) = φ t)
    (h : ∀ t s, -(κ * s ^ 2) ≤ φ (t + s) + φ (t - s) - 2 * φ t) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (v s : ℝ) : -(κ * s ^ 2 * (1 - (1 - r ^ 2) / 3)) ≤
      φ (Real.arccos (r * Real.cos (v + s))) + φ (Real.arccos (r * Real.cos (v - s)))
        - 2 * φ (Real.arccos (r * Real.cos v)) := by
  set p := Real.arccos (r * Real.cos (v + s))
  set q := Real.arccos (r * Real.cos (v - s))
  set a := Real.arccos (r * Real.cos v)
  rcases le_total (2 * a) (p + q) with hm | hm
  · have h2 := three_angles hc he h (Real.arccos_nonneg _) hm
    have h3 := mul_le_mul_of_nonneg_left (arccos_sq_second_diff h0 h1 v s) hκ
    change κ * (p ^ 2 + q ^ 2 - 2 * a ^ 2) ≤ _ at h3
    nlinarith
  · set χ : ℝ → ℝ := fun t => φ (t + Real.pi) with hχ
    have he' : ∀ t, χ (-t) = χ t := fun t => by
      simp only [hχ]
      rw [← he, ← hp]; ring_nf
    have h' : ∀ t s, -(κ * s ^ 2) ≤ χ (t + s) + χ (t - s) - 2 * χ t := fun t s => by
      have := h (t + Real.pi) s
      simp only [hχ]
      rw [show t + s + Real.pi = t + Real.pi + s by ring,
        show t - s + Real.pi = t + Real.pi - s by ring]
      exact this
    have eχ : ∀ x, χ (Real.pi - x) = φ x := fun x => by
      simp only [hχ]
      rw [← he x, ← hp (-x)]; ring_nf
    have h2 := three_angles (a := Real.pi - a) (p := Real.pi - p) (q := Real.pi - q)
      (by fun_prop) he' h' (by linarith [Real.arccos_le_pi (r * Real.cos v)]) (by linarith)
    rw [eχ, eχ, eχ] at h2
    have h3 := mul_le_mul_of_nonneg_left (arccos_sq_second_diff h0 h1 (v + Real.pi) s) hκ
    have e : ∀ x, Real.arccos (r * Real.cos (x + Real.pi)) = Real.pi - Real.arccos (r * Real.cos x) :=
      fun x => by rw [Real.cos_add_pi, mul_neg, Real.arccos_neg]
    rw [show v + Real.pi + s = v + s + Real.pi by ring,
      show v + Real.pi - s = v - s + Real.pi by ring, e, e, e] at h3
    change κ * ((Real.pi - p) ^ 2 + (Real.pi - q) ^ 2 - 2 * (Real.pi - a) ^ 2) ≤ _ at h3
    nlinarith

end YangMills.TrackBE
