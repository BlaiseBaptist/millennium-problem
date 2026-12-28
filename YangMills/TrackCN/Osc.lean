import YangMills.TrackF.Positivity
import YangMills.TrackBE.Gain
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Track CN, part 1: two sides from the curvature at the identity

`Curv` bounds `log f` from one side. For a weight with nonnegative character coefficients (`Nn f`) the curvature at the identity
controls the WHOLE weight with the constant of the lowest character:

* `drop_le`: `f 1 - f x ≤ 2 κ f 1` for every `x`, if `f` has width `κ`. (Track ES: `log f` drops by at most `κ π²/2`.)
* `le_one_val`: `f x ≤ f 1`.
* `nn_convPow_odd`: an even number of convolution factors makes the coefficients nonnegative, whatever the class function is.
  So every weight after one step at `b = 2` is `Nn`, for real powers too.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open Polynomial (Chebyshev.U Chebyshev.T)
open scoped NNReal

noncomputable section

namespace YangMills.TrackCN

open YangMills.TrackF YangMills.TrackBE

/-! ## One character -/

theorem U_le {c : ℝ} (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (Chebyshev.U ℝ n).eval c ≤ (n + 1) * c := by
  induction n, hn using Nat.le_induction with
  | base => simp; linarith
  | succ n hn ih =>
    have hT : (Chebyshev.T ℝ ((n : ℤ) + 1)).eval c ≤ 1 := by
      rw [← Real.cos_arccos (by linarith : -1 ≤ c) h1, Polynomial.Chebyshev.T_real_cos]
      exact Real.cos_le_one _
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, Polynomial.Chebyshev.U_eq_X_mul_U_add_T, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]
    push_cast
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ c)
    have h3 : 0 ≤ (1 - c) * ((n + 1) * c - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem chi_gap (n : ℕ) (x : S2) {s : ℝ} (hs : 1 / 2 ≤ Real.cos s) :
    (chi n 1 - chi n x) * (1 - Real.cos s) ≤ 2 * (chi n 1 - chi n (γsu2 s)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [chi_zero]
  · have h1 := U_le hs (Real.cos_le_one s) hn
    have h2 : chi n (γsu2 s) ≤ (n + 1) * Real.cos s := by unfold chi; rw [ht_torus]; exact h1
    have h3 := (abs_le.1 (abs_chi_le n x)).1
    have h4 := mul_le_mul_of_nonneg_right (show chi n 1 - chi n x ≤ 2 * (n + 1) by
      rw [chi_at_one]; linarith) (sub_nonneg.2 (Real.cos_le_one s))
    rw [chi_at_one] at h4 ⊢
    linarith

theorem cone_gap {g : S2 → ℝ} (hg : g ∈ cone) (x : S2) {s : ℝ} (hs : 1 / 2 ≤ Real.cos s) :
    (g 1 - g x) * (1 - Real.cos s) ≤ 2 * (g 1 - g (γsu2 s)) ∧ g x ≤ g 1 := by
  induction hg using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨chi_gap n x hs, ?_⟩
    rw [chi_at_one]; exact (abs_le.1 (abs_chi_le n x)).2
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply]
    exact ⟨by linarith [hf.1, hg.1], add_le_add hf.2 hg.2⟩
  | smul a f _ hf =>
    have e : ∀ y, (a • f) y = (a : ℝ) * f y := fun _ => rfl
    simp only [e]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hf.1 a.2], mul_le_mul_of_nonneg_left hf.2 a.2⟩

/-! ## Weights with nonnegative coefficients -/

theorem le_one_val {f : S2 → ℝ} (hf : Nn f) (x : S2) : f x ≤ f 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := hf.2 (ε / 2) (half_pos hε)
  have h1 := (cone_gap hg x (s := 0) (by norm_num)).2
  linarith [(abs_le.1 (h x)).2, (abs_le.1 (h 1)).1]

theorem nn_gap {f : S2 → ℝ} (hf : Nn f) (x : S2) {s : ℝ} (hs : 1 / 2 ≤ Real.cos s) :
    (f 1 - f x) * (1 - Real.cos s) ≤ 2 * (f 1 - f (γsu2 s)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := hf.2 (ε / 6) (by positivity)
  have h1 := (cone_gap hg x hs).1
  have h2 := Real.cos_le_one s
  have a := abs_le.1 (h 1); have b := abs_le.1 (h x); have c := abs_le.1 (h (γsu2 s))
  have h3 : (f 1 - f x - (g 1 - g x)) * (1 - Real.cos s) ≤ (ε / 3) * 1 :=
    mul_le_mul (by linarith [a.2, b.1]) (by linarith) (by linarith) (by positivity)
  nlinarith [a.1, c.2]

/-- **The whole drop of a weight with nonnegative coefficients is at most `2 κ`**, relative to the value at the identity. -/
theorem drop_le {f : S2 → ℝ} {κ : ℝ} (hf : Nn f) (hf0 : ∀ x, 0 < f x) (C : Curv torusSU2 f κ) (x : S2) :
    f 1 - f x ≤ 2 * κ * f 1 := by
  have h1 := hf0 1
  have hγ : γsu2 0 = 1 := by
    have := γ_add 0 0
    rw [add_zero] at this; exact left_eq_mul.1 this
  have main : ∀ s : ℝ, 0 < s → s ≤ 1 → (f 1 - f x) * (1 / 2 - 5 / 96 * s ^ 2) ≤ κ * f 1 := by
    intro s hs hs1
    have hb := abs_le.1 (Real.cos_bound (abs_le.2 ⟨by linarith, hs1⟩))
    rw [abs_of_pos hs] at hb
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    have hs4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    have hc : 1 / 2 ≤ Real.cos s ∨ Real.cos s < 1 / 2 := le_or_gt _ _
    have hc' : 1 / 2 - 5 / 96 ≤ Real.cos s := by nlinarith [hb.1]
    have hc1 : 1 / 2 ≤ Real.cos s := by
      have : Real.cos (Real.pi / 3) ≤ Real.cos s :=
        Real.cos_le_cos_of_nonneg_of_le_pi hs.le (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
      rwa [Real.cos_pi_div_three] at this
    have g1 := nn_gap hf x hc1
    have g2 := nn_gap hf x (s := -s) (by rwa [Real.cos_neg])
    rw [Real.cos_neg] at g2
    set p := f (γsu2 s) with hp
    set q := f (γsu2 (-s)) with hq
    have hp0 : 0 < p := hf0 _
    have hq0 : 0 < q := hf0 _
    have hC := C 1 s 1
    have e1 : ∀ r, (1 : S2) * torusSU2.γ r * 1⁻¹ * 1 = γsu2 r := fun r => by
      show (1 : S2) * γsu2 r * 1⁻¹ * 1 = γsu2 r
      group
    rw [e1, e1] at hC
    -- `log p ≤ p / f 1 - 1 + log (f 1)`
    have l : ∀ r : ℝ, 0 < r → Real.log r - Real.log (f 1) ≤ r / f 1 - 1 := fun r hr => by
      rw [← Real.log_div hr.ne' h1.ne']; exact Real.log_le_sub_one_of_pos (div_pos hr h1)
    have l1 := l p hp0
    have l2 := l q hq0
    have h5 : -(κ * s ^ 2) ≤ (p + q) / f 1 - 2 := by
      rw [add_div]; linarith
    have h6 : 2 * f 1 - (p + q) ≤ κ * s ^ 2 * f 1 := by
      have := mul_le_mul_of_nonneg_right h5 h1.le
      rw [sub_mul, div_mul_cancel₀ _ h1.ne'] at this
      linarith
    have h7 : (f 1 - f x) * (1 - Real.cos s) ≤ κ * s ^ 2 * f 1 := by linarith
    have h8 : 0 ≤ f 1 - f x := sub_nonneg.2 (le_one_val hf x)
    have h9 : s ^ 2 * (1 / 2 - 5 / 96 * s ^ 2) ≤ 1 - Real.cos s := by nlinarith [hb.2]
    have h10 := (mul_le_mul_of_nonneg_left h9 h8).trans h7
    have hs0 : 0 < s ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hs0
    nlinarith
  have ht : Tendsto (fun s : ℝ => (f 1 - f x) * (1 / 2 - 5 / 96 * s ^ 2)) (𝓝[>] 0) (𝓝 ((f 1 - f x) * (1 / 2 - 5 / 96 * 0 ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (f 1 - f x) * (1 / 2 - 5 / 96 * s ^ 2) ≤ κ * f 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact main s hs.1 hs.2
  have := le_of_tendsto ht hev
  linarith

end YangMills.TrackCN

#print axioms YangMills.TrackCN.drop_le
