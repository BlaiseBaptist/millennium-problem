import MassGap.WindingCheck

/-! # The error of `flat_cost_local` has the form that `Winding` needs

`translation/locality/FlatLocality.lean` bounds the difference of the vacuum constants on two tori by
`k ((1 - g) ^ (N + 1) / g) + 2 γ exp (-(a (r - 2 B) / (4 B + 2)))`, for every `N`, `r` allowed by the side of
the smaller torus. With side `period q · den m` and `4 B + 2 ≤ K √(den m)` (in the source `B` is of order
`log² hatBeta`) the best `N`, `r` give `A exp (-(c · period q · √(den m)))`, the error accepted by
`Winding.of_exp`. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills.Locality

/-- The two exponential errors, with a common rate. -/
theorem error_exp {k g γ a x : ℝ} {B N r : ℕ} (hk : 0 ≤ k) (hg : 0 < g) (hg1 : g ≤ 1) (hγ : 0 ≤ γ)
    (ha : 0 ≤ a) (hN : x ≤ g * ((N : ℝ) + 1)) (hr : x * (4 * B + 2) ≤ a * r) :
    k * ((1 - g) ^ (N + 1) / g) + 2 * γ * Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) ≤
      (k / g + 2 * γ * Real.exp (a / 2)) * Real.exp (-x) := by
  have h1 : (1 - g) ^ (N + 1) ≤ Real.exp (-x) := by
    refine (pow_le_pow_left₀ (sub_nonneg.2 hg1) (Real.one_sub_le_exp_neg g) _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) ≤ Real.exp (a / 2) * Real.exp (-x) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (0 : ℝ) < 4 * B + 2 := by positivity
    have h4 : x - a / 2 ≤ a * (((r : ℝ) - 2 * B) / (4 * B + 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ h3]
      nlinarith
    linarith
  calc _ ≤ k * (Real.exp (-x) / g) + 2 * γ * (Real.exp (a / 2) * Real.exp (-x)) := by gcongr
    _ = _ := by ring

/-- **Choice of the order and of the radius.** Both restrictions of the source are met, and the error is
exponential in `period · √den`. -/
theorem winding_form {g : GaugeGroup} (C : WilsonFamily g) {q m B : ℕ} {k gap γ a K : ℝ} (hk : 0 ≤ k)
    (hg : 0 < gap) (hg1 : gap ≤ 1) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hB : 0 < B) (hK : 0 < K)
    (hBK : 4 * (B : ℝ) + 2 ≤ K * Real.sqrt (C.den m)) {s : ℕ}
    (hs : (s : ℝ) = ((C.period q : ℕ) : ℝ) * C.den m) (hbig : 20 * B + 22 ≤ s) :
    ∃ N r : ℕ, 10 * (N + 1) * B + 10 < s ∧ 4 * r < s ∧
      k * ((1 - gap) ^ (N + 1) / gap) +
          2 * γ * Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) ≤
        (k / gap + 2 * γ * Real.exp (a / 2)) *
          Real.exp (-(min (a / 8) (gap / 5) / K * ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m))) := by
  have hd := C.den_pos m
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hs' : (20 : ℝ) * B + 22 ≤ s := by exact_mod_cast hbig
  set y : ℝ := ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m) with hy
  have hy0 : 0 ≤ y := by positivity
  -- the side, divided by the size of a native ball, is at least `y / K`
  have h1 : y / K * (4 * B + 2) ≤ s := by
    have h2 : y / K * (4 * B + 2) ≤ y / K * (K * Real.sqrt (C.den m)) :=
      mul_le_mul_of_nonneg_left hBK (by positivity)
    refine h2.trans_eq ?_
    rw [hs, hy]
    have h3 := Real.mul_self_sqrt hd.le
    have h4 : ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m) / K * (K * Real.sqrt (C.den m)) =
        ((C.period q : ℕ) : ℝ) * (Real.sqrt (C.den m) * Real.sqrt (C.den m)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hK.ne']; ring
    rw [h4, h3]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N + 1 = (s - 11) / (10 * B) := by
    have : 1 ≤ (s - 11) / (10 * B) := (Nat.one_le_div_iff (by omega)).2 (by omega)
    exact ⟨(s - 11) / (10 * B) - 1, by omega⟩
  have hN1 : (N + 1) * (10 * B) ≤ s - 11 := hN ▸ Nat.div_mul_le_self _ _
  have hN2 : s - 11 < (N + 1 + 1) * (10 * B) := by
    have := Nat.lt_div_mul_add (a := s - 11) (b := 10 * B) (by omega)
    rw [hN, add_mul, one_mul]; exact this
  have hN3 : (s : ℝ) < ((N : ℝ) + 2) * (10 * B) + 11 := by
    have : s < (N + 1 + 1) * (10 * B) + 11 := by omega
    have h : (s : ℝ) < ((N : ℝ) + 1 + 1) * (10 * B) + 11 := by exact_mod_cast this
    linarith
  have hr1 : (s : ℝ) ≤ 4 * (((s - 1) / 4 : ℕ) : ℝ) + 4 := by
    have : s ≤ 4 * ((s - 1) / 4) + 4 := by omega
    exact_mod_cast this
  refine ⟨N, (s - 1) / 4, ?_, by omega, ?_⟩
  · have : 10 * (N + 1) * B = (N + 1) * (10 * B) := by ring
    omega
  have hc1 : min (a / 8) (gap / 5) ≤ a / 8 := min_le_left _ _
  have hc2 : min (a / 8) (gap / 5) ≤ gap / 5 := min_le_right _ _
  have hz : 0 ≤ y / K := by positivity
  rw [show min (a / 8) (gap / 5) / K * ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m) =
    min (a / 8) (gap / 5) * (y / K) by rw [hy]; ring]
  refine error_exp hk hg hg1 hγ ha ?_ ?_
  · have h5 : y / K ≤ 5 * ((N : ℝ) + 1) := by
      have h6 : y / K * (4 * B) ≤ 5 * ((N : ℝ) + 1) * (4 * B) := by
        nlinarith
      exact le_of_mul_le_mul_right h6 (by positivity)
    calc _ ≤ gap / 5 * (y / K) := mul_le_mul_of_nonneg_right hc2 hz
      _ ≤ gap / 5 * (5 * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  · calc _ ≤ a / 8 * (y / K) * (4 * B + 2) := by gcongr
      _ = a / 8 * (y / K * (4 * B + 2)) := by ring
      _ ≤ a / 8 * s := by gcongr
      _ ≤ a / 8 * (8 * (((s - 1) / 4 : ℕ) : ℝ)) := by gcongr; linarith
      _ = _ := by ring

end YangMills.Locality
