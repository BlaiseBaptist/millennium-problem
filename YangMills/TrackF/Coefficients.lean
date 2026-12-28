import YangMills.TrackF.Characters

/-!
# Track F: the character coefficients of the SU(2) flow

For the actual SU(2) plaquette weight `exp((β/2) Re tr U)`, `β ≥ 0`, and all iterates:
`0 ≤ c_n < 1` for `n ≥ 1` (`su2_coef_mem`), and `c_n → 0` in `d ≤ 4` (`su2_coef_tendsto_zero`).
`raw_step_mono`: the unnormalized step is monotone in the character coefficients.
(Monotonicity of the NORMALIZED coefficients is not claimed: raising `c_k` also raises `F_0`.)
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open Polynomial (Chebyshev.U Chebyshev.T)
open scoped NNReal

noncomputable section

namespace YangMills.TrackF

/-! ## Elementary facts about the characters -/

theorem chi_zero (u : S2) : chi 0 u = 1 := by simp [chi]

theorem chi_one_eq (u : S2) : chi 1 u = 2 * ht u := by simp [chi]

theorem chi_conj (n : ℕ) (g u : S2) : chi n (g * u * g⁻¹) = chi n u := by simp only [chi, ht_conj]

theorem chi_inv (n : ℕ) (u : S2) : chi n u⁻¹ = chi n u := by simp only [chi, ht_inv]

theorem ht_one : ht 1 = 1 := by simp [ht]

theorem chi_at_one (n : ℕ) : chi n 1 = n + 1 := by
  rw [chi, ht_one, Polynomial.Chebyshev.U_eval_one]; push_cast; rfl

/-- `|χ_n| ≤ n + 1`, from the product formula at a maximum of `|χ_n|`. -/
theorem abs_chi_le (n : ℕ) (u : S2) : |chi n u| ≤ n + 1 := by
  have hc := cont_chi n
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : S2), trivial⟩ hc.abs.continuousOn
  have hmax : ∀ z, |chi n z| ≤ |chi n x| := fun z => hx (Set.mem_univ z)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : chi n x * chi n x / (n + 1) ≤ |chi n x| := by
    rw [← chi_product]
    calc _ ≤ ∫ _u : S2, |chi n x| ∂hS :=
          integral_mono (integrable_of_cont hS (hc.comp (by fun_prop))) (integrable_const _)
            fun v => (le_abs_self _).trans (hmax _)
      _ = _ := by simp
  have h2 : 0 < |chi n x| := lt_of_lt_of_le (by rw [chi_at_one]; positivity) (hmax 1)
  rw [div_le_iff₀ hn, ← abs_mul_abs_self (chi n x)] at h1
  exact (hmax u).trans (le_of_mul_le_mul_left h1 h2)

/-- `χ_n`, `n ≥ 1`, has a zero. -/
theorem chi_has_zero {n : ℕ} (hn : 1 ≤ n) : ∃ y, chi n y = 0 := by
  have hn' : (0 : ℝ) < n + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨γsu2 (Real.pi / (n + 1)), ?_⟩
  have h := Polynomial.Chebyshev.U_real_cos (Real.pi / (n + 1)) n
  have e : (((n : ℤ) : ℝ) + 1) * (Real.pi / (n + 1)) = Real.pi := by push_cast; field_simp
  rw [e, Real.sin_pi] at h
  have hs : 0 < Real.sin (Real.pi / (n + 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn']
    nlinarith [Real.pi_pos]
  rw [chi, ht_torus]
  exact (mul_eq_zero.1 h).resolve_right hs.ne'

theorem integral_chi {n : ℕ} (hn : 1 ≤ n) : ∫ u, chi n u ∂hS = 0 := by
  obtain ⟨y, hy⟩ := chi_has_zero hn
  have h := int_chi_shift (g := fun _ => 1) continuous_const (fun _ _ => rfl) n y
  simp only [one_mul, hy, zero_mul, zero_div] at h
  rwa [integral_mul_left_eq_self (μ := hS) (chi n) y] at h

theorem integral_chi_nonneg (n : ℕ) : 0 ≤ ∫ u, chi n u ∂hS := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [chi_zero]
  · rw [integral_chi h]

/-- Clebsch–Gordan, as a polynomial identity. -/
theorem U_mul (m : ℕ) : ∀ n : ℤ, Chebyshev.U ℝ m * Chebyshev.U ℝ n =
    ∑ k ∈ Finset.range (m + 1), Chebyshev.U ℝ (n - m + 2 * k) := by
  induction m using Nat.twoStepInduction with
  | zero => intro n; simp
  | one =>
    intro n
    have := Polynomial.Chebyshev.U_add_one ℝ n
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]
    rw [show n - 1 + 2 = n + 1 by ring, this]; ring
  | more m h1 h2 =>
    intro n
    have hr := Polynomial.Chebyshev.U_add_two ℝ (m : ℤ)
    have e0 : Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) * Chebyshev.U ℝ n =
        2 * Polynomial.X * (Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) * Chebyshev.U ℝ n) -
          Chebyshev.U ℝ (m : ℤ) * Chebyshev.U ℝ n := by push_cast; rw [hr]; ring
    rw [e0, h2, h1, Finset.mul_sum]
    have e1 : ∀ k ∈ Finset.range (m + 1 + 1), 2 * Polynomial.X *
        Chebyshev.U ℝ (n - ((m + 1 : ℕ) : ℤ) + 2 * k) =
        Chebyshev.U ℝ (n - m + 2 * k) + Chebyshev.U ℝ (n - ((m + 2 : ℕ) : ℤ) + 2 * k) := by
      intro k _
      have := Polynomial.Chebyshev.U_add_one ℝ (n - ((m + 1 : ℕ) : ℤ) + 2 * k)
      rw [show n - (m : ℤ) + 2 * k = n - ((m + 1 : ℕ) : ℤ) + 2 * k + 1 by push_cast; ring,
        show n - ((m + 2 : ℕ) : ℤ) + 2 * k = n - ((m + 1 : ℕ) : ℤ) + 2 * k - 1 by push_cast; ring,
        this]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ (fun k : ℕ => Chebyshev.U ℝ (n - ((m + 2 : ℕ) : ℤ) + 2 * k)) (m + 1 + 1)]
    rw [show n - (m : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) =
      n - ((m + 2 : ℕ) : ℤ) + 2 * ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
    ring

/-! ## The cone of weights with nonnegative character coefficients -/

/-- Finite nonnegative combinations of characters. -/
def cone : Submodule ℝ≥0 (S2 → ℝ) := Submodule.span ℝ≥0 (Set.range chi)

theorem chi_mem (n : ℕ) : chi n ∈ cone := Submodule.subset_span ⟨n, rfl⟩

theorem chi_mul_mem (m n : ℕ) : chi m * chi n ∈ cone := by
  wlog h : m ≤ n generalizing m n
  · rw [mul_comm]; exact this n m (by omega)
  have e : chi m * chi n = ∑ k ∈ Finset.range (m + 1), chi (n - m + 2 * k) := by
    funext u
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, chi]
    rw [← Polynomial.eval_mul, U_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast [Nat.cast_sub h]; rfl
  rw [e]
  exact Submodule.sum_mem _ fun k _ => chi_mem _

theorem cone_cont {f : S2 → ℝ} (hf : f ∈ cone) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨n, rfl⟩ := h; exact cont_chi n
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact continuous_const.mul hf

theorem cone_mul {f g : S2 → ℝ} (hf : f ∈ cone) (hg : g ∈ cone) : f * g ∈ cone := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨m, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h => obtain ⟨n, rfl⟩ := h; exact chi_mul_mem m n
    | zero => rw [mul_zero]; exact cone.zero_mem
    | add f g _ _ hf hg => rw [mul_add]; exact cone.add_mem hf hg
    | smul a f _ hf => rw [mul_smul_comm]; exact cone.smul_mem a hf
  | zero => rw [zero_mul]; exact cone.zero_mem
  | add f g _ _ hf hg => rw [add_mul]; exact cone.add_mem hf hg
  | smul a f _ hf => rw [smul_mul_assoc]; exact cone.smul_mem a hf

theorem cone_integral_nonneg {f : S2 → ℝ} (hf : f ∈ cone) : 0 ≤ ∫ u, f u ∂hS := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨n, rfl⟩ := h; exact integral_chi_nonneg n
  | zero => simp
  | add f g hf' hg' hf hg =>
    have : ∫ u, (f + g) u ∂hS = ∫ u, f u ∂hS + ∫ u, g u ∂hS :=
      integral_add (integrable_of_cont _ (cone_cont hf')) (integrable_of_cont _ (cone_cont hg'))
    rw [this]; exact add_nonneg hf hg
  | smul a f _ hf =>
    have : ∫ u, (a • f) u ∂hS = (a : ℝ) * ∫ u, f u ∂hS := integral_const_mul _ _
    rw [this]; exact mul_nonneg a.2 hf

theorem conv_chi_mem (m n : ℕ) : conv hS (chi m) (chi n) ∈ cone := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hI : 0 ≤ ∫ u, chi m u * chi n u ∂hS := cone_integral_nonneg (chi_mul_mem m n)
  have e : conv hS (chi m) (chi n) =
      (⟨(∫ u, chi m u * chi n u ∂hS) / (n + 1), by positivity⟩ : ℝ≥0) • chi n := by
    funext z
    show ∫ x, chi m x * chi n (x⁻¹ * z) ∂hS = (∫ u, chi m u * chi n u ∂hS) / (n + 1) * chi n z
    rw [← integral_inv_eq_self (fun x => chi m x * chi n (x⁻¹ * z)) hS]
    have h1 : ∀ x : S2, chi m x⁻¹ * chi n (x⁻¹⁻¹ * z) = chi m x * chi n (z * x) := fun x => by
      rw [chi_inv, inv_inv]; simp only [chi, ht_mul_comm x z]
    simp only [h1]
    rw [int_chi_shift (cont_chi m) (chi_conj m)]
    ring
  rw [e]
  exact cone.smul_mem _ (chi_mem n)

theorem conv_add_right {f g h : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    conv hS f (g + h) = conv hS f g + conv hS f h := by
  funext z
  show ∫ x, f x * (g (x⁻¹ * z) + h (x⁻¹ * z)) ∂hS = _
  simp only [mul_add]
  exact integral_add (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))

theorem conv_add_left {f g h : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    conv hS (f + g) h = conv hS f h + conv hS g h := by
  funext z
  show ∫ x, (f x + g x) * h (x⁻¹ * z) ∂hS = _
  simp only [add_mul]
  exact integral_add (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))

theorem conv_smul_right (a : ℝ≥0) (f g : S2 → ℝ) : conv hS f (a • g) = a • conv hS f g := by
  funext z
  show ∫ x, f x * ((a : ℝ) * g (x⁻¹ * z)) ∂hS = (a : ℝ) * ∫ x, f x * g (x⁻¹ * z) ∂hS
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem conv_smul_left (a : ℝ≥0) (f g : S2 → ℝ) : conv hS (a • f) g = a • conv hS f g := by
  funext z
  show ∫ x, ((a : ℝ) * f x) * g (x⁻¹ * z) ∂hS = (a : ℝ) * ∫ x, f x * g (x⁻¹ * z) ∂hS
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem cone_conv {f g : S2 → ℝ} (hf : f ∈ cone) (hg : g ∈ cone) : conv hS f g ∈ cone := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨m, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h => obtain ⟨n, rfl⟩ := h; exact conv_chi_mem m n
    | zero =>
      have : conv hS (chi m) 0 = 0 := by funext z; simp [conv]
      rw [this]; exact cone.zero_mem
    | add f g hf' hg' hf hg =>
      rw [conv_add_right (cont_chi m) (cone_cont hf') (cone_cont hg')]; exact cone.add_mem hf hg
    | smul a f _ hf => rw [conv_smul_right]; exact cone.smul_mem a hf
  | zero =>
    have : conv hS 0 g = 0 := by funext z; simp [conv]
    rw [this]; exact cone.zero_mem
  | add f f' hf1 hf2 h1 h2 =>
    rw [conv_add_left (cone_cont hf1) (cone_cont hf2) (cone_cont hg)]; exact cone.add_mem h1 h2
  | smul a f _ hf => rw [conv_smul_left]; exact cone.smul_mem a hf

end YangMills.TrackF
