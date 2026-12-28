import YangMills.TrackCA.Sens

/-!
# Track SC (1): the constant `1/4` for fields up to `|a|² ≤ 9/2`

`cov_lip` is Track CA's `cov_lip` with `|a|² ≤ 9/2` in place of `|a|² ≤ 4`. The field through the
ball and the proof are Track CA's; only the Taylor constants and the final certificate change.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace ContDiff

noncomputable section

namespace YangMills.TrackSC

open TrackD
open TrackCA (al ga bb evn dens norm_field_sq hasDerivAt_flux hasDerivAt_mass Z_ge' exists_ext
  exists_smooth mom_06 mom_08)

theorem cosh_le {y : ℝ} (hy : y ^ 2 ≤ 9 / 2) :
    Real.cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 660 := by
  -- the tail is dominated by a geometric series of ratio `y²/56`
  set x := y ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg y
  have hs := Real.hasSum_cosh y
  have hr : x / 56 < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hx0 (by norm_num : (0:ℝ) ≤ 56)) hr).mul_left
    (x ^ 3 / 720)
  have htail := (hasSum_nat_add_iff' 3).2 hs
  have hle := hasSum_le (fun n => ?_) htail hg
  · norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    have e : (1 - x / 56)⁻¹ ≤ 720 / 660 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have h3 := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ x ^ 3 / 720)
    have e4 : y ^ 4 = x ^ 2 := by rw [hx]; ring
    have e6 : y ^ 6 = x ^ 3 := by rw [hx]; ring
    rw [e4] at hle ⊢
    rw [e6]
    linarith
  · have hf : (720 : ℝ) * 56 ^ n ≤ ((2 * (n + 3)).factorial : ℝ) := by
      have : 720 * 56 ^ n ≤ (2 * (n + 3)).factorial := by
        induction n with
        | zero => decide
        | succ n ih =>
          rw [show 2 * (n + 1 + 3) = 2 * (n + 3) + 1 + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ, pow_succ]
          have h1 : 56 ≤ (2 * (n + 3) + 1 + 1) * (2 * (n + 3) + 1) := by nlinarith
          calc 720 * (56 ^ n * 56) = 56 * (720 * 56 ^ n) := by ring
            _ ≤ ((2 * (n + 3) + 1 + 1) * (2 * (n + 3) + 1)) * (2 * (n + 3)).factorial :=
              Nat.mul_le_mul h1 ih
            _ = _ := by ring
      exact_mod_cast this
    have e : x ^ 3 / 720 * (x / 56) ^ n = x ^ (n + 3) / (720 * 56 ^ n) := by
      rw [div_pow, pow_add]; field_simp
    rw [e, pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

theorem sinh_le {y : ℝ} (h0 : 0 ≤ y) (hy : y ^ 2 ≤ 9 / 2) :
    Real.sinh y ≤ y + y ^ 3 / 6 + y ^ 5 / 107 := by
  set x := y ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg y
  have hs := Real.hasSum_sinh y
  have hr : x / 42 < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hx0 (by norm_num : (0:ℝ) ≤ 42)) hr).mul_left
    (y ^ 5 / 120)
  have htail := (hasSum_nat_add_iff' 2).2 hs
  have hle := hasSum_le (fun n => ?_) htail hg
  · norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    have e : (1 - x / 42)⁻¹ ≤ 120 / 107 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have h3 := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ y ^ 5 / 120)
    linarith
  · have hf : (120 : ℝ) * 42 ^ n ≤ ((2 * (n + 2) + 1).factorial : ℝ) := by
      have : 120 * 42 ^ n ≤ (2 * (n + 2) + 1).factorial := by
        induction n with
        | zero => decide
        | succ n ih =>
          rw [show 2 * (n + 1 + 2) + 1 = 2 * (n + 2) + 1 + 1 + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ, pow_succ]
          have h1 : 42 ≤ (2 * (n + 2) + 1 + 1 + 1) * (2 * (n + 2) + 1 + 1) := by nlinarith
          calc 120 * (42 ^ n * 42) = 42 * (120 * 42 ^ n) := by ring
            _ ≤ ((2 * (n + 2) + 1 + 1 + 1) * (2 * (n + 2) + 1 + 1)) * (2 * (n + 2) + 1).factorial :=
              Nat.mul_le_mul h1 ih
            _ = _ := by ring
      exact_mod_cast this
    have e : y ^ 5 / 120 * (x / 42) ^ n = y ^ (2 * (n + 2) + 1) / (120 * 42 ^ n) := by
      rw [div_pow, hx, ← pow_mul, show 2 * (n + 2) + 1 = 5 + 2 * n by ring, pow_add]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

theorem mul_sinh_le {y : ℝ} (hy : y ^ 2 ≤ 9 / 2) :
    y * Real.sinh y ≤ y ^ 2 + y ^ 4 / 6 + y ^ 6 / 107 := by
  have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 9 / 2 →
      x * Real.sinh x ≤ x ^ 2 + x ^ 4 / 6 + x ^ 6 / 107 := by
    intro x h0 h2
    have := mul_le_mul_of_nonneg_left (sinh_le h0 h2) h0
    calc _ ≤ _ := this
      _ = _ := by ring
  rcases le_total 0 y with h | h
  · exact key y h hy
  · have := key (-y) (by linarith) (by rwa [neg_sq])
    rw [Real.sinh_neg] at this
    have e2 : (-y) ^ 2 = y ^ 2 := by ring
    have e4 : (-y) ^ 4 = y ^ 4 := by ring
    have e6 : (-y) ^ 6 = y ^ 6 := by ring
    rw [e2, e4, e6] at this
    linarith

/-- `|x (sinh y - y - y³/6)| ≤ (x² y⁴ + y⁶)/214`. -/
theorem mul_sinh_sub_le (x : ℝ) {y : ℝ} (hy : y ^ 2 ≤ 9 / 2) :
    |x * (Real.sinh y - y - y ^ 3 / 6)| ≤ (x ^ 2 * y ^ 4 + y ^ 6) / 214 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ 9 / 2 → |Real.sinh z - z - z ^ 3 / 6| ≤ z ^ 5 / 107 := by
    intro z h0 h2
    have h5 := pow_nonneg h0 5
    have h1 := sinh_le h0 h2
    have h3 : z + z ^ 3 / 6 ≤ Real.sinh z := by
      rcases h0.eq_or_lt with rfl | hp
      · simp
      · have := TrackD.le_mul_sinh z
        have h6 := pow_nonneg h0 6
        refine le_of_mul_le_mul_left ?_ hp
        calc z * (z + z ^ 3 / 6) = z ^ 2 + z ^ 4 / 6 := by ring
          _ ≤ _ := by linarith
    rw [abs_le]; constructor <;> linarith
  have h : |Real.sinh y - y - y ^ 3 / 6| ≤ |y| ^ 5 / 107 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact key y h hy
    · rw [abs_of_nonpos h]
      have := key (-y) (by linarith) (by rwa [neg_sq])
      rwa [Real.sinh_neg, show -Real.sinh y - -y - (-y) ^ 3 / 6 = -(Real.sinh y - y - y ^ 3 / 6) by ring,
        abs_neg] at this
  rw [abs_mul]
  have h2 := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  have e : |y| ^ 6 = y ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, pow_mul]
  have e4 : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul]
  have h3 := sq_nonneg (|x| * |y| ^ 2 - |y| ^ 3)
  have e2 : (|x| * |y| ^ 2 - |y| ^ 3) ^ 2 = x ^ 2 * y ^ 4 + y ^ 6 - 2 * (|x| * |y| ^ 5) := by
    rw [← sq_abs x, ← e, ← e4]; ring
  rw [e2] at h3
  linarith

/-- Bound for the spherical average of `dens · e^y`. -/
def rad (A c r : ℝ) : ℝ :=
  let K := 1 + c ^ 2 * ga r + c ^ 2 * (al A r ^ 2 * r ^ 2 + ga r ^ 2 * A) / 2 + bb A r * c ^ 2 / 2
  let L := 2 * bb A r
  let g := c ^ 2 * al A r * ga r
  K + r ^ 2 * (K / 2 + L + g) * (A / 4) + r ^ 4 * (K / 24 + L / 2 + g / 6) * (A ^ 2 / 8)
    + r ^ 6 * (K / 660 + L / 24 + r / 856 + g / 107) * (5 * A ^ 3 / 64)
    + r ^ 8 * (L / 660) * (7 * A ^ 4 / 128) + c * al A r * r ^ 2 * (c / 4)
    + c * al A r * r ^ 4 / 6 * (c * A / 8) + r ^ 5 * c ^ 2 / 856 * ((4 * c ^ 2 * A + A ^ 2) / 64)

theorem dens_even_le {A c r x y : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 9 / 2) (hc : c ^ 2 ≤ 9 / 2) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hy : y ^ 2 ≤ 9 / 2) :
    (dens A c r x y * Real.exp y + dens A c r (-x) (-y) * Real.exp (-y)) / 2
      ≤ evn A c r y * (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 660)
        + c * al A r * r * (x * (y + y ^ 3 / 6)) + r / 856 * (c ^ 2 * x ^ 2 * y ^ 4 + y ^ 6)
        + c ^ 2 * al A r * ga r * (y ^ 2 + y ^ 4 / 6 + y ^ 6 / 107) := by
  have hs1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hs0 := sq_nonneg r
  have hb : 0 ≤ bb A r := by unfold bb; apply div_nonneg (mul_nonneg hA0 (by linarith)); norm_num
  have hb1 : bb A r ≤ 9 / 64 := by unfold bb; nlinarith
  have eal : al A r = -1 / 4 + bb A r := rfl
  have h1 : al A r ≤ 0 := by rw [eal]; linarith
  have h1' : -(1 / 4) ≤ al A r := by rw [eal]; linarith
  have h2 : ga r ≤ 0 := by unfold ga; linarith
  have h2' : -(1 / 8) ≤ ga r := by unfold ga; linarith
  have hE : 0 ≤ evn A c r y := by
    unfold evn
    have t1 : -(9 / 16) ≤ c ^ 2 * ga r := by nlinarith [sq_nonneg c]
    have t2 : 0 ≤ c ^ 2 * (al A r ^ 2 * r ^ 2 + ga r ^ 2 * A) / 2 := by positivity
    have t3 : 0 ≤ bb A r * (c ^ 2 / 2 + 2 * y ^ 2) := by positivity
    linarith
  have hg : 0 ≤ c ^ 2 * al A r * ga r := by
    rw [mul_assoc]; exact mul_nonneg (sq_nonneg c) (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  have ee : evn A c r (-y) = evn A c r y := by unfold evn; ring
  have hC := Real.cosh_eq y
  have hS := Real.sinh_eq y
  have e : (dens A c r x y * Real.exp y + dens A c r (-x) (-y) * Real.exp (-y)) / 2
      = evn A c r y * Real.cosh y + c * al A r * r * (x * (y + y ^ 3 / 6))
        + al A r * r * ((c * x) * (Real.sinh y - y - y ^ 3 / 6))
        + c ^ 2 * al A r * ga r * (y * Real.sinh y) := by
    unfold dens; rw [ee, hC, hS]; ring
  rw [e]
  have b1 := mul_le_mul_of_nonneg_left (cosh_le hy) hE
  have b2 := mul_le_mul_of_nonneg_left (mul_sinh_le hy) hg
  have b3 : al A r * r * ((c * x) * (Real.sinh y - y - y ^ 3 / 6))
      ≤ r / 856 * (c ^ 2 * x ^ 2 * y ^ 4 + y ^ 6) := by
    have h := mul_sinh_sub_le (c * x) hy
    have h4 : |al A r * r| ≤ 1 / 4 * r := by
      rw [abs_mul, abs_of_nonneg hr0, abs_of_nonpos h1]
      exact mul_le_mul_of_nonneg_right (by linarith) hr0
    calc _ ≤ |al A r * r * ((c * x) * (Real.sinh y - y - y ^ 3 / 6))| := le_abs_self _
      _ ≤ (1 / 4 * r) * (((c * x) ^ 2 * y ^ 4 + y ^ 6) / 214) := by
          rw [abs_mul]; exact mul_le_mul h4 h (abs_nonneg _) (by positivity)
      _ = _ := by ring
  linarith

/-- **Spherical average of the density.** -/
theorem dens_moment {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 9 / 2) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ∫ U, dens (‖a‖ ^ 2) ⟪a, e⟫_ℝ r ⟪e, qt U⟫_ℝ (r * ⟪a, qt U⟫_ℝ)
        * Real.exp (r * ⟪a, qt U⟫_ℝ) ∂sig ≤ rad (‖a‖ ^ 2) ⟪a, e⟫_ℝ r := by
  have cq := continuous_qt
  set A := ‖a‖ ^ 2 with hA
  set c := ⟪a, e⟫_ℝ with hc
  have hA0 : 0 ≤ A := sq_nonneg _
  have hcA : c ^ 2 ≤ 9 / 2 := by
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this; linarith
  have cd : Continuous fun u : ℍ[ℝ] => dens A c r ⟪e, u⟫_ℝ (r * ⟪a, u⟫_ℝ)
      * Real.exp (r * ⟪a, u⟫_ℝ) := by unfold dens evn; fun_prop
  rw [integral_even cd]
  let K := 1 + c ^ 2 * ga r + c ^ 2 * (al A r ^ 2 * r ^ 2 + ga r ^ 2 * A) / 2 + bb A r * c ^ 2 / 2
  let L := 2 * bb A r
  let g := c ^ 2 * al A r * ga r
  let co : Fin 8 → ℝ := ![K, r ^ 2 * (K / 2 + L + g), r ^ 4 * (K / 24 + L / 2 + g / 6),
    r ^ 6 * (K / 660 + L / 24 + r / 856 + g / 107), r ^ 8 * (L / 660), c * al A r * r ^ 2,
    c * al A r * r ^ 4 / 6, r ^ 5 * c ^ 2 / 856]
  let ex : Fin 8 → ℕ × ℕ := ![(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 1), (1, 3), (2, 4)]
  have ev : ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig
      = ∑ i, co i * mom e a (ex i).1 (ex i).2 := by
    rw [integral_finsetSum _ fun i _ => intg (by fun_prop)]
    simp only [integral_const_mul, mom]
  calc _ ≤ ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig := by
        apply integral_mono (intg (by unfold dens evn; fun_prop)) (intg (by fun_prop))
        intro U
        have hY : (r * ⟪a, qt U⟫_ℝ) ^ 2 ≤ 9 / 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) (abs_inner_qt_le a U) 2
          rw [sq_abs] at h
          rw [mul_pow]
          have := pow_le_one₀ hr0 hr1 (n := 2)
          nlinarith [sq_nonneg ⟪a, qt U⟫_ℝ, sq_nonneg r]
        have h := dens_even_le (x := ⟪e, qt U⟫_ℝ) hA0 ha hcA hr0 hr1 hY
        simp only [inner_neg_right, mul_neg]
        refine h.trans (le_of_eq ?_)
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, co, ex, K, L, g, evn]
        simp
        ring
    _ = _ := by
        rw [ev]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, co, ex]
        simp [mom_zero, mom_02, mom_04, mom_06, mom_08, mom_11, mom_13, mom_24, he, ← hA, ← hc]
        unfold rad
        simp only [K, L, g]
        ring

/-- The primitive of `r³ rad`, with `C = c²`. -/
def radInt (A C r : ℝ) : ℝ :=
  ((1/4 : ℝ) + (-1/32 : ℝ)*C^1 + (3/512 : ℝ)*A^1*C^1) * r ^ 4
  + ((1/64 : ℝ)*C^1 + (1/48 : ℝ)*A^1 + (-13/2304 : ℝ)*A^1*C^1 + (1/384 : ℝ)*A^2 + (5/12288 : ℝ)*A^2*C^1) * r ^ 6
  + ((11/6144 : ℝ)*A^1*C^1 + (-1/1536 : ℝ)*A^2 + (-1/3072 : ℝ)*A^2*C^1 + (1/2048 : ℝ)*A^3 + (5/393216 : ℝ)*A^3*C^1) * r ^ 8
  + ((1/123264 : ℝ)*A^1*C^2 + (1/493056 : ℝ)*A^2*C^1) * r ^ 9
  + ((17/184320 : ℝ)*A^2*C^1 + (-7/28160 : ℝ)*A^3 + (-3299/289259520 : ℝ)*A^3*C^1 + (1/49152 : ℝ)*A^4 + (1141/4628152320 : ℝ)*A^4*C^1) * r ^ 10
  + ((5/602624 : ℝ)*A^3) * r ^ 11
  + ((263/86777856 : ℝ)*A^3*C^1 + (-5/442368 : ℝ)*A^4 + (-17/77135872 : ℝ)*A^4*C^1 + (7/16220160 : ℝ)*A^5 + (1/207618048 : ℝ)*A^5*C^1) * r ^ 12
  + ((401/7289339904 : ℝ)*A^4*C^1 + (-1/4055040 : ℝ)*A^5 + (-1/181665792 : ℝ)*A^5*C^1) * r ^ 14
  + ((1/622854144 : ℝ)*A^5*C^1) * r ^ 16

theorem hasDerivAt_radInt (A c r : ℝ) :
    HasDerivAt (radInt A (c ^ 2)) (r ^ 3 * rad A c r) r := by
  have h : ∀ (k : ℝ) (n : ℕ), HasDerivAt (fun r : ℝ => k * r ^ n) (k * (n * r ^ (n - 1))) r :=
    fun k n => (hasDerivAt_pow n r).const_mul k
  refine ((((((((((h _ 4).add (h _ 6)).add (h _ 8)).add (h _ 9)).add (h _ 10)).add (h _ 11)).add (h _ 12)).add (h _ 14)).add (h _ 16))).congr_deriv ?_
  unfold rad al ga bb
  norm_num
  ring

theorem radInt_zero (A C : ℝ) : radInt A C 0 = 0 := by simp [radInt]

/-- **The certificate.** -/
theorem radInt_one_le {A C : ℝ} (hC : 0 ≤ C) (hCA : C ≤ A) (hA : A ≤ 9 / 2) :
    radInt A C 1 ≤ (1 + A / 8 + A ^ 2 / 192 + A ^ 3 / 9216) / 4 := by
  have hA0 : 0 ≤ A := hC.trans hCA
  have p2 : A ^ 2 ≤ 9 / 2 * A := by nlinarith
  have p3 : A ^ 3 ≤ 81 / 4 * A := by nlinarith
  have p4 : A ^ 4 ≤ 729 / 8 * A := by nlinarith [pow_nonneg hA0 3]
  have p5 : A ^ 5 ≤ 6561 / 16 * A := by nlinarith [pow_nonneg hA0 4]
  have q1 := mul_le_mul_of_nonneg_right hA hC
  have q2 := mul_le_mul_of_nonneg_right p2 hC
  have q3 := mul_le_mul_of_nonneg_right p3 hC
  have q4 := mul_le_mul_of_nonneg_right p4 hC
  have q5 := mul_le_mul_of_nonneg_right p5 hC
  have q6 : A * C ^ 2 ≤ 81 / 4 * C := by nlinarith [mul_nonneg hA0 hC]
  unfold radInt
  nlinarith

theorem flow_smooth {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) (hg : ∀ x, ‖fderiv ℝ F x‖ ≤ 1)
    {m0 : ℝ} (hb : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ U : S2, |F (r • qt U) - m0| ≤ 2)
    {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 9 / 2) :
    ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1)
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig ≤ 1 / 4 * vN a fun _ => 1 := by
  have cq := continuous_qt
  have cF := hF.continuous
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set A := ‖a‖ ^ 2 with hA
  set c := ⟪a, e⟫_ℝ with hc
  have hA0 : 0 ≤ A := sq_nonneg _
  have hcA : c ^ 2 ≤ A := by
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at this
  let G : ℍ[ℝ] → ℝ := fun x => (F x - m0) * Real.exp ⟪a, x⟫_ℝ
  have hG : ContDiff ℝ 1 G := (hF.sub contDiff_const).mul (contDiff_inner_left a).exp
  have cG := hG.continuous
  have dG : ∀ x v, fderiv ℝ G x v
      = Real.exp ⟪a, x⟫_ℝ * fderiv ℝ F x v + Real.exp ⟪a, x⟫_ℝ * (F x - m0) * ⟪a, v⟫_ℝ := by
    intro x v
    have h := (((hF.differentiable one_ne_zero x).hasFDerivAt).sub_const m0).fun_mul
      (hasFDerivAt_inner a x).exp
    have h' : fderiv ℝ G x = _ := h.fderiv
    rw [h']
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  let Φ : ℝ → ℝ := fun r => (r ^ 3 * ∫ U, G (r • qt U) * ⟪e, qt U⟫_ℝ ∂sig)
    + c * (al A r * r) * (r ^ 3 * ∫ U, G (r • qt U) ∂sig)
    + c * ga r * (r ^ 3 * ∫ U, G (r • qt U) * ⟪a, qt U⟫_ℝ ∂sig)
  let w : ℝ → S2 → ℍ[ℝ] := fun r U => e + (c * al A r * r) • qt U + (c * ga r) • a
  let I : ℝ → S2 → ℝ := fun r U => Real.exp ⟪a, r • qt U⟫_ℝ
    * (fderiv ℝ F (r • qt U) (w r U) + (F (r • qt U) - m0) * (c * bb A r * (r * ⟪a, qt U⟫_ℝ)))
  have dal : ∀ r, HasDerivAt (fun r => al A r * r) (al A r - A * r ^ 2 / 24) r := by
    intro r
    have h := (((((hasDerivAt_pow 2 r).const_mul 2).const_sub 3).const_mul A).div_const 96).const_add
      (-1 / 4 : ℝ)
    refine (h.mul (hasDerivAt_id' r)).congr_deriv ?_
    unfold al; norm_num; ring
  have dga : ∀ r, HasDerivAt ga (r / 4) r := by
    intro r
    refine (((hasDerivAt_pow 2 r).const_sub 1).neg.div_const 8).congr_deriv ?_
    norm_num; ring
  have dΦ : ∀ r, HasDerivAt Φ (r ^ 3 * ∫ U, I r U ∂sig) r := by
    intro r
    have h1 := hasDerivAt_flux hG e r
    have h2 := (((dal r).const_mul c)).mul (hasDerivAt_mass hG r)
    have h3 := ((dga r).const_mul c).mul (hasDerivAt_flux hG a r)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have cE : Continuous fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ := by fun_prop
    have cFr : Continuous fun U : S2 => F (r • qt U) - m0 := by fun_prop
    have cDr : Continuous fun U : S2 => fderiv ℝ F (r • qt U) := hD.comp (by fun_prop)
    have iP : ∀ v : S2 → ℍ[ℝ], Continuous v → Integrable (fun U : S2 =>
        Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (v U)) sig := fun v hv =>
      intg (cE.mul (cDr.clm_apply hv))
    have iQ : Integrable (fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)) sig :=
      intg (cE.mul cFr)
    have iR : Integrable (fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)
        * ⟪a, qt U⟫_ℝ) sig := intg ((cE.mul cFr).mul (by fun_prop))
    have e1 : ∫ U, fderiv ℝ G (r • qt U) e ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) e ∂sig)
          + (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig) * c := by
      simp only [dG]
      rw [integral_add (iP _ continuous_const) (iQ.mul_const _), integral_mul_const]
    have e2 : ∫ U, fderiv ℝ G (r • qt U) (qt U) ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (qt U) ∂sig)
          + ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) * ⟪a, qt U⟫_ℝ ∂sig := by
      simp only [dG]
      rw [integral_add (iP _ cq) iR]
    have e3 : ∫ U, fderiv ℝ G (r • qt U) a ∂sig
        = (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) a ∂sig)
          + (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig) * A := by
      simp only [dG]
      rw [integral_add (iP _ continuous_const) (iQ.mul_const _), integral_mul_const,
        real_inner_self_eq_norm_sq]
    have e4 : ∫ U, G (r • qt U) ∂sig
        = ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) ∂sig := by
      congr 1; funext U; simp only [G]; ring
    have e5 : ∫ U, G (r • qt U) * ⟪a, qt U⟫_ℝ ∂sig
        = ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0) * ⟪a, qt U⟫_ℝ ∂sig := by
      congr 1; funext U; simp only [G]; ring
    have e6 : ∫ U, I r U ∂sig
        = ((∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) e ∂sig)
          + (c * al A r * r) * ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) (qt U) ∂sig)
          + (c * ga r) * (∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * fderiv ℝ F (r • qt U) a ∂sig)
          + (c * bb A r * r) * ∫ U, Real.exp ⟪a, r • qt U⟫_ℝ * (F (r • qt U) - m0)
              * ⟪a, qt U⟫_ℝ ∂sig := by
      have j1 := iP _ (continuous_const (y := e))
      have j2 := (iP _ cq).const_mul (c * al A r * r)
      have j3 := (iP _ (continuous_const (y := a))).const_mul (c * ga r)
      have j4 := iR.const_mul (c * bb A r * r)
      have j12 := j1.add j2
      simp only [Pi.add_def] at j12
      have j123 := j12.add j3
      simp only [Pi.add_def] at j123
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2, ← integral_add j12 j3, ← integral_add j123 j4]
      congr 1; funext U
      simp only [I, w, map_add, map_smul, smul_eq_mul]
      ring
    rw [e1, e2, e3, e4, e5, e6]
    unfold al ga bb
    ring
  have hI : ∀ r, 0 ≤ r → r ≤ 1 → ∫ U, I r U ∂sig ≤ rad A c r := by
    intro r hr0 hr1
    refine le_trans ?_ (dens_moment he ha hr0 hr1)
    have cw : Continuous (w r) := by fun_prop
    apply integral_mono
    · have cDr : Continuous fun U : S2 => fderiv ℝ F (r • qt U) := hD.comp (by fun_prop)
      exact intg ((by fun_prop : Continuous fun U : S2 => Real.exp ⟪a, r • qt U⟫_ℝ).mul
        ((cDr.clm_apply cw).add (by fun_prop)))
    · exact intg (by unfold dens evn; fun_prop)
    intro U
    simp only [I]
    rw [inner_smul_right, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hbb : 0 ≤ bb A r := by
      unfold bb
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
      apply div_nonneg (mul_nonneg hA0 (by linarith)); norm_num
    have b1 : fderiv ℝ F (r • qt U) (w r U) ≤ (1 + ‖w r U‖ ^ 2) / 2 := by
      have h1 := (le_abs_self _).trans ((fderiv ℝ F (r • qt U)).le_opNorm (w r U))
      have h2 := mul_le_mul_of_nonneg_right (hg (r • qt U)) (norm_nonneg (w r U))
      nlinarith [sq_nonneg (‖w r U‖ - 1)]
    have b2 : (F (r • qt U) - m0) * (c * bb A r * (r * ⟪a, qt U⟫_ℝ))
        ≤ bb A r * (c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2) := by
      have h1 : (F (r • qt U) - m0) * (c * (r * ⟪a, qt U⟫_ℝ))
          ≤ c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2 := by
        have h2 := (le_abs_self _).trans (le_of_eq
          (abs_mul (F (r • qt U) - m0) (c * (r * ⟪a, qt U⟫_ℝ))))
        have h3 := mul_le_mul_of_nonneg_right (hb r hr0 hr1 U)
          (abs_nonneg (c * (r * ⟪a, qt U⟫_ℝ)))
        have h4 : 2 * |c * (r * ⟪a, qt U⟫_ℝ)| ≤ c ^ 2 / 2 + 2 * (r * ⟪a, qt U⟫_ℝ) ^ 2 := by
          rw [abs_mul, ← sq_abs c, ← sq_abs (r * ⟪a, qt U⟫_ℝ)]
          nlinarith [sq_nonneg (|c| - 2 * |r * ⟪a, qt U⟫_ℝ|)]
        linarith
      calc _ = bb A r * ((F (r • qt U) - m0) * (c * (r * ⟪a, qt U⟫_ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hbb
    have hw := norm_field_sq (a := a) he (c * al A r * r) (c * ga r) U
    rw [← hA, ← hc] at hw
    change ‖w r U‖ ^ 2 = _ at hw
    rw [hw] at b1
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    unfold dens evn
    ring
  have hmono : MonotoneOn (fun r => radInt A (c ^ 2) r - Φ r) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun r _ => ((hasDerivAt_radInt A c r).sub (dΦ r)).continuousAt.continuousWithinAt
    · exact fun r _ =>
        ((hasDerivAt_radInt A c r).sub (dΦ r)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have h := ((hasDerivAt_radInt A c r).sub (dΦ r)).deriv
      change deriv (fun r => radInt A (c ^ 2) r - Φ r) r = _ at h
      rw [h, ← mul_sub]
      exact mul_nonneg (pow_nonneg hr.1.le 3) (sub_nonneg.2 (hI r hr.1.le hr.2.le))
  have h01 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : Φ 0 = 0 := by simp [Φ]
  simp only [radInt_zero, h0, sub_zero] at h01
  have h1 : Φ 1 = ∫ U, (F (qt U) - m0) * (⟪e, qt U⟫_ℝ + c * al A 1)
      * Real.exp ⟪a, qt U⟫_ℝ ∂sig := by
    have hga : ga 1 = 0 := by norm_num [ga]
    simp only [Φ, hga, one_smul, one_pow, one_mul, mul_one, mul_zero, zero_mul, add_zero]
    have i1 : Integrable (fun U : S2 => G (qt U) * ⟪e, qt U⟫_ℝ) sig := intg (by fun_prop)
    have i2 : Integrable (fun U : S2 => G (qt U)) sig := intg (by fun_prop)
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1; funext U; simp only [G]; ring
  rw [← h1]
  have h2 := radInt_one_le (sq_nonneg c) hcA ha
  have h3 := Z_ge' a
  rw [← hA] at h3
  linarith

theorem abs_al_le {A c : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 9 / 2) (hc : c ^ 2 ≤ A) : |c * al A 1| ≤ 1 := by
  have h1 : |c| ≤ 5 / 2 := by
    apply abs_le_of_sq_le_sq' _ (by norm_num) |> abs_le.2
    linarith
  have h2 : |al A 1| ≤ 1 / 4 := by unfold al; rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  nlinarith [abs_nonneg c, abs_nonneg (al A 1)]

/-- One-sided covariance bound. -/
theorem cov_le {f : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 9 / 2) :
    vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ) ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  have cq := continuous_qt
  have cf := hf.continuous
  set Z := vN a fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos a
  set m := vN a f / Z with hm
  set k := ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1 with hk
  have hk1 : |k| ≤ 1 := by
    apply abs_al_le (sq_nonneg _) ha
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at this
  obtain ⟨g, hg, hgf⟩ := exists_ext hf
  -- `g` is within 2 of the mean of `f` on the ball
  have hball : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ U : S2, |g (r • qt U) - m| ≤ 2 := by
    intro r hr0 hr1 U
    have h1 : ∀ V : S2, |g (r • qt U) - f V| ≤ 2 := by
      intro V
      have h := hg.dist_le_mul (r • qt U) (qt V)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hgf] at h
      have h2 := norm_sub_le (r • qt U) (qt V)
      rw [norm_smul, norm_qt, norm_qt, Real.norm_of_nonneg hr0] at h2
      linarith
    have h2 := vN_abs_le (a := a) (f := fun V => g (r • qt U) + -1 * f V) (g := fun _ => 2)
      (by fun_prop) continuous_const (fun V => by
        have := h1 V; rwa [show g (r • qt U) + -1 * f V = g (r • qt U) - f V by ring])
    rw [vN_add continuous_const (by fun_prop), vN_const a (g (r • qt U)), vN_const a 2, vN_smul,
      ← hZ] at h2
    have e1 : g (r • qt U) - m = (g (r • qt U) * Z + -1 * vN a f) / Z := by
      rw [hm]; field_simp; ring
    rw [e1, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    exact h2
  -- the bound for `f`, up to `ε`
  have key : ∀ ε : ℝ, 0 < ε → vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      ≤ 1 / 4 * Z + ε * (9 / 4 * Z) := by
    intro ε hε
    obtain ⟨F, hF, hF1, hFg⟩ := exists_smooth hg hε
    have cF := hF.continuous
    have hp : 0 < 1 + ε := by linarith
    have hin : 0 ≤ (1 + ε)⁻¹ := (inv_pos.2 hp).le
    have h := flow_smooth (F := fun x => (1 + ε)⁻¹ * F x) (contDiff_const.mul hF)
      (m0 := (1 + ε)⁻¹ * m) (fun x => by
        have h1 : fderiv ℝ (fun x => (1 + ε)⁻¹ * F x) x = (1 + ε)⁻¹ • fderiv ℝ F x :=
          ((hF.differentiable one_ne_zero x).hasFDerivAt.const_mul _).fderiv
        rw [h1]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        have h2 := (fderiv ℝ F x).le_opNorm v
        have h3 := mul_le_mul_of_nonneg_right (hF1 x) (norm_nonneg v)
        change ‖(1 + ε)⁻¹ * fderiv ℝ F x v‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg hin, inv_mul_le_iff₀ hp]
        nlinarith [norm_nonneg v])
      (fun r hr0 hr1 U => by
        rw [← mul_sub, abs_mul, abs_of_nonneg hin, inv_mul_le_iff₀ hp]
        have h1 := hball r hr0 hr1 U
        have h2 := hFg (r • qt U)
        have h3 := abs_sub_le (F (r • qt U)) (g (r • qt U)) m
        linarith) he ha
    have e1 : ∫ U, ((1 + ε)⁻¹ * F (qt U) - (1 + ε)⁻¹ * m)
          * (⟪e, qt U⟫_ℝ + ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1) * Real.exp ⟪a, qt U⟫_ℝ ∂sig
        = (1 + ε)⁻¹ * vN a fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) := by
      rw [← vN_smul]; unfold vN; congr 1; funext U; rw [hk]; ring
    rw [e1, inv_mul_le_iff₀ hp, ← hZ] at h
    have h2 := vN_mono (a := a) (f := fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      (g := fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) + ε * 2) (by fun_prop) (by fun_prop)
      (fun U => by
        have h3 := hFg (qt U)
        rw [hgf] at h3
        have h4 : |⟪e, qt U⟫_ℝ + k| ≤ 2 := by
          have := abs_inner_qt_le e U
          rw [he] at this
          exact (abs_add_le _ _).trans (by linarith)
        have h5 : (f U - F (qt U)) * (⟪e, qt U⟫_ℝ + k) ≤ ε * 2 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul h3 h4 (abs_nonneg _) hε.le
        linarith)
    rw [vN_add (by fun_prop) continuous_const, vN_const, ← hZ] at h2
    linarith
  have key0 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k)) ≤ 1 / 4 * Z := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have h := key (δ / (9 / 4 * Z)) (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  have e2 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      = vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ) := by
    have e3 : (fun U : S2 => (f U - m) * (⟪e, qt U⟫_ℝ + k))
        = fun U => ((f U * ⟪e, qt U⟫_ℝ + (-m) * ⟪e, qt U⟫_ℝ) + k * f U) + -(m * k) := by
      funext U; ring
    rw [e3, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop),
      vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_const, ← hZ]
    have : vN a f = m * Z := by rw [hm]; field_simp
    rw [this]; ring
  rw [e2] at key0
  have h := mul_le_mul_of_nonneg_right key0 hZ0.le
  have e4 : vN a f = m * Z := by rw [hm]; field_simp
  rw [e4]
  calc _ = (vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ)) * Z := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **Covariance bound for chordal 1-Lipschitz functions**, with the best constant. -/
theorem cov_lip {f : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 9 / 2) :
    |vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ)| ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  rw [abs_le]
  refine ⟨?_, cov_le hf he ha⟩
  have h := cov_le hf (e := -e) (by rwa [norm_neg]) ha
  have e1 : (fun U : S2 => f U * ⟪-e, qt U⟫_ℝ) = fun U => -1 * (f U * ⟪e, qt U⟫_ℝ) := by
    funext U; rw [inner_neg_left]; ring
  have e2 : (fun U : S2 => ⟪-e, qt U⟫_ℝ) = fun U => -1 * ⟪e, qt U⟫_ℝ := by
    funext U; rw [inner_neg_left]; ring
  rw [e1, e2, vN_smul, vN_smul] at h
  linarith


end YangMills.TrackSC
