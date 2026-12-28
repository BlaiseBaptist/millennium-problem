import YangMills.TrackCA.Scalar
import YangMills.TrackD.Cov

/-!
# Track CA: the moment bound for the ball flow

`rad A c r` bounds the average over the sphere of radius `r` of the density `dens`, for `|a|² ≤ 4`.
`radInt` is the primitive of `r³ rad`, and `radInt_one_le` compares its value at `1` with `Z/4`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackCA

open TrackD

theorem mom_06 (e a : ℍ[ℝ]) : mom e a 0 6 = 5 * (‖a‖ ^ 2) ^ 3 / 64 := by
  have h := mom_rec e a 0 5; norm_num [mom_04] at h; linarith

theorem mom_08 (e a : ℍ[ℝ]) : mom e a 0 8 = 7 * (‖a‖ ^ 2) ^ 4 / 128 := by
  have h := mom_rec e a 0 7; norm_num [mom_06] at h; linarith

/-- Coefficient of the radial field. -/
def al (A r : ℝ) : ℝ := -1 / 4 + A * (3 - 2 * r ^ 2) / 96
/-- Coefficient of the constant field `a`. -/
def ga (r : ℝ) : ℝ := -(1 - r ^ 2) / 8
/-- Size of the divergence defect. -/
def bb (A r : ℝ) : ℝ := A * (3 - 2 * r ^ 2) / 96

/-- The part of the density that is even under `u ↦ -u`. -/
def evn (A c r y : ℝ) : ℝ :=
  1 + c ^ 2 * ga r + c ^ 2 * (al A r ^ 2 * r ^ 2 + ga r ^ 2 * A) / 2
    + bb A r * (c ^ 2 / 2 + 2 * y ^ 2)

/-- The density, with `x = ⟨e,u⟩` and `y = r⟨a,u⟩`. -/
def dens (A c r x y : ℝ) : ℝ := evn A c r y + c * al A r * r * x + c ^ 2 * al A r * ga r * y

/-- Bound for the spherical average of `dens · e^y`. -/
def rad (A c r : ℝ) : ℝ :=
  let K := 1 + c ^ 2 * ga r + c ^ 2 * (al A r ^ 2 * r ^ 2 + ga r ^ 2 * A) / 2 + bb A r * c ^ 2 / 2
  let L := 2 * bb A r
  let g := c ^ 2 * al A r * ga r
  K + r ^ 2 * (K / 2 + L + g) * (A / 4) + r ^ 4 * (K / 24 + L / 2 + g / 6) * (A ^ 2 / 8)
    + r ^ 6 * (K / 660 + L / 24 + r / 864 + g / 108) * (5 * A ^ 3 / 64)
    + r ^ 8 * (L / 660) * (7 * A ^ 4 / 128) + c * al A r * r ^ 2 * (c / 4)
    + c * al A r * r ^ 4 / 6 * (c * A / 8) + r ^ 5 * c ^ 2 / 864 * ((4 * c ^ 2 * A + A ^ 2) / 64)

theorem dens_even_le {A c r x y : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 4) (hc : c ^ 2 ≤ 4) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hy : y ^ 2 ≤ 4) :
    (dens A c r x y * Real.exp y + dens A c r (-x) (-y) * Real.exp (-y)) / 2
      ≤ evn A c r y * (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 660)
        + c * al A r * r * (x * (y + y ^ 3 / 6)) + r / 864 * (c ^ 2 * x ^ 2 * y ^ 4 + y ^ 6)
        + c ^ 2 * al A r * ga r * (y ^ 2 + y ^ 4 / 6 + y ^ 6 / 108) := by
  have hs1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hs0 := sq_nonneg r
  have hb : 0 ≤ bb A r := by unfold bb; apply div_nonneg (mul_nonneg hA0 (by linarith)); norm_num
  have hb1 : bb A r ≤ 1 / 8 := by unfold bb; nlinarith
  have eal : al A r = -1 / 4 + bb A r := rfl
  have h1 : al A r ≤ 0 := by rw [eal]; linarith
  have h1' : -(1 / 4) ≤ al A r := by rw [eal]; linarith
  have h2 : ga r ≤ 0 := by unfold ga; linarith
  have h2' : -(1 / 8) ≤ ga r := by unfold ga; linarith
  have hE : 0 ≤ evn A c r y := by
    unfold evn
    have t1 : -(1 / 2) ≤ c ^ 2 * ga r := by nlinarith [sq_nonneg c]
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
      ≤ r / 864 * (c ^ 2 * x ^ 2 * y ^ 4 + y ^ 6) := by
    have h := mul_sinh_sub_le (c * x) hy
    have h4 : |al A r * r| ≤ 1 / 4 * r := by
      rw [abs_mul, abs_of_nonneg hr0, abs_of_nonpos h1]
      exact mul_le_mul_of_nonneg_right (by linarith) hr0
    calc _ ≤ |al A r * r * ((c * x) * (Real.sinh y - y - y ^ 3 / 6))| := le_abs_self _
      _ ≤ (1 / 4 * r) * (((c * x) ^ 2 * y ^ 4 + y ^ 6) / 216) := by
          rw [abs_mul]; exact mul_le_mul h4 h (abs_nonneg _) (by positivity)
      _ = _ := by ring
  linarith

/-- **Spherical average of the density.** -/
theorem dens_moment {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ∫ U, dens (‖a‖ ^ 2) ⟪a, e⟫_ℝ r ⟪e, qt U⟫_ℝ (r * ⟪a, qt U⟫_ℝ)
        * Real.exp (r * ⟪a, qt U⟫_ℝ) ∂sig ≤ rad (‖a‖ ^ 2) ⟪a, e⟫_ℝ r := by
  have cq := continuous_qt
  set A := ‖a‖ ^ 2 with hA
  set c := ⟪a, e⟫_ℝ with hc
  have hA0 : 0 ≤ A := sq_nonneg _
  have hcA : c ^ 2 ≤ 4 := by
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
    r ^ 6 * (K / 660 + L / 24 + r / 864 + g / 108), r ^ 8 * (L / 660), c * al A r * r ^ 2,
    c * al A r * r ^ 4 / 6, r ^ 5 * c ^ 2 / 864]
  let ex : Fin 8 → ℕ × ℕ := ![(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 1), (1, 3), (2, 4)]
  have ev : ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig
      = ∑ i, co i * mom e a (ex i).1 (ex i).2 := by
    rw [integral_finsetSum _ fun i _ => intg (by fun_prop)]
    simp only [integral_const_mul, mom]
  calc _ ≤ ∫ U : S2, ∑ i, co i * (⟪e, qt U⟫_ℝ ^ (ex i).1 * ⟪a, qt U⟫_ℝ ^ (ex i).2) ∂sig := by
        apply integral_mono (intg (by unfold dens evn; fun_prop)) (intg (by fun_prop))
        intro U
        have hY : (r * ⟪a, qt U⟫_ℝ) ^ 2 ≤ 4 := by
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
  (3*A*C/512 - C/32 + 1/4) * r ^ 4
  + (5*A^2*C/12288 + A^2/384 - 13*A*C/2304 + A/48 + C/64) * r ^ 6
  + (5*A^3*C/393216 + A^3/2048 - A^2*C/3072 - A^2/1536 + 11*A*C/6144) * r ^ 8
  + (A^2*C/497664 + A*C^2/124416) * r ^ 9
  + (97*A^4*C/389283840 + A^4/49152 - 139*A^3*C/12165120 - 7*A^3/28160 + 17*A^2*C/184320) * r ^ 10
  + (5*A^3/608256) * r ^ 11
  + (A^5*C/207618048 + 7*A^5/16220160 - 157*A^4*C/700710912 - 5*A^4/442368
      + 89*A^3*C/29196288) * r ^ 12
  + (-A^5*C/181665792 - A^5/4055040 + 23*A^4*C/408748032) * r ^ 14
  + (A^5*C/622854144) * r ^ 16

theorem hasDerivAt_radInt (A c r : ℝ) :
    HasDerivAt (radInt A (c ^ 2)) (r ^ 3 * rad A c r) r := by
  have h : ∀ (k : ℝ) (n : ℕ), HasDerivAt (fun r : ℝ => k * r ^ n) (k * (n * r ^ (n - 1))) r :=
    fun k n => (hasDerivAt_pow n r).const_mul k
  refine (((((((((h _ 4).add (h _ 6)).add (h _ 8)).add (h _ 9)).add (h _ 10)).add (h _ 11)).add
    (h _ 12)).add (h _ 14)).add (h _ 16)).congr_deriv ?_
  unfold rad al ga bb
  norm_num
  ring

theorem radInt_zero (A C : ℝ) : radInt A C 0 = 0 := by simp [radInt]

theorem Z_ge' (a : ℍ[ℝ]) : 1 + ‖a‖ ^ 2 / 8 + (‖a‖ ^ 2) ^ 2 / 192 + (‖a‖ ^ 2) ^ 3 / 9216
    ≤ vN a fun _ => 1 := by
  have cq := continuous_qt
  have h := integral_even (H := fun u => 1 * Real.exp ⟪a, u⟫_ℝ) (by fun_prop)
  have h2 := mom_02 (0 : ℍ[ℝ]) a
  have h4 := mom_04 (0 : ℍ[ℝ]) a
  have h6 := mom_06 (0 : ℍ[ℝ]) a
  simp only [mom, pow_zero, one_mul] at h2 h4 h6
  have e : ∫ U : S2, (((1 + ⟪a, qt U⟫_ℝ ^ 2 / 2) + ⟪a, qt U⟫_ℝ ^ 4 / 24)
      + ⟪a, qt U⟫_ℝ ^ 6 / 720) ∂sig
      = 1 + ‖a‖ ^ 2 / 8 + (‖a‖ ^ 2) ^ 2 / 192 + (‖a‖ ^ 2) ^ 3 / 9216 := by
    rw [integral_add (intg (by fun_prop)) (intg (by fun_prop)),
      integral_add (intg (by fun_prop)) (intg (by fun_prop)),
      integral_add (integrable_const _) (intg (by fun_prop)), integral_div, integral_div,
      integral_div, h2, h4, h6]
    simp; ring
  unfold vN
  rw [h, ← e]
  apply integral_mono (intg (by fun_prop)) (intg (by fun_prop))
  intro U
  have hc := Real.cosh_eq ⟪a, qt U⟫_ℝ
  have h3 := sum_le_hasSum (Finset.range 4) (fun n _ => by
    rw [pow_mul]; positivity) (Real.hasSum_cosh ⟪a, qt U⟫_ℝ)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  simp only [inner_neg_right, one_mul]
  linarith

/-- **The certificate.** -/
theorem radInt_one_le {A C : ℝ} (hC : 0 ≤ C) (hCA : C ≤ A) (hA : A ≤ 4) :
    radInt A C 1 ≤ (1 + A / 8 + A ^ 2 / 192 + A ^ 3 / 9216) / 4 := by
  have hA0 : 0 ≤ A := hC.trans hCA
  have p2 : A ^ 2 ≤ 4 * A := by nlinarith
  have p3 : A ^ 3 ≤ 16 * A := by nlinarith
  have p4 : A ^ 4 ≤ 64 * A := by nlinarith [pow_nonneg hA0 3]
  have p5 : A ^ 5 ≤ 256 * A := by nlinarith [pow_nonneg hA0 4]
  have q1 := mul_le_mul_of_nonneg_right hA hC
  have q2 := mul_le_mul_of_nonneg_right p2 hC
  have q3 := mul_le_mul_of_nonneg_right p3 hC
  have q4 := mul_le_mul_of_nonneg_right p4 hC
  have q5 := mul_le_mul_of_nonneg_right p5 hC
  have q6 : A * C ^ 2 ≤ 16 * C := by nlinarith [mul_nonneg hA0 hC]
  unfold radInt
  nlinarith

end YangMills.TrackCA
