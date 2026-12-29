import YangMills.TrackHK.Heat
import YangMills.TrackHE.Near

/-!
# Track HE, part 3: the heat kernel at times `t ≥ 2`

With `x = ht g` (half the trace), `p = e^{-t}`, `u = e^{-3t/2}`:
`hk t = Q(x) + T`, `Q = 1 - 3 p⁴ + 4 u x + 12 p⁴ x²`, and `T`, the characters from dimension 4 on, is at most `7·10⁻⁵`.
`log Q = const + β x - c x² + r₃`, `β = 4u (1 + 13/2 p³)`, `c = 8 p³ - 12 p⁴ + 52 p⁶ ≤ 0.01613`, `|r₃'| ≤ 0.0035`.

* `hk_end2`: at every `t ≥ 2` the defect is at most `10⁻³` on every box `L ≥ 4096`. (Track HK: `t ≥ 2.7`.)
* `hk_end2_small`: for every `δ > 0` one box size serves all `t ≥ 2`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion Filter Topology YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackHE

open TrackF TrackHK
open TrackD hiding S2

/-! ### Two facts about the trace -/

theorem ht_re (g : S2) : ht g = (qt g).re := by unfold ht; rw [trace_eq]; ring

theorem abs_ht_le (g : S2) : |ht g| ≤ 1 := by
  have := abs_inner_qt_le (1 : ℍ[ℝ]) g
  rwa [real_inner_comm, inner_one_left, norm_one, ← ht_re] at this

theorem ab_le {a b U V : ℝ} (hb : 0 ≤ b) (hbV : b ≤ V) (hV : V ≤ 4) (hU : 0 ≤ U)
    (h : a * b ≤ (U - a) * (V - b)) : a * b ≤ U := by
  rcases (hb.trans hbV).eq_or_lt with h0 | h0
  · have : b = 0 := le_antisymm (by linarith) hb
    rw [this, mul_zero]; exact hU
  · have h1 : a * V ≤ U * (V - b) := by linarith
    have h2 : a * b * V ≤ U * V := by
      calc a * b * V = b * (a * V) := by ring
        _ ≤ b * (U * (V - b)) := mul_le_mul_of_nonneg_left h1 hb
        _ = U * (b * (V - b)) := by ring
        _ ≤ U * V := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b - V / 2)]) hU
    exact le_of_mul_le_mul_right h2 h0

/-- The square of the trace has chordal Lipschitz constant 1. -/
theorem abs_ht_sq_sub_le (g g' : S2) : |ht g ^ 2 - ht g' ^ 2| ≤ dq g g' := by
  refine abs_le_of_sq_le_sq ?_ (dq_nonneg _ _)
  have n1 := normSq_qt g
  have n2 := normSq_qt g'
  have e : dq g g' ^ 2 = normSq (qt g - qt g') := by
    unfold dq; rw [sq, Quaternion.normSq_eq_norm_mul_self]
  rw [e, ht_re, ht_re]
  rw [Quaternion.normSq_def'] at n1 n2 ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  set x := (qt g).re; set x1 := (qt g).imI; set x2 := (qt g).imJ; set x3 := (qt g).imK
  set y := (qt g').re; set y1 := (qt g').imI; set y2 := (qt g').imJ; set y3 := (qt g').imK
  have h := ab_le (a := (x - y) ^ 2) (b := (x + y) ^ 2)
    (U := (x - y) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2)
    (V := (x + y) ^ 2 + (x1 + y1) ^ 2 + (x2 + y2) ^ 2 + (x3 + y3) ^ 2) (sq_nonneg _)
    (by nlinarith [sq_nonneg (x1 + y1), sq_nonneg (x2 + y2), sq_nonneg (x3 + y3)])
    (by nlinarith [sq_nonneg (x - y), sq_nonneg (x1 - y1), sq_nonneg (x2 - y2), sq_nonneg (x3 - y3)]) (by positivity) (by
      have k : (x - y) * (x + y) = -((x1 - y1) * (x1 + y1) + (x2 - y2) * (x2 + y2) + (x3 - y3) * (x3 + y3)) := by linarith
      have k2 : (x - y) ^ 2 * (x + y) ^ 2 =
          ((x1 - y1) * (x1 + y1) + (x2 - y2) * (x2 + y2) + (x3 - y3) * (x3 + y3)) ^ 2 := by
        rw [← mul_pow, k]; ring
      rw [k2]
      nlinarith [sq_nonneg ((x1 - y1) * (x2 + y2) - (x2 - y2) * (x1 + y1)), sq_nonneg ((x1 - y1) * (x3 + y3) - (x3 - y3) * (x1 + y1)),
        sq_nonneg ((x2 - y2) * (x3 + y3) - (x3 - y3) * (x2 + y2))])
  calc (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
    _ ≤ _ := h

/-! ### The characters from dimension 4 on -/

theorem chi_rec (n : ℕ) (g : S2) : chi (n + 2) g = 2 * ht g * chi (n + 1) g - chi n g := by
  unfold chi
  push_cast
  rw [Polynomial.Chebyshev.U_add_two]
  simp

theorem chi_one' (g : S2) : chi 1 g = 2 * ht g := by simp [chi]

theorem chi_two' (g : S2) : chi 2 g = 4 * ht g ^ 2 - 1 := by
  have h := chi_rec 0 g
  rw [zero_add, zero_add, chi_one', chi_zero] at h
  rw [h]; ring

theorem add_two_le {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) + 2 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

theorem chi_lip (n : ℕ) (g g' : S2) : |chi n g - chi n g'| ≤ 3 ^ n * |ht g - ht g'| := by
  have hx := abs_ht_le g
  have hx' := abs_ht_le g'
  have hd := abs_nonneg (ht g - ht g')
  have key : ∀ n, |chi n g - chi n g'| ≤ 3 ^ n * |ht g - ht g'| ∧ |chi (n + 1) g - chi (n + 1) g'| ≤ 3 ^ (n + 1) * |ht g - ht g'| := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [chi_zero], ?_⟩
      rw [zero_add, chi_one', chi_one', ← mul_sub, abs_mul, abs_two]; linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show 0 + 1 + 1 = 2 from rfl, chi_two', chi_two']
        have e : 4 * ht g ^ 2 - 1 - (4 * ht g' ^ 2 - 1) = 4 * (ht g + ht g') * (ht g - ht g') := by ring
        rw [e, abs_mul, abs_mul]
        have := (abs_add_le (ht g) (ht g')).trans (add_le_add hx hx')
        refine mul_le_mul_of_nonneg_right ?_ hd
        rw [show |(4 : ℝ)| = 4 by norm_num]; linarith
      · have e : chi (n + 1 + 1) g - chi (n + 1 + 1) g' = 2 * ht g * (chi (n + 1) g - chi (n + 1) g')
            + 2 * chi (n + 1) g' * (ht g - ht g') - (chi n g - chi n g') := by rw [chi_rec, chi_rec]; ring
        have b1 : |2 * ht g * (chi (n + 1) g - chi (n + 1) g')| ≤ 2 * (3 ^ (n + 1) * |ht g - ht g'|) := by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (by linarith) ih.2 (abs_nonneg _) (by norm_num)
        have b2 : |2 * chi (n + 1) g' * (ht g - ht g')| ≤ 2 * ((n : ℝ) + 2) * |ht g - ht g'| := by
          rw [abs_mul, abs_mul, abs_two]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hd
          have := abs_chi_le (n + 1) g'
          push_cast at this; linarith
        have b3 : 2 * ((n : ℝ) + 2) ≤ 2 * 3 ^ n := by
          have := add_two_le hn
          linarith
        have b4 := mul_le_mul_of_nonneg_right b3 hd
        rw [e]
        have a1 := abs_sub (2 * ht g * (chi (n + 1) g - chi (n + 1) g') + 2 * chi (n + 1) g' * (ht g - ht g')) (chi n g - chi n g')
        have a2 := abs_add_le (2 * ht g * (chi (n + 1) g - chi (n + 1) g')) (2 * chi (n + 1) g' * (ht g - ht g'))
        have e3 : (3 : ℝ) ^ (n + 1 + 1) * |ht g - ht g'| = 9 * (3 ^ n * |ht g - ht g'|) := by ring
        have e4 : (3 : ℝ) ^ (n + 1) * |ht g - ht g'| = 3 * (3 ^ n * |ht g - ht g'|) := by ring
        rw [e3]; rw [e4] at b1
        have := ih.1
        linarith
  exact (key n).1

/-- The characters from dimension 4 on. -/
def Tl (t : ℝ) (g : S2) : ℝ := ∑' m, hc t (m + 3) * chi (m + 3) g

/-- The first three characters, with `p = e^{-t}`, `u = e^{-3t/2}`. -/
def Qq (p u x : ℝ) : ℝ := 1 - 3 * p ^ 4 + 4 * u * x + 12 * p ^ 4 * x ^ 2

theorem hk_split {t : ℝ} (ht0 : 0 < t) (g : S2) :
    hk t g = Qq (Real.exp (-t)) (Real.exp (-(3 / 2 * t))) (ht g) + Tl t g := by
  have h := (term_summable ht0 g).sum_add_tsum_nat_add 3
  have e1 : hc t 1 = 2 * Real.exp (-(3 / 2 * t)) := by
    unfold hc; push_cast; rw [show -(t * (1 * (1 + 2)) / 2) = -(3 / 2 * t) by ring]; ring
  have e2 : hc t 2 = 3 * Real.exp (-t) ^ 4 := by
    unfold hc; rw [← Real.exp_nat_mul]; push_cast
    rw [show -(t * (2 * (2 + 2)) / 2) = 4 * -t by ring]; ring
  have e0 : hc t 0 = 1 := by simp [hc]
  unfold hk
  rw [← h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e0, e1, e2, chi_zero, chi_one', chi_two']
  unfold Qq Tl; ring

theorem hc_small {t : ℝ} (h2 : 2 ≤ t) (m : ℕ) : hc t (m + 3) * 3 ^ (m + 3) ≤ 0.0405 ^ 3 * 0.0405 ^ m := by
  have h5 : Real.exp (-5) ≤ 0.00675 := by
    have a := Real.exp_one_gt_d9
    have c : (148.2 : ℝ) ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have : (2.72 - 0.002 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      exact le_trans (by norm_num) this
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) c).trans (by norm_num)
  have h1 : Real.exp (-(t * (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2)) / 2)) ≤ Real.exp (-5) ^ (m + 3) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have k : 0 ≤ ((m : ℝ) + 3) * (m + 5) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 k, mul_nonneg hm hm]
  have h3 : (((m + 3 : ℕ) : ℝ) + 1) ≤ 2 ^ (m + 3) := by
    exact_mod_cast Nat.lt_two_pow_self (n := m + 3)
  unfold hc
  calc _ ≤ 2 ^ (m + 3) * 0.00675 ^ (m + 3) * 3 ^ (m + 3) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h3 (h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le h5 _))
          (Real.exp_pos _).le (by positivity)) (by positivity)
    _ = (0.0405 : ℝ) ^ (m + 3) := by rw [← mul_pow, ← mul_pow]; norm_num
    _ = _ := by rw [pow_add]; ring

theorem tail_small {a : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : ∀ m, |a m| ≤ D * (0.0405 ^ 3 * 0.0405 ^ m)) :
    |∑' m, a m| ≤ 0.00007 * D := by
  have g := ((hasSum_geometric_of_lt_one (r := (0.0405 : ℝ)) (by norm_num) (by norm_num)).mul_left (0.0405 ^ 3)).mul_left D
  refine (tsum_of_norm_bounded g fun m => by rw [Real.norm_eq_abs]; exact h m).trans ?_
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_right (by norm_num) hD

theorem Tl_abs {t : ℝ} (h2 : 2 ≤ t) (g : S2) : |Tl t g| ≤ 0.00007 := by
  have := tail_small (a := fun m => hc t (m + 3) * chi (m + 3) g) (D := 1) zero_le_one fun m => by
    rw [one_mul, abs_mul, abs_of_nonneg (hc_nonneg _ _)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hc_nonneg _ _)) (hc_small h2 m)
    refine (abs_chi_le _ g).trans ?_
    have := add_two_le (show 1 ≤ m + 3 by omega)
    linarith
  rwa [mul_one] at this

theorem Tl_lip {t : ℝ} (h2 : 2 ≤ t) (g g' : S2) : |Tl t g - Tl t g'| ≤ 0.00007 * |ht g - ht g'| := by
  have h0 : 0 < t := by linarith
  have s := fun x => (summable_nat_add_iff 3).2 (term_summable h0 x)
  unfold Tl
  rw [← (s g).tsum_sub (s g')]
  refine tail_small (abs_nonneg _) fun m => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hc_nonneg _ _)]
  calc _ ≤ hc t (m + 3) * (3 ^ (m + 3) * |ht g - ht g'|) := mul_le_mul_of_nonneg_left (chi_lip _ g g') (hc_nonneg _ _)
    _ = |ht g - ht g'| * (hc t (m + 3) * 3 ^ (m + 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc_small h2 m) (abs_nonneg _)

/-! ### The polynomial part -/

theorem cub {A B p P : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ P) (hB : 0 ≤ B) (h : 4 * (B * P) ≤ 3 * A) :
    p ^ 3 * (A - B * p) ≤ P ^ 3 * (A - B * P) := by
  have hP : 0 ≤ P := h0.trans h1
  have k : 0 ≤ (P - p) * ((A - 4 / 3 * (B * P)) * (P ^ 2 + P * p + p ^ 2) +
      B * ((P ^ 3 + P ^ 2 * p + P * p ^ 2 - 3 * p ^ 3) / 3)) := by
    have a1 : p ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ h0 h1 3
    have a2 : p ^ 3 ≤ P ^ 2 * p := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0
      calc p ^ 3 = p ^ 2 * p := by ring
        _ ≤ _ := this
    have a3 : p ^ 3 ≤ P * p ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
      calc p ^ 3 = p * p ^ 2 := by ring
        _ ≤ _ := this
    refine mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hB (by linarith)))
  nlinarith

/-- The constants of the expansion of `log Q`. -/
def bb (p u : ℝ) : ℝ := 4 * u * (1 + 13 / 2 * p ^ 3)
def cc (p : ℝ) : ℝ := 8 * p ^ 3 - 12 * p ^ 4 + 52 * p ^ 6

variable {p u : ℝ}

theorem cc_bound (h0 : 0 ≤ p) (h1 : p ≤ 0.135336) : 0 ≤ cc p ∧ cc p ≤ 0.01613 := by
  have a := cub (A := 8) (B := 12) h0 h1 (by norm_num) (by norm_num)
  have b := pow_le_pow_left₀ h0 h1 6
  have c : 0 ≤ p ^ 3 * (8 - 12 * p) := mul_nonneg (by positivity) (by linarith)
  have d : 0 ≤ p ^ 6 := by positivity
  unfold cc
  constructor
  · nlinarith
  · norm_num at a b ⊢; nlinarith

theorem Q_lower (h0 : 0 ≤ p) (h1 : p ≤ 0.135336) (hu : 0 ≤ u) (hu1 : u ≤ 0.049788) (x : ℝ) :
    0.99898 - 0.199152 * |x| ≤ Qq p u x := by
  have a := pow_le_pow_left₀ h0 h1 4
  have b : -(0.199152 * |x|) ≤ 4 * u * x := by
    have b1 := neg_abs_le (4 * u * x)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * u)] at b1
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * u ≤ 0.199152) (abs_nonneg x)
    linarith
  have c : 0 ≤ 12 * p ^ 4 * x ^ 2 := by positivity
  unfold Qq; norm_num at a ⊢; linarith

theorem Q_ge (h0 : 0 ≤ p) (h1 : p ≤ 0.135336) (hu : 0 ≤ u) (hu1 : u ≤ 0.049788) {x : ℝ} (hx : |x| ≤ 1) :
    0.7998 ≤ Qq p u x := by
  have := Q_lower h0 h1 hu hu1 x; linarith

theorem quad_aux (y : ℝ) : 0.00301 * (1 - 3 / 2 * y ^ 2) + 0.0001 ≤ 0.0035 * (0.99898 - 0.199152 * y) := by
  nlinarith [sq_nonneg (y - 0.08)]

theorem cub_aux {x : ℝ} (hx : |x| ≤ 1) : |24 * x ^ 3 - 6 * x| ≤ 18 := by
  obtain ⟨l, r⟩ := abs_le.1 hx
  have a1 := mul_nonneg (by linarith : 0 ≤ 1 + x) (sq_nonneg (2 * x - 1))
  have a2 := mul_nonneg (by linarith : 0 ≤ 1 - x) (sq_nonneg (2 * x + 1))
  rw [abs_le]; constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- The derivative of `log Q - β x + c x²`, times `Q`. -/
theorem num_bound (h0 : 0 ≤ p) (h1 : p ≤ 0.135336) (hu : 0 ≤ u) (hu1 : u ≤ 0.049788) (hup : u ^ 2 = p ^ 3) {x : ℝ}
    (hx : |x| ≤ 1) :
    |4 * u + 24 * p ^ 4 * x + (2 * cc p * x - bb p u) * Qq p u x| ≤ 0.0035 * Qq p u x := by
  obtain ⟨c0, c1⟩ := cc_bound h0 h1
  have hQ := Q_lower h0 h1 hu hu1 x
  have p3 : 0 ≤ p ^ 3 := by positivity
  have p4 := pow_le_pow_left₀ h0 h1 4
  have p4' : 0 ≤ p ^ 4 := by positivity
  set a0 := 4 * u * (p ^ 3 * (13 / 2 - 3 * p - 39 / 2 * p ^ 4)) with ha0
  set a2 := 4 * u * (p ^ 3 * (16 - 36 * p + 104 * p ^ 3 - 78 * p ^ 4)) with ha2
  have e : 4 * u + 24 * p ^ 4 * x + (2 * cc p * x - bb p u) * Qq p u x =
      -a0 + a2 * x ^ 2 + p ^ 4 * cc p * (24 * x ^ 3 - 6 * x) := by
    have e1 : u * bb p u = 4 * p ^ 3 * (1 + 13 / 2 * p ^ 3) := by
      calc _ = 4 * u ^ 2 * (1 + 13 / 2 * p ^ 3) := by unfold bb; ring
        _ = _ := by rw [hup]
    have e2 : (2 * cc p * x - bb p u) * Qq p u x = (2 * cc p * x - bb p u) * (1 - 3 * p ^ 4 + 12 * p ^ 4 * x ^ 2)
        + 8 * u * cc p * x ^ 2 - 4 * (u * bb p u) * x := by unfold Qq; ring
    rw [e2, e1, ha0, ha2]; unfold bb cc; ring
  have u4 : 0 ≤ 4 * u := by positivity
  have u4' : 4 * u ≤ 0.199152 := by linarith
  have hp4s : p ^ 4 ≤ 0.00034 := p4.trans (by norm_num)
  have hp3s : p ^ 3 ≤ 0.00248 := (pow_le_pow_left₀ h0 h1 3).trans (by norm_num)
  have A0 : 0 ≤ p ^ 3 * (13 / 2 - 3 * p - 39 / 2 * p ^ 4) := mul_nonneg p3 (by linarith)
  have A0' : p ^ 3 * (13 / 2 - 3 * p - 39 / 2 * p ^ 4) ≤ 0.01511 := by
    have := cub (A := 13 / 2) (B := 3) h0 h1 (by norm_num) (by norm_num)
    have k : 0 ≤ p ^ 3 * p ^ 4 := by positivity
    norm_num at this ⊢; nlinarith
  have a0n : 0 ≤ a0 := mul_nonneg u4 A0
  have a0b : a0 ≤ 0.00301 := (mul_le_mul u4' A0' A0 (by norm_num)).trans (by norm_num)
  have a02 : 3 / 2 * a0 ≤ a2 := by
    have : 3 / 2 * (p ^ 3 * (13 / 2 - 3 * p - 39 / 2 * p ^ 4)) ≤ p ^ 3 * (16 - 36 * p + 104 * p ^ 3 - 78 * p ^ 4) := by
      calc _ = p ^ 3 * (3 / 2 * (13 / 2 - 3 * p - 39 / 2 * p ^ 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p3
    rw [ha0, ha2]; nlinarith [mul_le_mul_of_nonneg_left this u4]
  have a20 : a2 - a0 ≤ 0.00263 := by
    have k1 := cub (A := 19 / 2) (B := 33) h0 h1 (by norm_num) (by norm_num)
    have k2 : p ^ 3 * p ^ 3 ≤ 0.00248 * 0.00248 := mul_le_mul hp3s hp3s p3 (by norm_num)
    have k3 : 0 ≤ p ^ 3 * p ^ 4 := by positivity
    have k4 : p ^ 3 * (19 / 2 - 33 * p + 104 * p ^ 3 - 117 / 2 * p ^ 4) ≤ 0.0132 := by
      norm_num at k1 k2 ⊢; nlinarith
    have k5 : a2 - a0 = 4 * u * (p ^ 3 * (19 / 2 - 33 * p + 104 * p ^ 3 - 117 / 2 * p ^ 4)) := by rw [ha0, ha2]; ring
    rw [k5]
    calc _ ≤ 4 * u * 0.0132 := mul_le_mul_of_nonneg_left k4 u4
      _ ≤ _ := by linarith
  have x2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hx0 := abs_nonneg x
  have cubx := cub_aux hx
  have hd : |p ^ 4 * cc p * (24 * x ^ 3 - 6 * x)| ≤ 0.0001 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg p4' c0)]
    calc _ ≤ 0.00034 * 0.01613 * 18 := mul_le_mul (mul_le_mul hp4s c1 c0 (by norm_num)) cubx (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  rw [e, abs_le, x2]
  have y2 : |x| ^ 2 ≤ 1 := pow_le_one₀ hx0 hx
  constructor
  · have k : a0 - a2 * |x| ^ 2 ≤ 0.00301 * (1 - 3 / 2 * |x| ^ 2) ∨ a0 - a2 * |x| ^ 2 ≤ 0 := by
      have k1 := mul_le_mul_of_nonneg_right a02 (sq_nonneg |x|)
      rcases le_total 0 (1 - 3 / 2 * |x| ^ 2) with h | h
      · left; have := mul_le_mul_of_nonneg_right a0b h; linarith
      · right; have := mul_nonneg a0n (neg_nonneg.2 h); linarith
    rcases k with k | k
    · have := quad_aux |x|; linarith
    · linarith
  · have k : a2 * |x| ^ 2 ≤ a2 := mul_le_of_le_one_right (by linarith) y2
    linarith

/-- `log Q - β x + c x²` has Lipschitz constant `0.0035`. -/
theorem r3_lip (h0 : 0 ≤ p) (h1 : p ≤ 0.135336) (hu : 0 ≤ u) (hu1 : u ≤ 0.049788) (hup : u ^ 2 = p ^ 3) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(Real.log (Qq p u x) - bb p u * x + cc p * x ^ 2) - (Real.log (Qq p u y) - bb p u * y + cc p * y ^ 2)|
      ≤ 0.0035 * |x - y| := by
  have hQ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < Qq p u z := fun z hz => by
    have := Q_ge h0 h1 hu hu1 (abs_le.2 hz); linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 0.0035) (s := Set.Icc (-1 : ℝ) 1)
    (f := fun z => Real.log (Qq p u z) - bb p u * z + cc p * z ^ 2)
    (f' := fun z => (4 * u + 24 * p ^ 4 * z + (2 * cc p * z - bb p u) * Qq p u z) / Qq p u z)
    (fun z hz => by
      have d1 : HasDerivAt (fun z => Qq p u z) (4 * u + 24 * p ^ 4 * z) z := by
        have := (((hasDerivAt_id' z).const_mul (4 * u)).const_add (1 - 3 * p ^ 4)).add
          ((hasDerivAt_pow 2 z).const_mul (12 * p ^ 4))
        refine this.congr_deriv ?_
        push_cast; ring
      have := ((d1.log (hQ z hz).ne').sub ((hasDerivAt_id' z).const_mul (bb p u))).add ((hasDerivAt_pow 2 z).const_mul (cc p))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      have := (hQ z hz).ne'
      field_simp; push_cast; ring)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hQ z hz), div_le_iff₀ (hQ z hz)]
      exact num_bound h0 h1 hu hu1 hup (abs_le.2 hz))
    (convex_Icc _ _) (abs_le.1 hy) (abs_le.1 hx)
  simpa only [Real.norm_eq_abs] using key

theorem log_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) : |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ {a b : ℝ}, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 := hm.trans_le ha
    have hb0 := hm.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm hb)
  rw [abs_le]
  have := key hb ha
  rw [abs_sub_comm] at this
  exact ⟨by linarith, key ha hb⟩

/-! ### The heat kernel is close to a Wilson weight -/

theorem pu_bounds {t : ℝ} (h2 : 2 ≤ t) : Real.exp (-t) ≤ 0.135336 ∧ Real.exp (-(3 / 2 * t)) ≤ 0.049788 := by
  have a := Real.exp_one_gt_d9
  have key : ∀ (n : ℕ) (c : ℝ), 0 < c → c ≤ 2.718281 ^ n → Real.exp (-(n : ℝ)) ≤ c⁻¹ := fun n c h0 h => by
    rw [Real.exp_neg]
    refine inv_anti₀ h0 (h.trans ?_)
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) n
  constructor
  · have k := key 2 7.38905 (by norm_num) (by norm_num)
    refine (Real.exp_le_exp.2 (show -t ≤ -((2 : ℕ) : ℝ) by push_cast; linarith)).trans (k.trans (by norm_num))
  · have k := key 3 20.0855 (by norm_num) (by norm_num)
    refine (Real.exp_le_exp.2 (show -(3 / 2 * t) ≤ -((3 : ℕ) : ℝ) by push_cast; linarith)).trans (k.trans (by norm_num))

theorem hk_ge {t : ℝ} (h2 : 2 ≤ t) (g : S2) : 0.7997 ≤ hk t g := by
  obtain ⟨h1, hu1⟩ := pu_bounds h2
  have a := Q_ge (Real.exp_pos _).le h1 (Real.exp_pos _).le hu1 (abs_ht_le g)
  have b := (abs_le.1 (Tl_abs h2 g)).1
  rw [hk_split (by linarith)]; linarith

/-- The linear coefficient of `log (hk t)`. -/
def bt (t : ℝ) : ℝ := bb (Real.exp (-t)) (Real.exp (-(3 / 2 * t)))

theorem bt_bounds {t : ℝ} (h2 : 2 ≤ t) : 0 < bt t ∧ bt t ≤ 0.20237 := by
  obtain ⟨h1, hu1⟩ := pu_bounds h2
  have p0 := Real.exp_pos (-t)
  have u0 := Real.exp_pos (-(3 / 2 * t))
  have p3 := pow_le_pow_left₀ p0.le h1 3
  unfold bt bb
  refine ⟨by positivity, ?_⟩
  have k : 4 * Real.exp (-(3 / 2 * t)) * (1 + 13 / 2 * Real.exp (-t) ^ 3) ≤ 4 * 0.049788 * (1 + 13 / 2 * 0.135336 ^ 3) := by
    gcongr
  exact k.trans (by norm_num)

/-- `log (hk t)` minus its linear part, in differences. -/
theorem log_hk {t : ℝ} (h2 : 2 ≤ t) (g g' : S2) : ∃ e c : ℝ, |e| ≤ 0.00362 * |ht g - ht g'| ∧ 0 ≤ c ∧ c ≤ 0.01613 ∧
    (Real.log (hk t g) - bt t * ht g) - (Real.log (hk t g') - bt t * ht g') = -c * (ht g ^ 2 - ht g' ^ 2) + e := by
  obtain ⟨h1, hu1⟩ := pu_bounds h2
  have h0 : 0 < t := by linarith
  set p := Real.exp (-t) with hp
  set u := Real.exp (-(3 / 2 * t)) with hu
  have p0 : 0 ≤ p := (Real.exp_pos _).le
  have u0 : 0 ≤ u := (Real.exp_pos _).le
  have hup : u ^ 2 = p ^ 3 := by
    rw [hp, hu, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx := abs_ht_le g
  have hy := abs_ht_le g'
  have r := r3_lip p0 h1 u0 hu1 hup hx hy
  obtain ⟨c0, c1⟩ := cc_bound p0 h1
  have q1 := Q_ge p0 h1 u0 hu1 hx
  have q2 := Q_ge p0 h1 u0 hu1 hy
  have t1 := Tl_abs h2 g
  have t2 := Tl_abs h2 g'
  have t3 := Tl_lip h2 g g'
  set x := ht g
  set y := ht g'
  set A := Qq p u x
  set B := Qq p u y
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have e1 : hk t g = A * (1 + Tl t g / A) := by rw [hk_split h0, mul_add, mul_one, mul_div_cancel₀ _ A0.ne']
  have e2 : hk t g' = B * (1 + Tl t g' / B) := by rw [hk_split h0, mul_add, mul_one, mul_div_cancel₀ _ B0.ne']
  have dv : ∀ {T Q : ℝ}, 0.7998 ≤ Q → |T| ≤ 0.00007 → 0.999 ≤ 1 + T / Q := fun {T Q} hQ hT => by
    have hQ0 : 0 < Q := by linarith
    have : -0.001 ≤ T / Q := by rw [le_div_iff₀ hQ0]; have := (abs_le.1 hT).1; linarith
    linarith
  have a1 := dv q1 t1
  have a2 := dv q2 t2
  have hAB : |A - B| ≤ 0.2084 * |x - y| := by
    have : A - B = (4 * u + 12 * p ^ 4 * (x + y)) * (x - y) := by simp only [A, B]; unfold Qq; ring
    rw [this, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have p4 : p ^ 4 ≤ 0.00034 := (pow_le_pow_left₀ p0 h1 4).trans (by norm_num)
    have p4' : 0 ≤ p ^ 4 := by positivity
    have s1 := (abs_add_le x y).trans (add_le_add hx hy)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * u), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * p ^ 4)]
    have : 12 * p ^ 4 * |x + y| ≤ 12 * 0.00034 * (1 + 1) := by gcongr
    linarith
  have dT : |Tl t g / A - Tl t g' / B| ≤ 0.000112 * |x - y| := by
    have : Tl t g / A - Tl t g' / B = (Tl t g - Tl t g') / A + Tl t g' * (B - A) / (A * B) := by field_simp; ring
    rw [this]
    have m1 : |(Tl t g - Tl t g') / A| ≤ 0.00007 * |x - y| / 0.7998 := by
      rw [abs_div, abs_of_pos A0]
      exact div_le_div₀ (by positivity) t3 (by norm_num) q1
    have m2 : |Tl t g' * (B - A) / (A * B)| ≤ 0.00007 * (0.2084 * |x - y|) / (0.7998 * 0.7998) := by
      rw [abs_div, abs_of_pos (mul_pos A0 B0), abs_mul, abs_sub_comm]
      exact div_le_div₀ (by positivity) (mul_le_mul t2 hAB (abs_nonneg _) (by norm_num)) (by norm_num)
        (mul_le_mul q1 q2 (by norm_num) A0.le)
    have := abs_add_le ((Tl t g - Tl t g') / A) (Tl t g' * (B - A) / (A * B))
    have := abs_nonneg (x - y)
    norm_num at m1 m2 ⊢
    linarith
  have lT := log_sub_le (by norm_num : (0 : ℝ) < 0.999) a1 a2
  rw [add_sub_add_left_eq_sub] at lT
  refine ⟨((Real.log A - bb p u * x + cc p * x ^ 2) - (Real.log B - bb p u * y + cc p * y ^ 2)) +
    (Real.log (1 + Tl t g / A) - Real.log (1 + Tl t g' / B)), cc p, ?_, c0, c1, ?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add r (lT.trans (div_le_div_of_nonneg_right dT (by norm_num)))).trans ?_)
    have := abs_nonneg (x - y)
    norm_num; linarith
  · rw [e1, e2, Real.log_mul A0.ne' (by linarith), Real.log_mul B0.ne' (by linarith)]
    show (_ - bb p u * x) - (_ - bb p u * y) = _
    ring

theorem hk_lip {t : ℝ} (h2 : 2 ≤ t) (g g' : S2) :
    |(Real.log (hk t g) - bt t * ht g) - (Real.log (hk t g') - bt t * ht g')| ≤ 0.01975 * dq g g' := by
  obtain ⟨e, c, he, c0, c1, h⟩ := log_hk h2 g g'
  rw [h]
  have a := abs_ht_sub_le g g'
  have b := abs_ht_sq_sub_le g g'
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg c0]
  have := mul_le_mul c1 b (abs_nonneg _) (by norm_num)
  linarith

theorem osc_aux {a b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1) : 0.01613 * (b ^ 2 - a ^ 2) + 0.00362 * (a + b) ≤ 0.0201 := by
  nlinarith [sq_nonneg (a - 0.112), mul_nonneg hb0 (sub_nonneg.2 hb)]

theorem hk_osc {t : ℝ} (h2 : 2 ≤ t) (g g' : S2) :
    (Real.log (hk t g) - bt t * ht g) - (Real.log (hk t g') - bt t * ht g') ≤ 0.0201 := by
  obtain ⟨e, c, he, c0, c1, h⟩ := log_hk h2 g g'
  rw [h]
  have hx := abs_ht_le g
  have hy := abs_ht_le g'
  have he' := (le_abs_self e).trans (he.trans (mul_le_mul_of_nonneg_left (abs_sub (ht g) (ht g')) (by norm_num)))
  rcases le_total (ht g ^ 2) (ht g' ^ 2) with k | k
  · have k1 := mul_le_mul_of_nonneg_right c1 (sub_nonneg.2 k)
    have k2 := osc_aux (a := |ht g|) (abs_nonneg _) hy
    rw [sq_abs, sq_abs] at k2
    linarith
  · have k1 := mul_nonneg c0 (sub_nonneg.2 k)
    linarith

/-- The influence constant for `t ≥ 2`: twelve times it is below 1. -/
theorem K_bound {t : ℝ} (h2 : 2 ≤ t) : CC (6 * 0.0201) * bt t + 0.01975 ≤ 0.0807 := by
  obtain ⟨b0, b1⟩ := bt_bounds h2
  have e : Real.exp (6 * 0.0201) ≤ 1.1303 := by
    have a : Real.exp 0.03015 ≤ 1 / (1 - 0.03015) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    rw [show (6 * 0.0201 : ℝ) = (4 : ℕ) * 0.03015 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le a 4).trans (by norm_num)
  have h1 : eta (6 * 0.0201) ≤ 0.06515 := by unfold eta; linarith
  have h0 : 0 ≤ eta (6 * 0.0201) := eta_nonneg (by norm_num)
  have hC : CC (6 * 0.0201) ≤ 0.301 := by
    have := pow_le_pow_left₀ h0 h1 2
    unfold CC; norm_num at this ⊢; linarith
  have := mul_le_mul hC b1 b0.le (by norm_num)
  norm_num at this ⊢; linarith

theorem hk_defect {t : ℝ} (h2 : 2 ≤ t) {L : ℕ} (hL : 6 ≤ L) :
    |defectW UGroup.su2 (hk t) L| ≤ 6 * (2 * (L : ℝ)) ^ 4 * (8 * 0.2222 * (100 / 103) ^ ((L - 1) / 2 - 1)) := by
  obtain ⟨b0, b1⟩ := bt_bounds h2
  refine (near_defect (hk_cont (by linarith)) (fun x => by have := hk_ge h2 x; linarith) (hk_class t) b0.le (by linarith)
    (by norm_num) (hk_osc h2) (hk_lip h2) (K_bound h2) (by norm_num) (s := 103 / 100) (by norm_num) (by norm_num) hL).trans ?_
  rw [show ((103 / 100 : ℝ))⁻¹ = 100 / 103 by norm_num]
  gcongr
  linarith

/-- The bound for the box `2 R + 1` or `2 R + 2`. -/
def er2 (R : ℕ) : ℝ := 2731 * ((R : ℝ) + 1) ^ 4 * (100 / 103 : ℝ) ^ (R - 1)

theorem er2_le {R : ℕ} (hR : 2047 ≤ R) : er2 R ≤ 1 / 1000 := by
  induction R, hR using Nat.le_induction with
  | base =>
    have h : (100 / 103 : ℝ) ^ 2046 ≤ (0.228108 : ℝ) ^ 40 := by
      have h1 : (100 / 103 : ℝ) ^ 50 ≤ 0.228108 := by norm_num
      calc (100 / 103 : ℝ) ^ 2046 ≤ (100 / 103 : ℝ) ^ (50 * 40) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ = ((100 / 103 : ℝ) ^ 50) ^ 40 := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 40
    calc er2 2047 = 2731 * 2048 ^ 4 * (100 / 103 : ℝ) ^ 2046 := by unfold er2; norm_num
      _ ≤ 2731 * 2048 ^ 4 * (0.228108 : ℝ) ^ 40 := by gcongr
      _ ≤ _ := by norm_num
  | succ R hR ih =>
    refine le_trans ?_ ih
    have h : (2047 : ℝ) ≤ R := by exact_mod_cast hR
    have e : (100 / 103 : ℝ) ^ (R + 1 - 1) = (100 / 103 : ℝ) ^ (R - 1) * (100 / 103) := by
      rw [← pow_succ]; congr 1; omega
    unfold er2
    rw [e]
    have h1 : ((R : ℝ) + 1 + 1) ^ 4 * (100 / 103) ≤ ((R : ℝ) + 1) ^ 4 := by
      have : (R : ℝ) + 1 + 1 ≤ 2049 / 2048 * ((R : ℝ) + 1) := by linarith
      calc ((R : ℝ) + 1 + 1) ^ 4 * (100 / 103) ≤ (2049 / 2048 * ((R : ℝ) + 1)) ^ 4 * (100 / 103) := by gcongr
        _ = ((2049 / 2048) ^ 4 * (100 / 103)) * ((R : ℝ) + 1) ^ 4 := by ring
        _ ≤ 1 * ((R : ℝ) + 1) ^ 4 := by gcongr; norm_num
        _ = _ := one_mul _
    have h2 : (0 : ℝ) < (100 / 103 : ℝ) ^ (R - 1) := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]

/-- **Heat kernels at time `t ≥ 2` pass** on every box `L ≥ 4096`. -/
theorem hk_end2 {t : ℝ} (h2 : 2 ≤ t) {L : ℕ} (hL : 4096 ≤ L) : defectW UGroup.su2 (hk t) L ≤ 1 / 1000 := by
  refine (le_abs_self _).trans ((hk_defect h2 (by omega)).trans (le_trans ?_ (er2_le (R := (L - 1) / 2) (by omega))))
  set R := (L - 1) / 2 with hR
  have h1 : (L : ℝ) ≤ 2 * ((R : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 2 * (R + 1))
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * 0.2222 * (100 / 103 : ℝ) ^ (R - 1))
      ≤ 6 * (2 * (2 * ((R : ℝ) + 1))) ^ 4 * (8 * 0.2222 * (100 / 103 : ℝ) ^ (R - 1)) := by gcongr
    _ = (6 * 4 ^ 4 * 8 * 0.2222) * ((R : ℝ) + 1) ^ 4 * (100 / 103 : ℝ) ^ (R - 1) := by ring
    _ ≤ er2 R := by unfold er2; gcongr; norm_num

/-- **Any accuracy at `t ≥ 2`**: one box size serves all these times. -/
theorem hk_end2_small {δ : ℝ} (hδ : 0 < δ) : ∃ L₁ : ℕ, ∀ t, 2 ≤ t → ∀ L, L₁ ≤ L → |defectW UGroup.su2 (hk t) L| ≤ δ := by
  have hq : |(100 / 103 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have ht := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hq).comp (tendsto_add_atTop_nat 2)).const_mul
    (6 * 4 ^ 4 * 8 * 0.2222 * (103 / 100) ^ 2 : ℝ)
  rw [mul_zero] at ht
  obtain ⟨R₀, h⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hδ))
  refine ⟨2 * R₀ + 6, fun t h2 L hL => (hk_defect h2 (by omega)).trans ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, (L - 1) / 2 = k + 1 := ⟨(L - 1) / 2 - 1, by omega⟩
  refine le_trans ?_ (h k (by omega))
  have h4 : (L : ℝ) ≤ 2 * ((k : ℝ) + 2) := by exact_mod_cast (by omega : L ≤ 2 * (k + 2))
  rw [hk, Nat.add_sub_cancel]
  simp only [Function.comp]
  push_cast
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * 0.2222 * (100 / 103 : ℝ) ^ k)
      ≤ 6 * (2 * (2 * ((k : ℝ) + 2))) ^ 4 * (8 * 0.2222 * (100 / 103 : ℝ) ^ k) := by gcongr
    _ = 6 * 4 ^ 4 * 8 * 0.2222 * (103 / 100) ^ 2 * (((k : ℝ) + 2) ^ 4 * (100 / 103) ^ (k + 2)) := by
      rw [pow_add (100 / 103 : ℝ)]; ring

end YangMills.TrackHE

#print axioms YangMills.TrackHE.hk_end2
#print axioms YangMills.TrackHE.hk_end2_small
