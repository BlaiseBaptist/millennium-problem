import YangMills.TrackBE.Lattice
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Track BE: the Fourier coefficients of the U(1) Wilson weight

`bes h k = Σ_i P(i) P(i - k)`, `P(i) = h^i / i!`, is the Bessel function `I_k(2h)`. We prove
`bes (k+1) bes (k-1) ≥ (1 - 2/h) bes(k)²` (`bes_turan`), that is `LC (8/β)` at `h = β/2`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackBE

/-- `h^i / i!` for `i ≥ 0`, zero otherwise. -/
def poi (h : ℝ) (i : ℤ) : ℝ := if 0 ≤ i then h ^ i.toNat / i.toNat.factorial else 0

/-- The Bessel function `I_k(2h)`. -/
def bes (h : ℝ) (k : ℤ) : ℝ := ∑' i, poi h i * poi h (i - k)

variable {h : ℝ}

theorem poi_nonneg (hh : 0 < h) (i : ℤ) : 0 ≤ poi h i := by unfold poi; split_ifs <;> positivity

theorem poi_pos (hh : 0 < h) {i : ℤ} (hi : 0 ≤ i) : 0 < poi h i := by
  unfold poi; rw [if_pos hi]; positivity

theorem poi_nat (h : ℝ) (n : ℕ) : poi h n = h ^ n / n.factorial := by simp [poi]

theorem poi_neg (h : ℝ) (n : ℕ) : poi h (-((n : ℤ) + 1)) = 0 := by
  unfold poi; rw [if_neg (by omega)]

theorem poi_hasSum (h : ℝ) : HasSum (poi h) (Real.exp h) := by
  have h1 : HasSum (fun n : ℕ => poi h n) (Real.exp h) := by
    simp only [poi_nat]
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp h
  have h2 : HasSum (fun n : ℕ => poi h (-((n : ℤ) + 1))) 0 := by
    simp only [poi_neg]; exact hasSum_zero
  simpa using h1.of_nat_of_neg_add_one h2

theorem poi_step (h : ℝ) (i : ℤ) : (i : ℝ) * poi h i = h * poi h (i - 1) := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · unfold poi; rw [if_neg (by omega), if_neg (by omega)]; ring
  · subst hi; unfold poi; rw [if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - 1)]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨(i - 1).toNat, by omega⟩
    rw [add_sub_cancel_right, poi_nat, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      poi_nat, Nat.factorial_succ]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem bes_summable (hh : 0 < h) (k l : ℤ) : Summable fun i => poi h (i - l) * poi h (i - k) := by
  have hs := (poi_hasSum h).summable
  have hs' : Summable fun i => poi h (i - l) := ((Equiv.subRight l).summable_iff (f := poi h)).2 hs
  refine (hs'.mul_right (∑' j, poi h j)).of_nonneg_of_le
    (fun i => mul_nonneg (poi_nonneg hh _) (poi_nonneg hh _)) fun i => ?_
  exact mul_le_mul_of_nonneg_left (hs.le_tsum _ fun j _ => poi_nonneg hh j) (poi_nonneg hh _)

theorem bes_shift (h : ℝ) (k l : ℤ) :
    ∑' i, poi h (i - l) * poi h (i - k) = bes h (k - l) := by
  unfold bes
  rw [← (Equiv.subRight l).tsum_eq fun i => poi h i * poi h (i - (k - l))]
  refine tsum_congr fun i => ?_
  simp only [Equiv.subRight_apply]
  congr 2; ring

theorem bes_pos (hh : 0 < h) (k : ℤ) : 0 < bes h k := by
  have hs := bes_summable hh k 0
  simp only [sub_zero] at hs
  exact hs.tsum_pos (fun i => mul_nonneg (poi_nonneg hh _) (poi_nonneg hh _)) (max k 0)
    (mul_pos (poi_pos hh (le_max_right _ _)) (poi_pos hh (sub_nonneg.2 (le_max_left _ _))))

theorem bes_symm (h : ℝ) (k : ℤ) : bes h (-k) = bes h k := by
  have := bes_shift h 0 k
  rw [zero_sub] at this
  rw [← this]
  unfold bes
  refine tsum_congr fun i => ?_
  rw [sub_zero, mul_comm]

/-- The recurrence `k I_k = h (I_{k-1} - I_{k+1})`. -/
theorem bes_rec (hh : 0 < h) (k : ℤ) : (k : ℝ) * bes h k = h * (bes h (k - 1) - bes h (k + 1)) := by
  have s1 := bes_summable hh k 1
  have s2 := bes_summable hh (k + 1) 0
  simp only [sub_zero] at s2
  have e1 := bes_shift h k 1
  have e2 : ∑' i, poi h i * poi h (i - (k + 1)) = bes h (k + 1) := rfl
  rw [← e1, ← e2, ← s1.tsum_sub s2, ← tsum_mul_left]
  unfold bes
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have h1 := poi_step h i
  have h2 := poi_step h (i - k)
  rw [show i - k - 1 = i - (k + 1) by ring] at h2
  push_cast at h2
  linear_combination poi h (i - k) * h1 - poi h i * h2

/-! ## Ratios -/

/-- `I_{k+1}/I_k` for `k ≥ 0`. -/
def rat (h : ℝ) (k : ℕ) : ℝ := bes h (k + 1) / bes h k

theorem rat_pos (hh : 0 < h) (k : ℕ) : 0 < rat h k := div_pos (bes_pos hh _) (bes_pos hh _)

theorem rat_rec (hh : 0 < h) (k : ℕ) : rat h k * (rat h (k + 1) + (k + 1) / h) = 1 := by
  have h1 := bes_rec hh (k + 1)
  rw [add_sub_cancel_right] at h1
  have a := bes_pos hh k
  have b := bes_pos hh (k + 1)
  unfold rat
  push_cast at h1 ⊢
  field_simp
  linarith

theorem rat_le (hh : 0 < h) (k : ℕ) : rat h k ≤ h / (k + 1) := by
  have h1 := rat_rec hh k
  have h2 := mul_pos (rat_pos hh k) (rat_pos hh (k + 1))
  rw [le_div_iff₀ (by positivity)]
  have : rat h k * ((k + 1) / h) ≤ 1 := by linarith
  rw [mul_div_assoc', div_le_one hh] at this
  exact this

/-- The increment `g_k = R_{k+1} - R_k` satisfies `g_k = -R_k R_{k+1} (g_{k+1} + 1/h)`. -/
theorem gap_rec (hh : 0 < h) (k : ℕ) : rat h (k + 1) - rat h k =
    -(rat h k * rat h (k + 1)) * (rat h (k + 2) - rat h (k + 1) + 1 / h) := by
  have h1 := rat_rec hh k
  have h2 := rat_rec hh (k + 1)
  push_cast at h2
  have e : ((k : ℝ) + 1 + 1) / h = (k + 1) / h + 1 / h := by ring
  rw [e] at h2
  rw [show k + 1 + 1 = k + 2 by ring] at h2
  linear_combination rat h k * h2 - rat h (k + 1) * h1

theorem gap_bounds (hh : 0 < h) (k : ℕ) :
    -(1 / h) ≤ rat h (k + 1) - rat h k ∧ rat h (k + 1) - rat h k ≤ 0 := by
  have hprod : ∀ k, rat h k * rat h (k + 1) ≤ 1 := fun k => by
    have h1 := rat_rec hh k
    have := mul_pos (rat_pos hh k) (show (0 : ℝ) < (k + 1) / h by positivity)
    linarith
  have hinv : 0 < 1 / h := by positivity
  have step : ∀ k, (-(1 / h) ≤ rat h (k + 2) - rat h (k + 1) ∧ rat h (k + 2) - rat h (k + 1) ≤ 0) →
      (-(1 / h) ≤ rat h (k + 1) - rat h k ∧ rat h (k + 1) - rat h k ≤ 0) := by
    intro k ⟨a, b⟩
    have p0 := mul_pos (rat_pos hh k) (rat_pos hh (k + 1))
    have p1 := hprod k
    rw [gap_rec hh k]
    constructor <;> nlinarith
  -- far out the ratios are small
  obtain ⟨K, hK⟩ := exists_nat_ge (h ^ 2)
  have small : ∀ k, K ≤ k → rat h k ≤ 1 / h := by
    intro k hk
    refine (rat_le hh k).trans ?_
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) hh]; nlinarith
  have base : ∀ k, K ≤ k →
      (-(1 / h) ≤ rat h (k + 1) - rat h k ∧ rat h (k + 1) - rat h k ≤ 0) := by
    intro k hk
    have a := rat_pos hh (k + 1)
    refine ⟨by linarith [small k hk], ?_⟩
    rw [gap_rec hh k]
    have b := small (k + 1) (by omega)
    have c := rat_pos hh (k + 2)
    have p0 := mul_pos (rat_pos hh k) (rat_pos hh (k + 1))
    have : 0 ≤ rat h (k + 2) - rat h (k + 1) + 1 / h := by linarith
    nlinarith
  rcases le_total K k with hk | hk
  · exact base k hk
  · induction hk using Nat.decreasingInduction with
    | self => exact base K le_rfl
    | of_succ k _ ih => exact step k ih

/-- Turán-type lower bound, `k ≥ 0`. -/
theorem bes_turan_nat (hh : 1 ≤ h) (k : ℕ) :
    (1 - 2 / h) * bes h k ^ 2 ≤ bes h (k + 1) * bes h ((k : ℤ) - 1) := by
  have h0 : 0 < h := by linarith
  have hr := bes_rec h0 k
  have b := bes_pos h0 k
  have R := rat_pos h0 k
  obtain ⟨g1, g2⟩ := gap_bounds h0 k
  have hq := rat_rec h0 k
  have hinv : 1 / h ≤ 1 := (div_le_one h0).2 hh
  have hinv0 : 0 < 1 / h := by positivity
  have e1 : bes h (k + 1) = rat h k * bes h k := by unfold rat; field_simp
  have e2 : bes h ((k : ℤ) - 1) = (rat h k + k / h) * bes h k := by
    have : bes h ((k : ℤ) - 1) = bes h (k + 1) + k / h * bes h k := by
      push_cast at hr; field_simp; linarith
    rw [this, e1]; ring
  have R2 : rat h k ≤ 2 := by
    by_contra! hc
    have : 0 < rat h k * ((k + 1) / h) := by positivity
    nlinarith
  have key : 1 - 2 / h ≤ rat h k * (rat h k + k / h) := by
    have e3 : ((k : ℝ) + 1) / h = k / h + 1 / h := by ring
    rw [e3] at hq
    have : 2 / h = 2 * (1 / h) := by ring
    rw [this]
    nlinarith
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg (bes h k))]

theorem bes_turan (hh : 1 ≤ h) (k : ℤ) :
    (1 - 2 / h) * bes h k ^ 2 ≤ bes h (k + 1) * bes h (k - 1) := by
  rcases le_total 0 k with hk | hk
  · lift k to ℕ using hk
    exact bes_turan_nat hh k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    have := bes_turan_nat hh n
    rw [bes_symm, show -(n : ℤ) + 1 = -((n : ℤ) - 1) by ring, bes_symm,
      show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, bes_symm, mul_comm (bes h ((n : ℤ) - 1))]
    exact this

/-- The Wilson coefficients satisfy `LC (4/h)`, `h ≥ 4`. -/
theorem bes_LC (hh : 4 ≤ h) : LC (4 / h) (bes h) := by
  intro k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (bes_turan (by linarith) k)
  have h0 : 0 < h := by linarith
  set y := 2 / h with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ h0]; linarith
  rw [show 4 / h = 2 * y by rw [hy]; ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h2 : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  refine le_trans ?_ h2
  rw [inv_le_comm₀ (by linarith) (by linarith), ← one_div, div_le_iff₀ (by linarith)]
  nlinarith

end YangMills.TrackBE
