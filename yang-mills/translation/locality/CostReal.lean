import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # The form of the error, in real numbers

Choice of the order `k` and of the radius `ball s` from the side `s` of the smaller torus, so that both errors of
`cover_cost_local` become exponential in `s / (4 B + 2)`; and the passage to a power of the spacing with a factor that
tends to zero with the period, as `powerErr` in `MassGap/Winding.lean` asks. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Real

/-- The radius of the balls that are compared, for side `s`. -/
def ball (s : ℕ) : ℕ := (s - 11) / 20

/-- The rate of decay in `s / (4 B + 2)`. -/
def costRate (g a : ℝ) : ℝ := min (g / 4) (a / 40)

lemma costRate_pos {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : 0 < costRate g a := lt_min (by positivity) (by positivity)

lemma ball_fine {s : ℕ} (hs : 100 ≤ s) : 10 * (2 * ball s + 1) < s := by unfold ball; omega

lemma ball_large {s : ℕ} (hs : 100 ≤ s) : s ≤ 40 * ball s := by unfold ball; omega

/-- An order that the source allows and that grows with the side. -/
lemma order_room {s B : ℕ} (hs : 100 * (1 + B) ≤ s) :
    10 * (s / (16 * B + 8) + 1) * B + 10 < s ∧ s < (s / (16 * B + 8) + 1) * (16 * B + 8) := by
  have h1 : s / (16 * B + 8) * (16 * B + 8) ≤ s := Nat.div_mul_le_self _ _
  have h2 : s < (s / (16 * B + 8) + 1) * (16 * B + 8) := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
  refine ⟨?_, h2⟩
  generalize s / (16 * B + 8) = k at h1 h2
  have h3 : 10 * (k + 1) * B = 10 * (k * B) + 10 * B := by ring
  have h4 : k * (16 * B + 8) = 16 * (k * B) + 8 * k := by ring
  omega

lemma side_share {s B : ℕ} : 0 ≤ (s : ℝ) / (4 * B + 2) := by positivity

/-- The determinant error. -/
lemma det_form {s B : ℕ} {g b : ℝ} (hs : 100 * (1 + B) ≤ s) (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 ≤ b) (a : ℝ) :
    b * ((1 - g) ^ (s / (16 * B + 8) + 1) / g) ≤ b / g * exp (-(costRate g a * ((s : ℝ) / (4 * B + 2)))) := by
  have h1 : (s : ℝ) / (4 * B + 2) ≤ 4 * (((s / (16 * B + 8) : ℕ) : ℝ) + 1) := by
    have h := (order_room hs).2
    have h' : (s : ℝ) < (((s / (16 * B + 8) : ℕ) : ℝ) + 1) * (16 * B + 8) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : (1 - g) ^ (s / (16 * B + 8) + 1) ≤ exp (-(costRate g a * ((s : ℝ) / (4 * B + 2)))) := by
    refine (pow_le_pow_left₀ (sub_nonneg.2 hg1) (one_sub_le_exp_neg g) _).trans ?_
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    have h3 : costRate g a * ((s : ℝ) / (4 * B + 2)) ≤ g / 4 * ((s : ℝ) / (4 * B + 2)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) side_share
    nlinarith
  calc _ = b / g * (1 - g) ^ (s / (16 * B + 8) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The error of the gas when the ball has room. -/
lemma gas_form {s B : ℕ} {a : ℝ} (hs : 100 ≤ s) (ha : 0 ≤ a) (g : ℝ) (h : ℕ) :
    exp (-(a * (((ball s : ℝ) - 2 * B) / (4 * B + 2)))) ≤
      exp (a * (h + 3)) * exp (-(costRate g a * ((s : ℝ) / (4 * B + 2)))) := by
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h0 : (0 : ℝ) < 4 * B + 2 := by positivity
  have h1 : (s : ℝ) / (4 * B + 2) / 40 - 1 / 2 ≤ ((ball s : ℝ) - 2 * B) / (4 * B + 2) := by
    have h2 : (s : ℝ) ≤ 40 * ball s := by exact_mod_cast ball_large hs
    rw [le_div_iff₀ h0, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h0.ne']
    linarith
  have h3 : costRate g a * ((s : ℝ) / (4 * B + 2)) ≤ a / 40 * ((s : ℝ) / (4 * B + 2)) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) side_share
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 : 0 ≤ a * h := by positivity
  nlinarith

/-- When the ball has no room, the side is at most a multiple of `B` and the trivial bound is of the same form. -/
lemma gas_trivial {s B h : ℕ} {a : ℝ} (hs : 100 ≤ s) (ha : 0 ≤ a) (g : ℝ)
    (hbad : ¬ 2 * (ball s + h * B + B + 5) < s) :
    1 ≤ exp (a * (h + 3)) * exp (-(costRate g a * ((s : ℝ) / (4 * B + 2)))) := by
  rw [← exp_add]
  refine one_le_exp ?_
  have h1 : s ≤ 3 * ((h + 1) * B) := by
    have : (h + 1) * B = h * B + B := by ring
    unfold ball at hbad; omega
  have h2 : (s : ℝ) / (4 * B + 2) ≤ h + 3 := by
    have h1' : (s : ℝ) ≤ 3 * ((h + 1) * B) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ h * B := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h), (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have h3 : costRate g a * ((s : ℝ) / (4 * B + 2)) ≤ a / 40 * ((s : ℝ) / (4 * B + 2)) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) side_share
  have h4 : a / 40 * ((s : ℝ) / (4 * B + 2)) ≤ a / 40 * (h + 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : 0 ≤ a * (h + 3) := by positivity
  linarith

/-- **From the exponential to a power of the spacing.** `d` is the inverse spacing, `q` the period, `κ` the rate per unit
of side. If the constants of the level grow at most like `A ≤ A₀ d ^ u` and `κ d ≥ s √d`, the error is
`e q / d ^ P` with `e q = A₀ (2 (u + P))! / (s q) ^ (2 (u + P))`. -/
theorem power_form {A A₀ κ s d q : ℝ} {u P : ℕ} (hA₀ : 0 ≤ A₀) (hd : 1 ≤ d) (hq : 0 < q) (hs : 0 < s)
    (hA : A ≤ A₀ * d ^ u) (hκ : s * √d ≤ κ * d) :
    A * exp (-(κ * (q * d))) ≤ A₀ * ((2 * (u + P)).factorial / (s * q) ^ (2 * (u + P))) / d ^ P := by
  have hd0 : 0 < d := by linarith
  have h1 : exp (-(κ * (q * d))) ≤ exp (-(s * q * √d)) := exp_le_exp.2 (by nlinarith)
  have hz : 0 < s * q * √d := by positivity
  have h2 : exp (-(s * q * √d)) ≤ (2 * (u + P)).factorial / (s * q * √d) ^ (2 * (u + P)) := by
    have h3 := pow_div_factorial_le_exp _ hz.le (2 * (u + P))
    rw [exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) h3
  have h4 : (s * q * √d) ^ (2 * (u + P)) = (s * q) ^ (2 * (u + P)) * (d ^ u * d ^ P) := by
    rw [mul_pow, pow_mul √d, sq_sqrt hd0.le, pow_add]
  calc _ ≤ A₀ * d ^ u * exp (-(κ * (q * d))) := mul_le_mul_of_nonneg_right hA (exp_pos _).le
    _ ≤ A₀ * d ^ u * ((2 * (u + P)).factorial / (s * q * √d) ^ (2 * (u + P))) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by rw [h4]; field_simp

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.det_form
#print axioms YangMills.Locality.Source.gas_form
#print axioms YangMills.Locality.Source.gas_trivial
#print axioms YangMills.Locality.Source.power_form
