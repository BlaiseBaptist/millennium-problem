import Mathlib

/-! # Energy of a harmonic function after a cutoff

Used in `FreeField.md`. For a Gaussian field with couplings `c` and mass terms `M`, the energy of `χ * u` is the
Cameron-Martin norm of a shift that equals `u` where `χ = 1`. If `u` is harmonic where `χ ≠ 0`, only the bonds on which `χ`
varies contribute. So the field far from a changed boundary is shifted by a small amount. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FreeField
open Finset

variable {V : Type*} [Fintype V]

/-- The energy of `f`: each bond is counted twice in the double sum, hence the factor `1/2`. -/
def energy (c : V → V → ℝ) (M f : V → ℝ) : ℝ :=
  1 / 2 * ∑ x, ∑ y, c x y * (f x - f y) ^ 2 + ∑ x, M x * f x ^ 2

/-- The equation of motion at `x`. -/
def motion (c : V → V → ℝ) (M u : V → ℝ) (x : V) : ℝ := ∑ y, c x y * (u x - u y) + M x * u x

/-- **Energy of a product.** -/
theorem energy_cutoff (c : V → V → ℝ) (symm : ∀ x y, c x y = c y x) (M χ u : V → ℝ) :
    energy c M (fun x => χ x * u x) =
      1 / 2 * ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * (u x * u y) + ∑ x, χ x ^ 2 * u x * motion c M u x := by
  have s : ∑ x, ∑ y, c x y * (χ y ^ 2 * u y * (u y - u x)) = ∑ x, ∑ y, c x y * (χ x ^ 2 * u x * (u x - u y)) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [symm y x]
  have e1 : ∑ x, ∑ y, c x y * (χ x * u x - χ y * u y) ^ 2 =
      ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * (u x * u y) + ∑ x, ∑ y, c x y * (χ x ^ 2 * u x * (u x - u y)) +
        ∑ x, ∑ y, c x y * (χ y ^ 2 * u y * (u y - u x)) := by
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, χ x ^ 2 * u x * motion c M u x =
      ∑ x, ∑ y, c x y * (χ x ^ 2 * u x * (u x - u y)) + ∑ x, M x * (χ x * u x) ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold motion
    rw [mul_add, mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun y _ => by ring) (by ring)
  unfold energy
  rw [e1, s, e2]
  ring

/-- **Only the bonds on which `χ` varies count**, if `u` solves the equation of motion where `χ ≠ 0`. -/
theorem energy_cutoff_harmonic (c : V → V → ℝ) (symm : ∀ x y, c x y = c y x) (M χ u : V → ℝ)
    (harm : ∀ x, χ x ≠ 0 → motion c M u x = 0) :
    energy c M (fun x => χ x * u x) = 1 / 2 * ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * (u x * u y) := by
  rw [energy_cutoff c symm, add_eq_left]
  refine sum_eq_zero fun x _ => ?_
  by_cases h : χ x = 0
  · simp [h]
  · rw [harm x h, mul_zero]

/-- **The bound used for the coupling.** If the bonds at `x` satisfy `∑ y, c x y * (χ x - χ y) ^ 2 ≤ g x`, the energy is at
most `∑ g x * u x ^ 2 / 2`. On the lattice `g ≤ 8 a ^ 4`, and it vanishes away from the cutoff. -/
theorem energy_cutoff_le (c : V → V → ℝ) (c0 : ∀ x y, 0 ≤ c x y) (symm : ∀ x y, c x y = c y x) (M χ u g : V → ℝ)
    (harm : ∀ x, χ x ≠ 0 → motion c M u x = 0) (hg : ∀ x, ∑ y, c x y * (χ x - χ y) ^ 2 ≤ g x) :
    energy c M (fun x => χ x * u x) ≤ 1 / 2 * ∑ x, g x * u x ^ 2 := by
  rw [energy_cutoff_harmonic c symm M χ u harm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have w0 : ∀ x y, 0 ≤ c x y * (χ x - χ y) ^ 2 := fun x y => mul_nonneg (c0 x y) (sq_nonneg _)
  have s : ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * u y ^ 2 = ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * u x ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [symm y x]; ring
  calc ∑ x, ∑ y, c x y * (χ x - χ y) ^ 2 * (u x * u y)
      ≤ ∑ x, ∑ y, (1 / 2 * (c x y * (χ x - χ y) ^ 2 * u x ^ 2) + 1 / 2 * (c x y * (χ x - χ y) ^ 2 * u y ^ 2)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => by nlinarith [mul_nonneg (w0 x y) (sq_nonneg (u x - u y))]
    _ = ∑ x, (∑ y, c x y * (χ x - χ y) ^ 2) * u x ^ 2 := by
        simp_rw [sum_add_distrib, ← mul_sum]
        rw [s]
        simp_rw [sum_mul]
        ring
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)

end YangMills.FreeField

#print axioms YangMills.FreeField.energy_cutoff_harmonic
#print axioms YangMills.FreeField.energy_cutoff_le
