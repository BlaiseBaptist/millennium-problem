import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Track Y: a polynomial bounded at equispaced real nodes is bounded nearby

`lagrange_bound`: if `deg p ≤ n`, `‖p (x₀ + h j)‖ ≤ η` for `j = 0..n` (real nodes, `h ≠ 0`) and
`‖z − (x₀ + h j)‖ ≤ A` for all these `j`, then `‖p z‖ ≤ η (A/|h|)ⁿ 2ⁿ / n!`.

`lagrange_bound_exp`: with `h = -ρ/(n+1)` and `‖z − x₀‖ ≤ ρ`: `‖p z‖ ≤ η 4ⁿ e^(n+1)`.
The point is that the growth is only geometric in `n`.
-/

set_option autoImplicit false

open Finset Polynomial

namespace YangMills.TrackY

theorem prod_succ_eq_factorial (i : ℕ) : ∏ j ∈ range i, ((j : ℝ) + 1) = (i.factorial : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- `∏_{j ≤ n, j ≠ i} |i − j| = i! (n − i)!`. -/
theorem prod_abs_sub {n i : ℕ} (hi : i ≤ n) :
    ∏ j ∈ (range (n + 1)).erase i, |(i : ℝ) - j| = (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
  set g : ℕ → ℝ := fun j => if j = i then 1 else |(i : ℝ) - j| with hg
  have h1 : ∏ j ∈ (range (n + 1)).erase i, |(i : ℝ) - j| = ∏ j ∈ (range (n + 1)).erase i, g j :=
    prod_congr rfl fun j hj => by simp [hg, (mem_erase.1 hj).1]
  rw [h1, prod_erase _ (by simp [hg]), ← prod_range_mul_prod_Ico g (Nat.le_succ_of_le hi),
    prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_le hi)]
  have ha : ∏ j ∈ range i, g j = (i.factorial : ℝ) := by
    rw [← prod_succ_eq_factorial, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < i := mem_range.1 hj
    have hne : i - 1 - j ≠ i := by omega
    simp only [hg, hne, if_false]
    have : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this, abs_of_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    ring
  have hb : ∏ j ∈ Ico (i + 1) (n + 1), g j = ((n - i).factorial : ℝ) := by
    rw [prod_Ico_eq_prod_range, ← prod_succ_eq_factorial]
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
    refine prod_congr rfl fun j _ => ?_
    have hne : i + 1 + j ≠ i := by omega
    simp only [hg, hne, if_false]
    push_cast
    rw [show (i : ℝ) - (i + 1 + j) = -((j : ℝ) + 1) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [ha, hb]
  simp [hg]

theorem sum_inv_factorial (n : ℕ) :
    ∑ i ∈ range (n + 1), ((i.factorial : ℝ) * ((n - i).factorial : ℝ))⁻¹
      = 2 ^ n / (n.factorial : ℝ) := by
  have h2 : ((2 : ℝ)) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℝ) := by
    have := Nat.sum_range_choose n
    exact_mod_cast this.symm
  rw [h2, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h := Nat.choose_mul_factorial_mul_factorial hi'
  have h' : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by exact_mod_cast h
  have p1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have p2 : (0 : ℝ) < (n - i).factorial := by exact_mod_cast (n - i).factorial_pos
  have p3 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have p4 : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi'
  rw [← h']
  field_simp

/-- A polynomial of degree `≤ n`, bounded by `η` at `n + 1` equispaced real nodes, is bounded by
`η (A/|h|)ⁿ 2ⁿ/n!` at any point within `A` of all the nodes. -/
theorem lagrange_bound (n : ℕ) (p : ℂ[X]) (hp : p.degree < (n + 1 : ℕ)) {x₀ h η A : ℝ}
    (hh : h ≠ 0)
    (hη : ∀ j ∈ range (n + 1), ‖p.eval ((x₀ + h * j : ℝ) : ℂ)‖ ≤ η) (z : ℂ)
    (hz : ∀ j ∈ range (n + 1), ‖z - ((x₀ + h * j : ℝ) : ℂ)‖ ≤ A) :
    ‖p.eval z‖ ≤ η * ((A / |h|) ^ n * (2 ^ n / (n.factorial : ℝ))) := by
  set v : ℕ → ℂ := fun j => ((x₀ + h * j : ℝ) : ℂ) with hv
  have hinj : Set.InjOn v (range (n + 1) : Set ℕ) := by
    intro a _ b _ hab
    simp only [hv] at hab
    have : x₀ + h * a = x₀ + h * b := by exact_mod_cast hab
    have : (a : ℝ) = b := mul_left_cancel₀ hh (by linarith)
    exact_mod_cast this
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (by simp))
  have hrep := Lagrange.eq_interpolate (s := range (n + 1)) (v := v) (f := p) hinj
    (by simpa using hp)
  have hev : p.eval z = ∑ i ∈ range (n + 1), p.eval (v i) *
      ∏ j ∈ (range (n + 1)).erase i, ((v i - v j)⁻¹ * (z - v j)) := by
    conv_lhs => rw [hrep]
    simp [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finsetSum,
      eval_prod]
  have habs : 0 < |h| := abs_pos.2 hh
  rw [hev]
  calc ‖∑ i ∈ range (n + 1), p.eval (v i) *
          ∏ j ∈ (range (n + 1)).erase i, ((v i - v j)⁻¹ * (z - v j))‖
      ≤ ∑ i ∈ range (n + 1), η * ((A / |h|) ^ n *
          ((i.factorial : ℝ) * ((n - i).factorial : ℝ))⁻¹) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [norm_mul, norm_prod]
        refine mul_le_mul (hη i hi) ?_ (prod_nonneg fun _ _ => norm_nonneg _) hη0
        have hcard : #((range (n + 1)).erase i) = n := by
          rw [card_erase_of_mem hi, card_range]; rfl
        calc ∏ j ∈ (range (n + 1)).erase i, ‖(v i - v j)⁻¹ * (z - v j)‖
            ≤ ∏ j ∈ (range (n + 1)).erase i, (A / |h|) * (|(i : ℝ) - j|)⁻¹ := by
              refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
              have hj' := mem_erase.1 hj
              have hd : ‖v i - v j‖ = |h| * |(i : ℝ) - j| := by
                simp only [hv]
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
                congr 1; ring
              rw [norm_mul, norm_inv, hd, mul_inv, div_eq_mul_inv]
              have h1 : 0 ≤ |h|⁻¹ * (|(i : ℝ) - j|)⁻¹ := by positivity
              calc |h|⁻¹ * (|(i : ℝ) - j|)⁻¹ * ‖z - v j‖
                  ≤ |h|⁻¹ * (|(i : ℝ) - j|)⁻¹ * A :=
                    mul_le_mul_of_nonneg_left (hz j hj'.2) h1
                _ = A * |h|⁻¹ * (|(i : ℝ) - j|)⁻¹ := by ring
          _ = (A / |h|) ^ n * ((i.factorial : ℝ) * ((n - i).factorial : ℝ))⁻¹ := by
              rw [prod_mul_distrib, prod_const, hcard, prod_inv_distrib, prod_abs_sub hi']
    _ = η * ((A / |h|) ^ n * (2 ^ n / (n.factorial : ℝ))) := by
        rw [← mul_sum, ← mul_sum, sum_inv_factorial]

/-- The same with nodes `x₀ − ρ j/(n+1)` and `‖z − x₀‖ ≤ ρ`: growth `4ⁿ e^(n+1)`. -/
theorem lagrange_bound_exp (n : ℕ) (p : ℂ[X]) (hp : p.degree < (n + 1 : ℕ)) {x₀ ρ η : ℝ}
    (hρ : 0 < ρ)
    (hη : ∀ j ∈ range (n + 1), ‖p.eval ((x₀ + -(ρ / (n + 1)) * j : ℝ) : ℂ)‖ ≤ η) (z : ℂ)
    (hz : ‖z - (x₀ : ℂ)‖ ≤ ρ) :
    ‖p.eval z‖ ≤ η * (4 ^ n * Real.exp (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hh : -(ρ / (n + 1 : ℝ)) ≠ 0 := by
    have : 0 < ρ / (n + 1 : ℝ) := div_pos hρ hn
    linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (by simp))
  have hA : ∀ j ∈ range (n + 1), ‖z - ((x₀ + -(ρ / (n + 1)) * j : ℝ) : ℂ)‖ ≤ 2 * ρ := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    have e : z - ((x₀ + -(ρ / (n + 1)) * j : ℝ) : ℂ) = (z - (x₀ : ℂ)) + ((ρ / (n + 1) * j : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ρ / (n + 1) * j ≤ ρ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      nlinarith
    linarith
  refine (lagrange_bound n p hp hh hη z hA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hη0
  have e1 : 2 * ρ / |(-(ρ / (n + 1 : ℝ)))| = 2 * (n + 1) := by
    rw [abs_neg, abs_of_pos (div_pos hρ hn)]
    field_simp
  rw [e1]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hexp := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) hn.le n
  calc (2 * ((n : ℝ) + 1)) ^ n * (2 ^ n / (n.factorial : ℝ))
      = 4 ^ n * (((n : ℝ) + 1) ^ n / n.factorial) := by
        rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    _ ≤ 4 ^ n * Real.exp (n + 1) := by gcongr

end YangMills.TrackY

#print axioms YangMills.TrackY.lagrange_bound_exp
