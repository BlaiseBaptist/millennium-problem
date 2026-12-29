import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # A gapped ring with an observable whose correlation does not decay

The ring of `n` two-state spins with transfer matrix `chainStep q`, `0 < q < 1`, has the gap `-log q`, uniformly in `n`. The function
`q s s' / (1 + q s s')` of two neighbouring spins stands for the operator `chainLoop q`, which commutes with the transfer matrix. Its
connected correlation is `q ^ n / (1 + q ^ n) ^ 2` **at every distance** (`chain_correlation`). It is small because `n` is
large, not because the distance is. `Cluster.md` uses many such rings, with the observable multiplied by `q ^ (-n/2)`. -/

set_option autoImplicit false
namespace YangMills.LocalBox
open Matrix

/-- The transfer matrix: `(1 + q s s') / 2`. -/
noncomputable def chainStep (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![(1 + q) / 2, (1 - q) / 2; (1 - q) / 2, (1 + q) / 2]

/-- The observable. The two states are `s = 1` and `s = -1`. -/
noncomputable def chainFun (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![q / (1 + q), -q / (1 - q); -q / (1 - q), q / (1 + q)]

/-- Its operator: the entries of the transfer matrix times the observable. -/
noncomputable def chainLoop (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => chainStep q i j * chainFun q i j

theorem chainStep_pow (q : ℝ) (k : ℕ) : chainStep q ^ k = chainStep (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [chainStep]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [chainStep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem chainLoop_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : chainLoop q = !![q / 2, -q / 2; -q / 2, q / 2] := by
  have a : 1 + q ≠ 0 := by linarith
  have b : 1 - q ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [chainLoop, chainFun, chainStep] <;> field_simp

/-- **The connected correlation does not depend on the distance `a + 1`** on a ring of `a + b + 2` spins. -/
theorem chain_correlation {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (a b : ℕ) :
    trace (chainLoop q * chainStep q ^ a * chainLoop q * chainStep q ^ b) / trace (chainStep q ^ (a + b + 2)) -
      (trace (chainLoop q * chainStep q ^ (a + b + 1)) / trace (chainStep q ^ (a + b + 2))) ^ 2 =
        q ^ (a + b + 2) / (1 + q ^ (a + b + 2)) ^ 2 := by
  have hp : 0 < q ^ (a + b + 2) := pow_pos h0 _
  have t : trace (chainStep q ^ (a + b + 2)) = 1 + q ^ (a + b + 2) := by
    rw [chainStep_pow]; simp [chainStep, Matrix.trace, Fin.sum_univ_two]
  have t1 : trace (chainLoop q * chainStep q ^ (a + b + 1)) = q ^ (a + b + 2) := by
    rw [chainStep_pow, chainLoop_eq h0 h1]
    simp [chainStep, Matrix.trace, Fin.sum_univ_two]; ring
  have t2 : trace (chainLoop q * chainStep q ^ a * chainLoop q * chainStep q ^ b) = q ^ (a + b + 2) := by
    rw [chainStep_pow, chainStep_pow, chainLoop_eq h0 h1]
    simp [chainStep, Matrix.trace, Fin.sum_univ_two]; ring
  rw [t, t1, t2]
  field_simp
  ring

end YangMills.LocalBox

#print axioms YangMills.LocalBox.chain_correlation
