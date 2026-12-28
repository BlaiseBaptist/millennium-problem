import Mathlib

/-!
# Track FR: at fixed amplitudes, one SU(2) plaquette is a frustrated system of angles

In the 2D O(3) model, fix the size of the third spin component. The other two components form a plane rotator with nonnegative couplings, and
the proof of decay by loop soups (Ding, Huang, Yang) starts there. For SU(2) write a link as `!![a, b; -b̄, ā]` and fix `|a|`, `|b|`. The trace of a plaquette is a sum of
eight cosines of the remaining angles (`halfTrace_eq`). They obey the identity `frustration`, so no choice of the angles makes all eight terms nonnegative
(`not_aligned`). A shift of the angles therefore never gives nonnegative couplings, in any gauge. The mass gap is not proved.
-/

set_option autoImplicit false

open Matrix ComplexConjugate

namespace YangMills.TrackFR

/-- The matrix with first row `a, b`; in SU(2) when `|a|² + |b|² = 1`. -/
def mk (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -conj b, conj a]

/-- The eight terms of a plaquette with links `1, 2` forward and `3, 4` backward. -/
def term (a b : Fin 4 → ℂ) : Fin 8 → ℂ :=
  ![a 0 * a 1 * conj (a 2) * conj (a 3), -(a 0 * a 1 * b 2 * conj (b 3)),
    -(b 0 * conj (b 1) * conj (a 2) * conj (a 3)), b 0 * conj (b 1) * b 2 * conj (b 3),
    a 0 * b 1 * conj (b 2) * conj (a 3), a 0 * b 1 * a 2 * conj (b 3),
    b 0 * conj (a 1) * conj (b 2) * conj (a 3), b 0 * conj (a 1) * a 2 * conj (b 3)]

theorem mk_mul (a b c d : ℂ) : mk a b * mk c d = mk (a * c - b * conj d) (a * d + b * conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mk_star (a b : ℂ) : (mk a b)ᴴ = mk (conj a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk]

theorem mk_trace (a b : ℂ) : (mk a b).trace.re / 2 = a.re := by
  simp [mk, Matrix.trace_fin_two]

/-- Half the trace of the plaquette is the sum of the real parts of the eight terms. -/
theorem halfTrace_eq (a b : Fin 4 → ℂ) :
    (mk (a 0) (b 0) * mk (a 1) (b 1) * (mk (a 2) (b 2))ᴴ * (mk (a 3) (b 3))ᴴ).trace.re / 2 = ∑ i, (term a b i).re := by
  rw [mk_star, mk_star, mk_mul, mk_mul, mk_mul, mk_trace, ← Complex.re_sum]
  congr 1
  simp [term, Fin.sum_univ_succ]
  ring

/-- The relation between four of the terms, with a minus sign that no choice of angles removes. -/
theorem frustration (a b : Fin 4 → ℂ) :
    a 2 * conj (a 2) * (term a b 1 * term a b 4) = -(b 2 * conj (b 2) * (term a b 0 * term a b 5)) := by
  simp [term]
  ring

/-- **Frustration.** If no entry of the four links vanishes, the eight terms are not all nonnegative. -/
theorem not_aligned (a b : Fin 4 → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) : ¬ ∀ i, term a b i = (‖term a b i‖ : ℂ) := by
  intro h
  have e := frustration a b
  rw [h 1, h 4, h 0, h 5, Complex.mul_conj, Complex.mul_conj] at e
  have e' : Complex.normSq (a 2) * (‖term a b 1‖ * ‖term a b 4‖) = -(Complex.normSq (b 2) * (‖term a b 0‖ * ‖term a b 5‖)) := by
    exact_mod_cast e
  have p : 0 < Complex.normSq (a 2) * (‖term a b 1‖ * ‖term a b 4‖) := by
    have h1 : term a b 1 ≠ 0 := by simp [term, ha, hb]
    have h4 : term a b 4 ≠ 0 := by simp [term, ha, hb]
    have := Complex.normSq_pos.2 (ha 2)
    positivity
  have q : 0 ≤ Complex.normSq (b 2) * (‖term a b 0‖ * ‖term a b 5‖) :=
    mul_nonneg (Complex.normSq_nonneg _) (by positivity)
  linarith

end YangMills.TrackFR
