import Mathlib

/-! # The logarithm of a determinant per site is local

Two symmetric matrices with spectrum in `[l, u]`, `0 < l`, whose traces of powers per site agree up to
the power `N`, have logarithms of determinants per site that differ by at most
`2 k ρ ^ (N + 1) / (1 - ρ)`, `ρ = 1 - l / u`, where `k` is the number of components per site
(`logDet_local`). For a matrix of range `R` on a torus the traces agree while `N R` is below the period, so
this is the determinant half of the statement that `MassGap/Locality.lean` proves for a polymer gas. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality
open Finset Matrix Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Taylor polynomial of the logarithm about `u`. -/
def logPoly (u : ℝ) (N : ℕ) : ℝ[X] :=
  C (Real.log u) - ∑ n ∈ range N, C (1 / ((n : ℝ) + 1)) * (1 - C u⁻¹ * X) ^ (n + 1)

theorem logPoly_degree (u : ℝ) (N : ℕ) : (logPoly u N).natDegree ≤ N := by
  unfold logPoly
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have h1 : (1 - C u⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have := mem_range.1 hn
  nlinarith

/-- It is exponentially close to the logarithm on `[l, u]`. -/
theorem logPoly_close {l u x : ℝ} (hl : 0 < l) (hx : l ≤ x) (hu : x ≤ u) (N : ℕ) :
    |Real.log x - (logPoly u N).eval x| ≤ (1 - l / u) ^ (N + 1) / (l / u) := by
  have h0 : 0 < u := hl.trans_le (hx.trans hu)
  have h1 : 0 ≤ 1 - x / u := sub_nonneg.2 ((div_le_one h0).2 hu)
  have h2 : 1 - x / u ≤ 1 - l / u := sub_le_sub_left (div_le_div_of_nonneg_right hx h0.le) 1
  have h3 : 0 < l / u := div_pos hl h0
  have h4 : |1 - x / u| < 1 := by rw [abs_of_nonneg h1]; linarith
  have h5 := Real.abs_log_sub_add_sum_range_le h4 N
  have h6 : Real.log (1 - (1 - x / u)) = Real.log x - Real.log u := by
    rw [sub_sub_cancel, Real.log_div (hl.trans_le hx).ne' h0.ne']
  have h7 : (logPoly u N).eval x =
      Real.log u - ∑ n ∈ range N, (1 - x / u) ^ (n + 1) / ((n : ℝ) + 1) := by
    simp only [logPoly, eval_sub, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_one, eval_X]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [inv_mul_eq_div]; ring
  rw [h6, abs_of_nonneg h1] at h5
  rw [h7, show Real.log x - (Real.log u - ∑ n ∈ range N, (1 - x / u) ^ (n + 1) / ((n : ℝ) + 1)) =
    ∑ n ∈ range N, (1 - x / u) ^ (n + 1) / ((n : ℝ) + 1) + (Real.log x - Real.log u) by ring]
  refine h5.trans ?_
  have h8 : 0 < 1 - (1 - x / u) := by rw [sub_sub_cancel]; exact div_pos (hl.trans_le hx) h0
  exact div_le_div₀ (pow_nonneg (h1.trans h2) _) (pow_le_pow_left₀ h1 h2 _) h3 (by linarith)

/-- The trace of a power is the sum of the powers of the eigenvalues. -/
theorem trace_pow {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (n : ℕ) :
    (A ^ n).trace = ∑ i, hA.eigenvalues i ^ n := by
  have h := hA.spectral_theorem
  have h1 : A ^ n = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      ((diagonal (RCLike.ofReal ∘ hA.eigenvalues)) ^ n) := by
    rw [map_pow, ← h]
  rw [h1, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

/-- A polynomial of the eigenvalues, summed, is a combination of traces of powers. -/
theorem sum_eval {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : ℝ[X]) {N : ℕ} (hp : p.natDegree ≤ N) :
    ∑ i, p.eval (hA.eigenvalues i) = ∑ n ∈ range (N + 1), p.coeff n * (A ^ n).trace := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), trace_pow hA, mul_sum]
  exact sum_comm

/-- The logarithm of the determinant is a combination of traces of powers, up to an exponential error. -/
theorem logDet_close {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {l u : ℝ} (hl : 0 < l)
    (h : ∀ i, l ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ u) (N : ℕ) :
    |Real.log A.det - ∑ n ∈ range (N + 1), (logPoly u N).coeff n * (A ^ n).trace| ≤
      Fintype.card ι * ((1 - l / u) ^ (N + 1) / (l / u)) := by
  have h1 : Real.log A.det = ∑ i, Real.log (hA.eigenvalues i) := by
    rw [hA.det_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ => (hl.trans_le (h i).1).ne'
  rw [h1, ← sum_eval hA _ (logPoly_degree u N), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    logPoly_close hl (h i).1 (h i).2 N).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- A lower bound for the quadratic form and an upper bound for the row sums bound the spectrum. -/
theorem eigenvalues_bounds {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {l u : ℝ}
    (hl : ∀ v : ι → ℝ, l * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (hu : ∀ i, ∑ j, |A i j| ≤ u) (i : ι) :
    l ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ u := by
  set v : ι → ℝ := (hA.eigenvectorBasis i).ofLp with hv
  have h1 : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have h2 : v ≠ 0 := fun h => by
    have := hA.eigenvectorBasis.orthonormal.ne_zero i
    exact this (by ext j; exact congrFun h j)
  have h3 : 0 < v ⬝ᵥ v := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
    exact (mul_self_pos.2 hj).trans_le
      (single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (mem_univ j))
  constructor
  · have h4 := hl v
    rw [h1, dotProduct_smul, smul_eq_mul] at h4
    exact le_of_mul_le_mul_right h4 h3
  · haveI : Nonempty ι := ⟨i⟩
    obtain ⟨k, hk⟩ := Finite.exists_max fun j => |v j|
    have h4 : 0 < |v k| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
      exact (abs_pos.2 hj).trans_le (hk j)
    have h5 : hA.eigenvalues i * v k = ∑ j, A k j * v j := (congrFun h1 k).symm
    have h6 : |hA.eigenvalues i| * |v k| ≤ u * |v k| := by
      rw [← abs_mul, h5]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu k) (abs_nonneg _))
      rw [sum_mul]
      exact sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
    exact (le_abs_self _).trans (le_of_mul_le_mul_right h6 h4)

/-- **Locality of the logarithm of the determinant per site.** -/
theorem logDet_local {A : Matrix ι ι ℝ} {A' : Matrix κ κ ℝ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {l u s s' k : ℝ} (hl : 0 < l) (hs : 0 < s) (hs' : 0 < s')
    (h : ∀ i, l ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ u)
    (h' : ∀ i, l ≤ hA'.eigenvalues i ∧ hA'.eigenvalues i ≤ u)
    (hk : (Fintype.card ι : ℝ) = k * s) (hk' : (Fintype.card κ : ℝ) = k * s') {N : ℕ}
    (ht : ∀ n ≤ N, (A ^ n).trace / s = (A' ^ n).trace / s') :
    |Real.log A.det / s - Real.log A'.det / s'| ≤ 2 * k * ((1 - l / u) ^ (N + 1) / (l / u)) := by
  set E := (1 - l / u) ^ (N + 1) / (l / u)
  have h1 := logDet_close hA hl h N
  have h2 := logDet_close hA' hl h' N
  set P := ∑ n ∈ range (N + 1), (logPoly u N).coeff n * (A ^ n).trace
  set P' := ∑ n ∈ range (N + 1), (logPoly u N).coeff n * (A' ^ n).trace
  have h3 : P / s = P' / s' := by
    simp only [P, P', sum_div, mul_div_assoc]
    exact sum_congr rfl fun n hn => by rw [ht n (Nat.lt_succ_iff.1 (mem_range.1 hn))]
  have h4 : |Real.log A.det / s - P / s| ≤ k * E := by
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact h1.trans_eq (by rw [hk]; ring)
  have h5 : |Real.log A'.det / s' - P' / s'| ≤ k * E := by
    rw [← sub_div, abs_div, abs_of_pos hs', div_le_iff₀ hs']
    exact h2.trans_eq (by rw [hk']; ring)
  have h6 := abs_sub_le (Real.log A.det / s) (P / s) (Real.log A'.det / s')
  rw [abs_sub_comm (P / s), h3] at h6
  rw [h3] at h4
  linarith

end YangMills.Locality
