import Mathlib

/-!
# Track SP: majorization cannot prove the step inequality

The defect is `D = -log tr ρ²`. The step inequality says that the fine slice state is at least as pure as the coarse one, so majorization
would have to say that the fine spectrum `p` majorizes the coarse spectrum `q`. The fine slice has more states, all with positive weight.

* `not_majorizes`: then `p` never majorizes `q`.
* `mix_pos`, `no_mixing`: no mixing (matrix with nonnegative entries and row sums 1) sends `p` to `q` padded with zeros.
* `logMajor_purity`: log-majorization with equal product, which Araki-Lieb-Thirring gives for the time step, does not order the purity.
-/

set_option autoImplicit false

namespace YangMills.TrackSP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `p` majorizes `q`: any `k` entries of `q` sum to at most some `k` or fewer entries of `p` (nonnegative vectors of equal sum). -/
def Majorizes (p : ι → ℝ) (q : κ → ℝ) : Prop :=
  ∀ A : Finset κ, ∃ B : Finset ι, B.card ≤ A.card ∧ ∑ i ∈ A, q i ≤ ∑ j ∈ B, p j

/-- A spectrum with full support on more states never majorizes one on fewer states. -/
theorem not_majorizes {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = ∑ i, q i)
    (hc : Fintype.card κ < Fintype.card ι) : ¬ Majorizes p q := by
  intro h
  obtain ⟨B, hB, hle⟩ := h Finset.univ
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
    by_contra! hall
    have : B = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [this, Finset.card_univ, Finset.card_univ] at hB
    omega
  have : ∑ j ∈ B, p j < ∑ j, p j :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ B) (Finset.mem_univ j) hj (hp j) fun i _ _ => (hp i).le
  linarith

omit [Fintype κ] in
/-- Mixing keeps full support. -/
theorem mix_pos {p : ι → ℝ} (hp : ∀ j, 0 < p j) {W : κ → ι → ℝ} (h0 : ∀ i j, 0 ≤ W i j) (h1 : ∀ i, ∑ j, W i j = 1) (i : κ) :
    0 < ∑ j, W i j * p j := by
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < W i j := by
    by_contra! h
    have := Finset.sum_nonpos h
    rw [h1 i] at this
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h0 i j) (hp j).le) ⟨j, Finset.mem_univ j, mul_pos hj (hp j)⟩

omit [Fintype κ] in
/-- So no mixing reaches a spectrum with a zero, in particular none that lives on fewer states. -/
theorem no_mixing {p : ι → ℝ} (hp : ∀ j, 0 < p j) {q : κ → ℝ} {i : κ} (hq : q i = 0) :
    ¬ ∃ W : κ → ι → ℝ, (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = 1) ∧ ∀ i, q i = ∑ j, W i j * p j := by
  rintro ⟨W, h0, h1, h⟩
  have := mix_pos hp h0 h1 i
  rw [← h i, hq] at this
  exact lt_irrefl _ this

/-- `y = (4, 4, 1/16)` log-majorizes `x = (4, 2, 1/8)` with the same product, both decreasing, and `y` is less pure. -/
theorem logMajor_purity : ∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ Antitone x ∧ Antitone y ∧
    x 0 ≤ y 0 ∧ x 0 * x 1 ≤ y 0 * y 1 ∧ ∏ i, x i = ∏ i, y i ∧
    (∑ i, y i ^ 2) / (∑ i, y i) ^ 2 < (∑ i, x i ^ 2) / (∑ i, x i) ^ 2 := by
  refine ⟨![4, 2, 1 / 8], ![4, 4, 1 / 16], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (norm_num; done) | (exfalso; revert h; decide)
  · intro i j h; fin_cases i <;> fin_cases j <;> first | (norm_num; done) | (exfalso; revert h; decide)
  all_goals simp [Fin.sum_univ_three, Fin.prod_univ_three]
  all_goals norm_num

end YangMills.TrackSP

#print axioms YangMills.TrackSP.not_majorizes
#print axioms YangMills.TrackSP.no_mixing
#print axioms YangMills.TrackSP.logMajor_purity
