import Mathlib

/-!
# Track AA, part 1: generalized ℤ₂ (Ising / ℤ₂ gauge) models with signed couplings

`Γ` is a finite group of spin configurations (for a ℤ₂ gauge theory, `Γ = Link → ℤˣ`), and the
interaction terms are sign characters `χ p : Γ →* ℤˣ`, `p : P` (for a gauge theory, `χ p σ` is the
product of `σ` around the plaquette `p`). With couplings `K : P → ℝ` of ANY sign,

* `wt χ K g = exp (∑ p, K p * χ p g)`, `Zs χ K = ∑ g, wt`, `num χ K ψ = ∑ g, ψ g * wt`,
  `ev χ K ψ = num / Zs`.

Proved (no hypotheses beyond those shown):

* `abs_num_le`: `|J| ≤ K` pointwise gives `|num J ψ| ≤ num K ψ` (Griffiths I, comparison form);
  `num_nonneg`, `Zs_le`.
* `ginibre`: `|J| ≤ K` gives `|num J ψ| * Zs K ≤ num K ψ * Zs J` (duplicate variables), hence
  `abs_ev_le`: `|ev J ψ| ≤ ev K ψ`. This contains Griffiths II monotonicity (`0 ≤ J ≤ K`) and the
  comparison of a signed model with its ferromagnetic majorant.
* `num_twist`, `abs_ev_unfrustrated`: if the signs of `J` are a coboundary (`J p = A p * χ p η`,
  `A ≥ 0`), the comparison with `A` is an equality. So only frustration (the class of the sign
  pattern modulo coboundaries: ℤ₂ monopoles and thin vortex flux) is lost.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TrackAA

/-- A sign as a real number. -/
def sg (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] theorem sg_one : sg 1 = 1 := by simp [sg]

@[simp] theorem sg_neg_one : sg (-1) = -1 := by simp [sg]

theorem sg_mul (u v : ℤˣ) : sg (u * v) = sg u * sg v := by simp [sg]

theorem sg_cases (u : ℤˣ) : sg u = 1 ∨ sg u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem sg_mul_self (u : ℤˣ) : sg u * sg u = 1 := by
  rcases sg_cases u with h | h <;> rw [h] <;> norm_num

theorem abs_sg (u : ℤˣ) : |sg u| = 1 := by
  rcases sg_cases u with h | h <;> rw [h] <;> norm_num

theorem exp_mul_sg (k : ℝ) (u : ℤˣ) :
    Real.exp (k * sg u) = Real.cosh k + Real.sinh k * sg u := by
  rcases sg_cases u with h | h <;> rw [h]
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg, mul_one, mul_neg, mul_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

variable {Γ : Type*} [Group Γ] [Fintype Γ] {P : Type*} [Fintype P] (χ : P → Γ →* ℤˣ)

/-- Boltzmann weight of the ℤ₂ model with couplings `K`. -/
def wt (K : P → ℝ) (g : Γ) : ℝ := Real.exp (∑ p, K p * sg (χ p g))

/-- Unnormalized expectation of the character `ψ`. -/
def num (K : P → ℝ) (ψ : Γ →* ℤˣ) : ℝ := ∑ g, sg (ψ g) * wt χ K g

/-- Partition function (a sum over `Γ`, not an average). -/
def Zs (K : P → ℝ) : ℝ := ∑ g, wt χ K g

/-- Expectation of the character `ψ`. -/
def ev (K : P → ℝ) (ψ : Γ →* ℤˣ) : ℝ := num χ K ψ / Zs χ K

theorem wt_pos (K : P → ℝ) (g : Γ) : 0 < wt χ K g := Real.exp_pos _

theorem Zs_pos (K : P → ℝ) : 0 < Zs χ K :=
  Finset.sum_pos (fun g _ => wt_pos χ K g) Finset.univ_nonempty

theorem num_one (K : P → ℝ) : num χ K 1 = Zs χ K := by simp [num, Zs]

theorem ev_one (K : P → ℝ) : ev χ K 1 = 1 := by
  rw [ev, num_one]; exact div_self (Zs_pos χ K).ne'

theorem char_sum_nonneg (ψ : Γ →* ℤˣ) : 0 ≤ ∑ g, sg (ψ g) := by
  by_contra hneg
  have key : ∀ h : Γ, sg (ψ h) = 1 := by
    intro h
    have e : ∑ g, sg (ψ g) = sg (ψ h) * ∑ g, sg (ψ g) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
      exact Finset.sum_congr rfl fun g _ => by simp [sg_mul]
    rcases sg_cases (ψ h) with h1 | h1
    · exact h1
    · rw [h1] at e; exact absurd (by linarith : 0 ≤ ∑ g, sg (ψ g)) hneg
  exact hneg (Finset.sum_nonneg fun g _ => by rw [key g]; exact zero_le_one)

theorem abs_prodsum_le {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (S : Finset P) :
    ∀ ψ : Γ →* ℤˣ, |∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))| ≤
      ∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (K p * sg (χ p g)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ψ
    simp only [Finset.prod_empty, mul_one]
    rw [abs_of_nonneg (char_sum_nonneg ψ)]
  | insert a S ha ih =>
    intro ψ
    have step : ∀ L : P → ℝ,
        ∑ g, sg (ψ g) * ∏ p ∈ insert a S, Real.exp (L p * sg (χ p g)) =
        Real.cosh (L a) * ∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (L p * sg (χ p g)) +
        Real.sinh (L a) * ∑ g, sg ((ψ * χ a) g) * ∏ p ∈ S, Real.exp (L p * sg (χ p g)) := by
      intro L
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hs := sg_mul_self (χ a g)
      rw [Finset.prod_insert ha, exp_mul_sg, MonoidHom.mul_apply, sg_mul]
      ring
    rw [step J, step K]
    have h1 := ih ψ
    have h2 := ih (ψ * χ a)
    have hK : 0 ≤ K a := (abs_nonneg _).trans (hJK a)
    have hc : Real.cosh (J a) ≤ Real.cosh (K a) :=
      Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hK]; exact hJK a)
    have hs : |Real.sinh (J a)| ≤ Real.sinh (K a) := by
      rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (hJK a)
    calc |Real.cosh (J a) * ∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g)) +
          Real.sinh (J a) * ∑ g, sg ((ψ * χ a) g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))|
        ≤ |Real.cosh (J a) * ∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))| +
          |Real.sinh (J a) * ∑ g, sg ((ψ * χ a) g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))| :=
          abs_add_le _ _
      _ = Real.cosh (J a) * |∑ g, sg (ψ g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))| +
          |Real.sinh (J a)| *
            |∑ g, sg ((ψ * χ a) g) * ∏ p ∈ S, Real.exp (J p * sg (χ p g))| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
      _ ≤ _ := add_le_add
          (mul_le_mul hc h1 (abs_nonneg _) ((Real.cosh_pos _).le.trans hc))
          (mul_le_mul hs h2 (abs_nonneg _) ((abs_nonneg _).trans hs))

theorem num_eq_prod (K : P → ℝ) (ψ : Γ →* ℤˣ) :
    num χ K ψ = ∑ g, sg (ψ g) * ∏ p ∈ Finset.univ, Real.exp (K p * sg (χ p g)) := by
  simp only [num, wt, Real.exp_sum]

/-- **Griffiths I, comparison form.** -/
theorem abs_num_le {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (ψ : Γ →* ℤˣ) :
    |num χ J ψ| ≤ num χ K ψ := by
  rw [num_eq_prod, num_eq_prod]; exact abs_prodsum_le χ hJK Finset.univ ψ

/-- **Griffiths I.** -/
theorem num_nonneg {K : P → ℝ} (hK : ∀ p, 0 ≤ K p) (ψ : Γ →* ℤˣ) : 0 ≤ num χ K ψ :=
  (abs_nonneg _).trans (abs_num_le χ (fun p => by rw [abs_of_nonneg (hK p)]) ψ)

/-- Frustration lowers the partition function. -/
theorem Zs_le {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) : Zs χ J ≤ Zs χ K := by
  rw [← num_one, ← num_one]; exact (le_abs_self _).trans (abs_num_le χ hJK 1)

theorem wt_mul_wt (J K : P → ℝ) (τ η : Γ) :
    wt χ K τ * wt χ J (τ * η) = wt χ (fun p => K p + J p * sg (χ p η)) τ := by
  unfold wt
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, sg_mul]; ring

theorem ginibre_aux {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (ψ : Γ →* ℤˣ) {ε : ℝ}
    (hε : |ε| ≤ 1) : 0 ≤ num χ K ψ * Zs χ J + ε * (num χ J ψ * Zs χ K) := by
  have key : num χ K ψ * Zs χ J + ε * (num χ J ψ * Zs χ K) =
      ∑ η, (1 + ε * sg (ψ η)) * num χ (fun p => K p + J p * sg (χ p η)) ψ := by
    have e1 : num χ K ψ * Zs χ J + ε * (num χ J ψ * Zs χ K) =
        ∑ τ, ∑ σ, (sg (ψ τ) + ε * sg (ψ σ)) * (wt χ K τ * wt χ J σ) := by
      have a : num χ K ψ * Zs χ J = ∑ τ, ∑ σ, sg (ψ τ) * wt χ K τ * wt χ J σ :=
        Finset.sum_mul_sum _ _ _ _
      have b : num χ J ψ * Zs χ K = ∑ τ, ∑ σ, wt χ K τ * (sg (ψ σ) * wt χ J σ) := by
        rw [mul_comm]; exact Finset.sum_mul_sum _ _ _ _
      rw [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1]
    have e2 : ∀ τ : Γ, ∑ σ, (sg (ψ τ) + ε * sg (ψ σ)) * (wt χ K τ * wt χ J σ) =
        ∑ η, (sg (ψ τ) + ε * sg (ψ (τ * η))) * (wt χ K τ * wt χ J (τ * η)) := fun τ =>
      (Equiv.sum_comp (Equiv.mulLeft τ)
        (fun σ => (sg (ψ τ) + ε * sg (ψ σ)) * (wt χ K τ * wt χ J σ))).symm
    rw [Finset.sum_congr rfl fun τ _ => e2 τ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [num, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [wt_mul_wt, map_mul, sg_mul]; ring
  rw [key]
  refine Finset.sum_nonneg fun η _ => mul_nonneg ?_ (num_nonneg χ (fun p => ?_) ψ)
  · have := abs_le.1 (show |ε * sg (ψ η)| ≤ 1 by rw [abs_mul, abs_sg, mul_one]; exact hε)
    linarith [this.1]
  · have := abs_le.1 (show |J p * sg (χ p η)| ≤ K p by rw [abs_mul, abs_sg, mul_one]; exact hJK p)
    linarith [this.1]

/-- **Ginibre comparison**, unnormalized: valid for couplings `J` of any sign. -/
theorem ginibre {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (ψ : Γ →* ℤˣ) :
    |num χ J ψ| * Zs χ K ≤ num χ K ψ * Zs χ J := by
  have h1 := ginibre_aux χ hJK ψ (ε := 1) (by simp)
  have h2 := ginibre_aux χ hJK ψ (ε := -1) (by simp)
  rw [← abs_of_pos (Zs_pos χ K), ← abs_mul, abs_le]
  constructor <;> linarith

/-- **Correlation comparison**: `|⟨ψ⟩_J| ≤ ⟨ψ⟩_K` whenever `|J| ≤ K` pointwise. -/
theorem abs_ev_le {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (ψ : Γ →* ℤˣ) :
    |ev χ J ψ| ≤ ev χ K ψ := by
  unfold ev
  rw [abs_div, abs_of_pos (Zs_pos χ J), div_le_div_iff₀ (Zs_pos χ J) (Zs_pos χ K)]
  exact ginibre χ hJK ψ

/-- The form used conditionally on the SO(3) variables. -/
theorem abs_num_le_ev {J K : P → ℝ} (hJK : ∀ p, |J p| ≤ K p) (ψ : Γ →* ℤˣ) :
    |num χ J ψ| ≤ ev χ K ψ * Zs χ J := by
  unfold ev
  rw [div_mul_eq_mul_div, le_div_iff₀ (Zs_pos χ K)]
  exact ginibre χ hJK ψ

theorem ev_nonneg {K : P → ℝ} (hK : ∀ p, 0 ≤ K p) (ψ : Γ →* ℤˣ) : 0 ≤ ev χ K ψ :=
  div_nonneg (num_nonneg χ hK ψ) (Zs_pos χ K).le

theorem abs_ev_le_one (K : P → ℝ) (ψ : Γ →* ℤˣ) : |ev χ K ψ| ≤ 1 := by
  unfold ev
  rw [abs_div, abs_of_pos (Zs_pos χ K), div_le_one (Zs_pos χ K)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [abs_mul, abs_sg, one_mul, abs_of_pos (wt_pos χ K g)]

/-- Changing the signs of the couplings by a coboundary is a change of variables. -/
theorem num_twist (J : P → ℝ) (ψ : Γ →* ℤˣ) (η : Γ) :
    num χ (fun p => J p * sg (χ p η)) ψ = sg (ψ η) * num χ J ψ := by
  unfold num
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight η) (fun g => sg (ψ η) * (sg (ψ g) * wt χ J g))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hw : wt χ (fun p => J p * sg (χ p η)) g = wt χ J (g * η) := by
    unfold wt
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, sg_mul]; ring
  have hs := sg_mul_self (ψ η)
  simp only [Equiv.coe_mulRight, map_mul, sg_mul, hw]
  linear_combination (-(sg (ψ g) * wt χ J (g * η))) * hs

theorem Zs_twist (J : P → ℝ) (η : Γ) : Zs χ (fun p => J p * sg (χ p η)) = Zs χ J := by
  rw [← num_one, ← num_one, num_twist]; simp

theorem ev_twist (J : P → ℝ) (ψ : Γ →* ℤˣ) (η : Γ) :
    ev χ (fun p => J p * sg (χ p η)) ψ = sg (ψ η) * ev χ J ψ := by
  unfold ev; rw [num_twist, Zs_twist, mul_div_assoc]

/-- **Without frustration the comparison is an equality**: if the sign pattern of the couplings
is a coboundary, `|⟨ψ⟩_J| = ⟨ψ⟩_{|J|}`. -/
theorem abs_ev_unfrustrated {A : P → ℝ} (hA : ∀ p, 0 ≤ A p) (ψ : Γ →* ℤˣ) (η : Γ) :
    |ev χ (fun p => A p * sg (χ p η)) ψ| = ev χ A ψ := by
  rw [ev_twist, abs_mul, abs_sg, one_mul, abs_of_nonneg (ev_nonneg χ hA ψ)]

end YangMills.TrackAA

#print axioms YangMills.TrackAA.abs_ev_le
#print axioms YangMills.TrackAA.abs_ev_unfrustrated
