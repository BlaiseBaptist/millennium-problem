import Mathlib

/-!
# Track HM: comparing a Hamiltonian with the parent operator of a trial vacuum

`E` is a form domain, `h x = ⟪x, (H - E₀) x⟫` the energy above the ground state, `Ω` a unit vector with
`h Ω = 0` (the true vacuum). A trial vacuum has the parent form `∑ l, ‖A l x‖²`, one term per cell.
A comparison `c * ∑ l, ‖A l x‖² ≤ h x + δ * ‖x‖²` bounds the gap of `H` below by `c * γ - δ`,
with `γ` the gap of the parent form. Nothing else about `H` or `A` is used.

* `error_ge`, `exact_forces`: the error is at least `c` times the parent energy of the true vacuum.
* `cells_lt`: a useful bound needs (number of cells) * (defect per cell) `< γ`; `c` drops out.
* `not_useful_eventually`: no trial vacuum with a defect per cell of size a power of `1/β` is useful
  on a box whose number of cells grows exponentially in `β`.
* `box_of_compare`: with a small error the comparison does give the box test.
* `photon_fails`: the hypothesis of `box_of_compare` fails if `T * λ ≤ π` for one excited level.

This is not a proof of a mass gap.
-/

set_option autoImplicit false

open Filter Topology

namespace YangMills.TrackHM

section Form

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {h : E → ℝ} {A : ι → E → F} {Ω : E} {c δ γ κ : ℝ}

/-- The error is at least `c` times the parent energy of the true vacuum. -/
theorem error_ge (hΩ : h Ω = 0) (h1 : ‖Ω‖ = 1)
    (hc : ∀ x, c * ∑ l, ‖A l x‖ ^ 2 ≤ h x + δ * ‖x‖ ^ 2) : c * ∑ l, ‖A l Ω‖ ^ 2 ≤ δ := by
  simpa [hΩ, h1] using hc Ω

/-- Without error every term of the parent operator kills the true vacuum: the trial vacuum is exact. -/
theorem exact_forces (hΩ : h Ω = 0) (h1 : ‖Ω‖ = 1) (c0 : 0 < c)
    (hc : ∀ x, c * ∑ l, ‖A l x‖ ^ 2 ≤ h x) (l : ι) : A l Ω = 0 := by
  have h2 := error_ge (δ := 0) hΩ h1 (by simpa using hc)
  have h3 : ∑ l, ‖A l Ω‖ ^ 2 ≤ 0 := by
    by_contra hn
    exact absurd h2 (not_le.2 (mul_pos c0 (not_le.1 hn)))
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖A i Ω‖)).1
    (le_antisymm h3 (Finset.sum_nonneg fun i _ => sq_nonneg _)) l (Finset.mem_univ l)
  simpa using h4

/-- If each cell has defect at least `κ`, a useful bound `0 < c γ - δ` needs `card * κ < γ`. -/
theorem cells_lt (hΩ : h Ω = 0) (h1 : ‖Ω‖ = 1) (c0 : 0 ≤ c)
    (hκ : ∀ l, κ ≤ ‖A l Ω‖ ^ 2)
    (hc : ∀ x, c * ∑ l, ‖A l x‖ ^ 2 ≤ h x + δ * ‖x‖ ^ 2) (hu : 0 < c * γ - δ) :
    Fintype.card ι * κ < γ := by
  have h2 := error_ge hΩ h1 hc
  have h3 : Fintype.card ι * κ ≤ ∑ l, ‖A l Ω‖ ^ 2 := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun l => ‖A l Ω‖ ^ 2) κ fun l _ => hκ l
  have h4 := mul_le_mul_of_nonneg_left h3 c0
  exact lt_of_mul_lt_mul_left (by linarith) c0

end Form

/-- A power of `1/β` per cell, times exponentially many cells, beats every power of `β`. -/
theorem eventually_defect_ge {C G M b : ℝ} (hC : 0 < C) (hM : 0 < M) (hb : 0 < b) (p q : ℕ) :
    ∀ᶠ β : ℝ in atTop, G * β ^ q ≤ (Real.exp (b * β) / M) * (C / β ^ p) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + q)).comp
    (tendsto_id.const_mul_atTop hb)
  have h' := h.const_mul (|G| * M / (C * b ^ (p + q)))
  rw [mul_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with β h1 h0
  simp only [Function.comp, id] at h1
  have hbp : 0 < b ^ (p + q) := pow_pos hb _
  have e : |G| * M / (C * b ^ (p + q)) * ((b * β) ^ (p + q) * Real.exp (-(b * β)))
      = |G| * M * β ^ (p + q) / (C * Real.exp (b * β)) := by
    rw [mul_pow, Real.exp_neg]
    field_simp
  rw [e, div_lt_one (mul_pos hC (Real.exp_pos _))] at h1
  have h2 : G * β ^ q ≤ |G| * β ^ q := mul_le_mul_of_nonneg_right (le_abs_self G) (pow_nonneg h0.le q)
  refine h2.trans ?_
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos hM (pow_pos h0 p))]
  calc |G| * β ^ q * (M * β ^ p) = |G| * M * β ^ (p + q) := by ring
    _ ≤ Real.exp (b * β) * C := by linarith

/-- **No-go along the couplings.** For each `β` let a Hamiltonian form, its vacuum and a trial parent form
on `N β` cells be given. Suppose there are at least `exp (b β) / M` cells, each cell has defect at least
`C / β ^ p`, and the parent gap is at most `G β ^ q`. Then for large `β` no comparison is useful,
whatever `c ≥ 0` and `δ`. -/
theorem not_useful_eventually {E F : ℝ → Type*} [∀ β, NormedAddCommGroup (E β)]
    [∀ β, NormedAddCommGroup (F β)] (N : ℝ → ℕ) (h : ∀ β, E β → ℝ)
    (A : ∀ β, Fin (N β) → E β → F β) (Ω : ∀ β, E β) (γ : ℝ → ℝ)
    (hΩ : ∀ β, h β (Ω β) = 0) (h1 : ∀ β, ‖Ω β‖ = 1)
    {C G M b : ℝ} (hC : 0 < C) (hM : 0 < M) (hb : 0 < b) (p q : ℕ)
    (hN : ∀ β, Real.exp (b * β) / M ≤ N β)
    (hκ : ∀ β l, C / β ^ p ≤ ‖A β l (Ω β)‖ ^ 2) (hγ : ∀ β, γ β ≤ G * β ^ q) :
    ∀ᶠ β : ℝ in atTop, ∀ c δ : ℝ, 0 ≤ c →
      (∀ x, c * ∑ l, ‖A β l x‖ ^ 2 ≤ h β x + δ * ‖x‖ ^ 2) → c * γ β - δ ≤ 0 := by
  filter_upwards [eventually_defect_ge (G := G) hC hM hb p q, eventually_gt_atTop 0]
    with β h2 h0 c δ c0 hc
  by_contra hu
  have h3 := cells_lt (hΩ β) (h1 β) c0 (hκ β) hc (not_le.1 hu)
  rw [Fintype.card_fin] at h3
  have h4 := mul_le_mul_of_nonneg_right (hN β) (div_pos hC (pow_pos h0 p)).le
  linarith [hγ β]

/-! ### What a comparison with small error would give on one box -/

/-- Levels `lam` of `H - E₀` with `lam 0 = 0`, levels `mu` of the parent operator, both in increasing order.
A form comparison gives `c * mu j - δ ≤ lam j` (min-max, not proved here). If the tail of the right side is
at most `1/40` at time `T`, the box test holds with `0.05`. -/
theorem box_of_compare {lam mu : ℕ → ℝ} {c δ T : ℝ} (hT : 0 ≤ T) (h0 : lam 0 = 0)
    (hc : ∀ j, c * mu (j + 1) - δ ≤ lam (j + 1))
    (hs : Summable fun j => Real.exp (-T * (c * mu (j + 1) - δ)))
    (hsmall : ∑' j, Real.exp (-T * (c * mu (j + 1) - δ)) ≤ 1 / 40) :
    2 * Real.log (∑' j, Real.exp (-T * lam j)) - Real.log (∑' j, Real.exp (-(2 * T) * lam j))
      ≤ 0.05 := by
  have hle : ∀ j, Real.exp (-T * lam (j + 1)) ≤ Real.exp (-T * (c * mu (j + 1) - δ)) := fun j =>
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hc j) hT])
  have s1' : Summable fun j => Real.exp (-T * lam (j + 1)) :=
    hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
  have s1 : Summable fun j => Real.exp (-T * lam j) := (summable_nat_add_iff 1).1 s1'
  have e1 : ∑' j, Real.exp (-T * lam j) = 1 + ∑' j, Real.exp (-T * lam (j + 1)) := by
    rw [s1.tsum_eq_zero_add]; simp [h0]
  have t0 : 0 ≤ ∑' j, Real.exp (-T * lam (j + 1)) := tsum_nonneg fun _ => (Real.exp_pos _).le
  have t1 : ∑' j, Real.exp (-T * lam (j + 1)) ≤ 1 / 40 := (s1'.tsum_le_tsum hle hs).trans hsmall
  have l1 : Real.log (∑' j, Real.exp (-T * lam j)) ≤ 1 / 40 := by
    rw [e1]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ∑' j, Real.exp (-T * lam (j + 1)) by linarith)]
  have l2 : 0 ≤ Real.log (∑' j, Real.exp (-(2 * T) * lam j)) := by
    have hsq : ∀ j, Real.exp (-(2 * T) * lam j) = Real.exp (-T * lam j) ^ 2 := fun j => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have s2 : Summable fun j => Real.exp (-(2 * T) * lam j) := by
      refine (summable_nat_add_iff 1).1 (s1'.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun j => ?_)
      rw [hsq]
      have : Real.exp (-T * lam (j + 1)) ≤ 1 :=
        (s1'.le_tsum j fun _ _ => (Real.exp_pos _).le).trans (by linarith)
      nlinarith [Real.exp_pos (-T * lam (j + 1))]
    refine Real.log_nonneg ?_
    have := s2.le_tsum 0 fun _ _ => (Real.exp_pos _).le
    simpa [h0] using this
  have e2 : (0.05 : ℝ) = 1 / 20 := by norm_num
  rw [e2]
  linarith

theorem exp_pi_lt : Real.exp Real.pi < 40 := by
  have h1 : Real.exp Real.pi ≤ Real.exp 3.5 :=
    Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  have h2 : Real.exp 3.5 ^ 2 < 1600 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * 3.5 = (7 : ℕ) * 1 := by norm_num
    rw [this, Real.exp_nat_mul]
    calc Real.exp 1 ^ 7 ≤ 2.7182818286 ^ 7 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7
      _ < 1600 := by norm_num
  nlinarith [Real.exp_pos 3.5]

/-- The hypotheses of `box_of_compare` force `T * lam j > π` for every excited level. A photon on a box of
side `2 T` has momentum `2 π / (2 T)`, so `T * lam = π`: it fails with every trial vacuum, even the exact one. -/
theorem photon_fails {lam mu : ℕ → ℝ} {c δ T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ j, c * mu (j + 1) - δ ≤ lam (j + 1))
    (hs : Summable fun j => Real.exp (-T * (c * mu (j + 1) - δ)))
    (hsmall : ∑' j, Real.exp (-T * (c * mu (j + 1) - δ)) ≤ 1 / 40) (j : ℕ) :
    Real.pi < T * lam (j + 1) := by
  have h1 := (hs.le_tsum j fun _ _ => (Real.exp_pos _).le).trans hsmall
  have h2 : Real.exp (-(T * lam (j + 1))) ≤ 1 / 40 :=
    (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hc j) hT])).trans h1
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)] at h2
  exact Real.exp_lt_exp.1 (exp_pi_lt.trans_le (by simpa using h2))

end YangMills.TrackHM

#print axioms YangMills.TrackHM.exact_forces
#print axioms YangMills.TrackHM.not_useful_eventually
#print axioms YangMills.TrackHM.box_of_compare
#print axioms YangMills.TrackHM.photon_fails
