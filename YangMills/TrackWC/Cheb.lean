import Mathlib

/-!
# Track WC, part 15: the time product

`QC n x`, `PC n x = x QC n x`: the polynomials with `PC n (2 cosh ω - 2) = 2 cosh (n ω) - 2`.
`PC_prod`: `PC T x = Π_j (x + 2 - 2 cos (2π j / T))`, the determinant of one spatial mode.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace YangMills.TrackWC

/-- The polynomial divided by `x`. -/
def QC : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, x => (x + 2) * QC (n + 1) x - QC n x + 2

/-- `2 cosh (n ω) - 2` in terms of `x = 2 cosh ω - 2`. -/
def PC (n : ℕ) (x : ℝ) : ℝ := x * QC n x

theorem QC_succ (n : ℕ) (x : ℝ) : QC (n + 2) x = (x + 2) * QC (n + 1) x - QC n x + 2 := rfl

theorem PC_cosh (ω : ℝ) : ∀ n : ℕ, PC n (2 * Real.cosh ω - 2) = 2 * Real.cosh (n * ω) - 2 := by
  have h : ∀ n : ℕ, PC n (2 * Real.cosh ω - 2) = 2 * Real.cosh (n * ω) - 2 ∧
      PC (n + 1) (2 * Real.cosh ω - 2) = 2 * Real.cosh ((n + 1 : ℕ) * ω) - 2 := by
    intro n
    induction n with
    | zero => simp [PC, QC]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : PC (n + 1 + 1) (2 * Real.cosh ω - 2) = (2 * Real.cosh ω - 2 + 2) * PC (n + 1) (2 * Real.cosh ω - 2) -
          PC n (2 * Real.cosh ω - 2) + 2 * (2 * Real.cosh ω - 2) := by
        unfold PC; rw [QC_succ]; ring
      rw [e, ih.1, ih.2]
      have a1 : ((n + 1 + 1 : ℕ) : ℝ) * ω = ((n + 1 : ℕ) : ℝ) * ω + ω := by push_cast; ring
      have a2 : (n : ℝ) * ω = ((n + 1 : ℕ) : ℝ) * ω - ω := by push_cast; ring
      rw [a1, a2, Real.cosh_add, Real.cosh_sub]; ring
  exact fun n => (h n).1

theorem exists_cosh {x : ℝ} (hx : 0 ≤ x) : ∃ ω : ℝ, 0 ≤ ω ∧ x = 2 * Real.cosh ω - 2 := by
  refine ⟨Real.arsinh √((1 + x / 2) ^ 2 - 1), Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _), ?_⟩
  rw [Real.cosh_arsinh, Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
  ring

theorem PC_mul (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) : PC (m * n) x = PC m (PC n x) := by
  obtain ⟨ω, _, rfl⟩ := exists_cosh hx
  rw [PC_cosh, PC_cosh, PC_cosh]
  push_cast; ring_nf

/-- Positivity and growth. -/
theorem QC_step {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 0 ≤ QC n x ∧ x * QC n x + 1 ≤ QC (n + 1) x - QC n x := by
  intro n
  induction n with
  | zero => simp [QC]
  | succ n ih =>
    have h1 : 0 ≤ QC (n + 1) x := by nlinarith [mul_nonneg hx ih.1]
    refine ⟨h1, ?_⟩
    rw [QC_succ]
    nlinarith [mul_nonneg hx ih.1]

theorem QC_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ QC n x := (QC_step hx n).1

theorem QC_pos {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) : 0 < QC n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := QC_step hx m
  show 0 < QC (m + 1) x
  nlinarith [mul_nonneg hx this.1]

theorem PC_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ PC n x := mul_nonneg hx (QC_nonneg hx n)
theorem PC_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) : 0 < PC n x := mul_pos hx (QC_pos hx.le hn)

/-- Monotone in `x`. -/
theorem QC_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : ℕ, QC n x ≤ QC n y := by
  have h : ∀ n : ℕ, QC n x ≤ QC n y ∧ QC (n + 1) x - QC n x ≤ QC (n + 1) y - QC n y := by
    intro n
    induction n with
    | zero => simp [QC]
    | succ n ih =>
      have h1 : QC (n + 1) x ≤ QC (n + 1) y := by linarith [ih.1, ih.2]
      refine ⟨h1, ?_⟩
      have h2 := QC_nonneg hx (n + 1)
      rw [QC_succ, QC_succ]
      have h3 : x * QC (n + 1) x ≤ y * QC (n + 1) y := mul_le_mul hxy h1 h2 (hx.trans hxy)
      linarith [ih.2]
  exact fun n => (h n).1

theorem PC_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : PC n x ≤ PC n y :=
  mul_le_mul hxy (QC_mono hx hxy n) (QC_nonneg hx n) (hx.trans hxy)

/-- Second order lower bound. -/
theorem QC_ge {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 * x ≤ QC n x := by
  have h : ∀ n : ℕ, (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 * x ≤ QC n x ∧
      2 * (n : ℝ) + 1 + n * (n + 1) * (2 * n + 1) / 6 * x ≤ QC (n + 1) x - QC n x := by
    intro n
    induction n with
    | zero => simp [QC]
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 * x ≤ QC (n + 1) x := by
        have e : ((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 * x =
            ((n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 * x) +
              (2 * (n : ℝ) + 1 + (n : ℝ) * (n + 1) * (2 * n + 1) / 6 * x) := by push_cast; ring
        rw [e]; linarith [ih.1, ih.2]
      refine ⟨h1, ?_⟩
      rw [QC_succ]
      have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * x ≤ QC (n + 1) x * x := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h1) hx
        have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 * x := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
          positivity
        linarith
      push_cast at h2 ⊢
      nlinarith [ih.2]
  exact fun n => (h n).1

/-- Exponential growth. -/
theorem PC_growth {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, x * (x + 1) ^ n ≤ PC (n + 1) x := by
  intro n
  induction n with
  | zero => simp [PC, QC]
  | succ n ih =>
    have h := (QC_step hx (n + 1)).2
    have h1 : (x + 1) * PC (n + 1) x ≤ PC (n + 1 + 1) x := by
      unfold PC
      nlinarith [mul_le_mul_of_nonneg_left h hx]
    calc x * (x + 1) ^ (n + 1) = (x + 1) * (x * (x + 1) ^ n) := by ring
      _ ≤ (x + 1) * PC (n + 1) x := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ _ := h1

theorem QC_zero_right : ∀ n : ℕ, QC n 0 = (n : ℝ) ^ 2 := by
  have h : ∀ n : ℕ, QC n 0 = (n : ℝ) ^ 2 ∧ QC (n + 1) 0 = ((n : ℝ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp [QC]
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [QC_succ, ih.1, ih.2]; push_cast; ring
  exact fun n => (h n).1

theorem continuous_QC : ∀ n : ℕ, Continuous (QC n) := by
  have h : ∀ n : ℕ, Continuous (QC n) ∧ Continuous (QC (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨continuous_const, continuous_const⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show Continuous fun x => (x + 2) * QC (n + 1) x - QC n x + 2
      exact (((continuous_id.add continuous_const).mul ih.2).sub ih.1).add continuous_const
  exact fun n => (h n).1

/-! ## The product -/

/-- One-dimensional Laplace eigenvalue. -/
def xi (T : ℕ) (j : ZMod T) : ℝ := 2 - 2 * Real.cos (2 * Real.pi * j.val / T)

theorem xi_nonneg (T : ℕ) (j : ZMod T) : 0 ≤ xi T j := by
  unfold xi; linarith [Real.cos_le_one (2 * Real.pi * j.val / T)]

theorem xi_int (T : ℕ) [NeZero T] (v : ℤ) : xi T (v : ZMod T) = 4 * Real.sin (Real.pi * v / T) ^ 2 := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have h1 : (((v : ZMod T).val : ℕ) : ℤ) = v % T := ZMod.val_intCast v
  have h2 : v = T * (v / T) + v % T := (Int.mul_ediv_add_emod v T).symm
  have h3 : (v : ℝ) = T * ((v / T : ℤ) : ℝ) + ((v : ZMod T).val : ℝ) := by
    have : (v : ℝ) = ((T * (v / T) + v % T : ℤ) : ℝ) := by rw [← h2]
    rw [this, ← h1]; push_cast; ring
  have h4 : Real.cos (2 * (Real.pi * v / T)) = Real.cos (2 * Real.pi * (v : ZMod T).val / T) := by
    rw [← Real.cos_add_int_mul_two_pi (2 * Real.pi * (v : ZMod T).val / T) (v / T : ℤ)]
    congr 1
    rw [h3]; field_simp; ring
  rw [xi, ← h4, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * v / T)]

theorem xi_zero (T : ℕ) [NeZero T] : xi T 0 = 0 := by simp [xi]

theorem prod_roots {T : ℕ} [NeZero T] {ζ : ℂ} (hp : IsPrimitiveRoot ζ T) (w : ℂ) :
    ∏ j : ZMod T, (w - ζ ^ j.val) = w ^ T - 1 := by
  have h1 := hp.pow_sub_pow_eq_prod_sub_mul w 1 (NeZero.pos T)
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_bij (fun j _ => ζ ^ j.val) (fun j _ => ?_) (fun i _ j _ h => ?_) (fun u hu => ?_)
    fun j _ => by rw [mul_one]
  · rw [Polynomial.mem_nthRootsFinset (NeZero.pos T), ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  · exact ZMod.val_injective T (hp.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)
  · rw [Polynomial.mem_nthRootsFinset (NeZero.pos T)] at hu
    obtain ⟨i, hi, rfl⟩ := hp.eq_pow_of_pow_eq_one hu
    exact ⟨(i : ZMod T), mem_univ _, by rw [ZMod.val_cast_of_lt hi]⟩

/-- **The product over the time momenta.** -/
theorem PC_prod (T : ℕ) [NeZero T] {x : ℝ} (hx : 0 ≤ x) : ∏ j : ZMod T, (x + xi T j) = PC T x := by
  obtain ⟨ω, hω, rfl⟩ := exists_cosh hx
  have hT : T ≠ 0 := NeZero.ne T
  rw [PC_cosh]
  set z : ℂ := Complex.exp ω with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / T) with hζ
  have hp : IsPrimitiveRoot ζ T := Complex.isPrimitiveRoot_exp T hT
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hc : ∀ t : ℝ, ((2 * Real.cosh t : ℝ) : ℂ) = Complex.exp t + (Complex.exp t)⁻¹ := fun t => by
    rw [← Complex.exp_neg]; push_cast; rw [Complex.cosh]; ring
  have hfac : ∀ j : ZMod T, z * (((2 * Real.cosh ω - 2 + xi T j : ℝ)) : ℂ) =
      (z - ζ ^ j.val) * (z - ζ⁻¹ ^ j.val) := fun j => by
    have h1 : ((2 * Real.cos (2 * Real.pi * j.val / T) : ℝ) : ℂ) = ζ ^ j.val + (ζ ^ j.val)⁻¹ := by
      rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      push_cast
      rw [Complex.cos]
      have e : (j.val : ℂ) * (2 * Real.pi * Complex.I / T) = 2 * Real.pi * j.val / T * Complex.I := by ring
      rw [e, neg_mul]; ring
    have h2 : ((2 * Real.cosh ω - 2 + xi T j : ℝ) : ℂ) = z + z⁻¹ - (ζ ^ j.val + (ζ ^ j.val)⁻¹) := by
      rw [← h1, hz, ← hc, xi, ← Complex.ofReal_sub]; congr 1; ring
    have h3 : ζ ^ j.val ≠ 0 := pow_ne_zero _ hζ0
    rw [h2, inv_pow]; field_simp; ring
  have h4 : z ^ T * ((∏ j : ZMod T, (2 * Real.cosh ω - 2 + xi T j) : ℝ) : ℂ) = (z ^ T - 1) ^ 2 := by
    have e : (z ^ T - 1) ^ 2 = (∏ j : ZMod T, (z - ζ ^ j.val)) * ∏ j : ZMod T, (z - ζ⁻¹ ^ j.val) := by
      rw [prod_roots hp, prod_roots hp.inv, sq]
    rw [e, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ZMod.card]
  have h5 : ((2 * Real.cosh (T * ω) - 2 : ℝ) : ℂ) = z ^ T + (z ^ T)⁻¹ - 2 := by
    rw [Complex.ofReal_sub, hc, hz, ← Complex.exp_nat_mul]; push_cast; rfl
  have h6 : z ^ T ≠ 0 := pow_ne_zero _ hz0
  apply Complex.ofReal_injective
  refine mul_left_cancel₀ h6 ?_
  rw [h4, h5]; field_simp; ring

/-- Without the zero mode. -/
theorem prod_xi (T : ℕ) [NeZero T] : ∏ j ∈ univ.erase (0 : ZMod T), xi T j = (T : ℝ) ^ 2 := by
  have h1 : ∀ x : ℝ, 0 < x → ∏ j ∈ univ.erase (0 : ZMod T), (x + xi T j) = QC T x := fun x hx => by
    have h := PC_prod T hx.le
    rw [← Finset.mul_prod_erase univ _ (mem_univ (0 : ZMod T)), xi_zero, add_zero, PC] at h
    exact mul_left_cancel₀ hx.ne' h
  have c1 : Continuous fun x : ℝ => ∏ j ∈ univ.erase (0 : ZMod T), (x + xi T j) :=
    continuous_finsetProd _ fun j _ => continuous_id.add continuous_const
  have h2 := tendsto_nhds_unique
    ((c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((((continuous_QC T).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (h1 x hx).symm))
  rw [QC_zero_right] at h2
  simpa using h2

end YangMills.TrackWC
