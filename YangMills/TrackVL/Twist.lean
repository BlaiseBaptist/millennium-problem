import YangMills.TrackWC.OneLoop

/-!
# Track VL, part 1: the twisted lattice Laplacian

`tl φ`: the Laplacian on the torus `N` in the flat background with holonomies `exp (i φ μ)`, spread evenly over the links.
It is what a charged component of the gluon sees; for holonomies `diag (exp (i θ μ), exp (-i θ μ))` of SU(2), `φ = 2 θ`.

* `det_tM`: its determinant is `Dt N φ = Π_k Σ_μ (2 - 2 cos ((2π k μ + φ μ) / N μ))`.
* `PC_twist`: the time product with a twist, `Π_j (x + 2 - 2 cos ((2π j + φ) / T)) = PC T x + (2 - 2 cos φ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackWC

namespace YangMills.TrackVL

/-- Twisted one-dimensional eigenvalue. -/
def xt (T : ℕ) (φ : ℝ) (j : ZMod T) : ℝ := 2 - 2 * Real.cos ((2 * Real.pi * j.val + φ) / T)

/-- The weight of the twist, `4 sin² (φ / 2)`. -/
def cw (φ : ℝ) : ℝ := 2 - 2 * Real.cos φ

theorem xt_nonneg (T : ℕ) (φ : ℝ) (j : ZMod T) : 0 ≤ xt T φ j := by
  unfold xt; linarith [Real.cos_le_one ((2 * Real.pi * j.val + φ) / T)]

theorem cw_nonneg (φ : ℝ) : 0 ≤ cw φ := by unfold cw; linarith [Real.cos_le_one φ]
theorem cw_le_four (φ : ℝ) : cw φ ≤ 4 := by unfold cw; linarith [Real.neg_one_le_cos φ]
theorem cw_zero : cw 0 = 0 := by simp [cw]
theorem cw_le_sq (φ : ℝ) : cw φ ≤ φ ^ 2 := by unfold cw; linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]

theorem xt_zero (T : ℕ) (j : ZMod T) : xt T 0 j = xi T j := by unfold xt xi; rw [add_zero]

theorem prod_roots_twist {T : ℕ} [NeZero T] {ζ : ℂ} (hp : IsPrimitiveRoot ζ T) (w η : ℂ) (hη : η ≠ 0) :
    ∏ j : ZMod T, (w - η * ζ ^ j.val) = w ^ T - η ^ T := by
  have h : ∀ j : ZMod T, w - η * ζ ^ j.val = η * (w / η - ζ ^ j.val) := fun j => by field_simp
  rw [prod_congr rfl fun j _ => h j, prod_mul_distrib, prod_const, card_univ, ZMod.card, prod_roots hp, div_pow]
  have : η ^ T ≠ 0 := pow_ne_zero _ hη
  field_simp

/-- **The time product with a twist.** -/
theorem PC_twist (T : ℕ) [NeZero T] (φ : ℝ) {x : ℝ} (hx : 0 ≤ x) : ∏ j : ZMod T, (x + xt T φ j) = PC T x + cw φ := by
  obtain ⟨ω, hω, rfl⟩ := exists_cosh hx
  have hT : T ≠ 0 := NeZero.ne T
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hT
  rw [PC_cosh]
  set z : ℂ := Complex.exp ω with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / T) with hζ
  set η : ℂ := Complex.exp (φ * Complex.I / T) with hηd
  have hη0 : η ≠ 0 := Complex.exp_ne_zero _
  have hηT : η ^ T = Complex.exp (φ * Complex.I) := by
    rw [hηd, ← Complex.exp_nat_mul]; congr 1; field_simp
  have hp : IsPrimitiveRoot ζ T := Complex.isPrimitiveRoot_exp T hT
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hc : ∀ t : ℝ, ((2 * Real.cosh t : ℝ) : ℂ) = Complex.exp t + (Complex.exp t)⁻¹ := fun t => by
    rw [← Complex.exp_neg]; push_cast; rw [Complex.cosh]; ring
  have hfac : ∀ j : ZMod T, z * (((2 * Real.cosh ω - 2 + xt T φ j : ℝ)) : ℂ) =
      (z - η * ζ ^ j.val) * (z - η⁻¹ * ζ⁻¹ ^ j.val) := fun j => by
    have h1 : ((2 * Real.cos ((2 * Real.pi * j.val + φ) / T) : ℝ) : ℂ) = η * ζ ^ j.val + (η * ζ ^ j.val)⁻¹ := by
      rw [hζ, hηd, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
      push_cast
      rw [Complex.cos]
      have e : (φ : ℂ) * Complex.I / T + (j.val : ℂ) * (2 * Real.pi * Complex.I / T) =
        (2 * Real.pi * j.val + φ) / T * Complex.I := by ring
      rw [e, neg_mul]; ring
    have h2 : ((2 * Real.cosh ω - 2 + xt T φ j : ℝ) : ℂ) = z + z⁻¹ - (η * ζ ^ j.val + (η * ζ ^ j.val)⁻¹) := by
      rw [← h1, hz, ← hc, xt, ← Complex.ofReal_sub]; congr 1; ring
    have h3 : ζ ^ j.val ≠ 0 := pow_ne_zero _ hζ0
    rw [h2, inv_pow]; field_simp; ring
  have h4 : z ^ T * ((∏ j : ZMod T, (2 * Real.cosh ω - 2 + xt T φ j) : ℝ) : ℂ) =
      (z ^ T - η ^ T) * (z ^ T - (η ^ T)⁻¹) := by
    rw [← prod_roots_twist hp z η hη0, ← inv_pow, ← prod_roots_twist hp.inv z η⁻¹ (inv_ne_zero hη0),
      Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun j _ => hfac j,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  have h5 : ((2 * Real.cosh (T * ω) - 2 + cw φ : ℝ) : ℂ) = z ^ T + (z ^ T)⁻¹ - (η ^ T + (η ^ T)⁻¹) := by
    have e1 : (2 * Real.cosh (T * ω) - 2 + cw φ : ℝ) = 2 * Real.cosh (T * ω) - 2 * Real.cos φ := by unfold cw; ring
    rw [e1, Complex.ofReal_sub, hc, hz, ← Complex.exp_nat_mul, hηT]
    simp only [← Complex.exp_neg]
    push_cast
    rw [Complex.cos, neg_mul]; ring
  have h6 : z ^ T ≠ 0 := pow_ne_zero _ hz0
  have h7 : η ^ T ≠ 0 := pow_ne_zero _ hη0
  apply Complex.ofReal_injective
  refine mul_left_cancel₀ h6 ?_
  rw [h4, h5]; field_simp; ring

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The phase of a link. -/
def ph (N : Fin 4 → ℕ) (φ : Fin 4 → ℝ) (μ : Fin 4) : ℂ := Complex.exp (φ μ / N μ * Complex.I)

/-- The twisted Laplacian. -/
def tl (φ : Fin 4 → ℝ) (f : QTorus N → ℂ) (x : QTorus N) : ℂ :=
  ∑ μ, (2 * f x - ph N φ μ * f (qshift x μ) - (ph N φ μ)⁻¹ * f (back x μ))

/-- Its matrix. -/
def tM (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) : Matrix (QTorus N) (QTorus N) ℂ :=
  Matrix.of fun x y => tl φ (Pi.single y 1) x

/-- Twisted eigenvalue. -/
def et (N : Fin 4 → ℕ) (φ : Fin 4 → ℝ) (k : QTorus N) : ℝ := ∑ μ, xt (N μ) (φ μ) (k μ)

/-- **The twisted determinant.** -/
def Dt (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) : ℝ := ∏ k : QTorus N, et N φ k

theorem char_xt (T : ℕ) [NeZero T] (φ : ℝ) (j : ZMod T) :
    (2 : ℂ) - Complex.exp (φ / T * Complex.I) * ZMod.stdAddChar j -
      (Complex.exp (φ / T * Complex.I))⁻¹ * ZMod.stdAddChar (-j) = (xt T φ j : ℂ) := by
  have h : ZMod.stdAddChar j = Complex.exp (2 * Real.pi * j.val / T * Complex.I) := by
    have := ZMod.stdAddChar_coe (N := T) (j.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this]; congr 1; push_cast; ring
  rw [AddChar.map_neg_eq_inv, h, ← mul_inv, ← Complex.exp_add, ← Complex.exp_neg, xt]
  push_cast
  rw [Complex.cos]
  have e : (φ : ℂ) / T * Complex.I + 2 * Real.pi * j.val / T * Complex.I = (2 * Real.pi * j.val + φ) / T * Complex.I := by
    ring
  rw [e, neg_mul]; ring

theorem tM_ch (φ : Fin 4 → ℝ) : tM N φ * Xm N = Xm N * Matrix.diagonal fun k => ((et N φ k : ℝ) : ℂ) := by
  ext x k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [tM, Xm, Matrix.of_apply]
  have s : ∀ z : QTorus N, ∑ y, (Pi.single y 1 : QTorus N → ℂ) z * ch k y = ch k z := fun z => by
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb.symm]; simp
    · simp
  have e1 : ∑ y, tl φ (Pi.single y 1) x * ch k y =
      ∑ μ, (2 * ch k x - ph N φ μ * ch k (qshift x μ) - (ph N φ μ)⁻¹ * ch k (back x μ)) := by
    unfold tl
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← s x, ← s (qshift x μ), ← s (back x μ), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  unfold et
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ch_shift, ch_back, ← char_xt, ph]; ring

/-- **The determinant of the twisted Laplacian.** -/
theorem det_tM (φ : Fin 4 → ℝ) : (tM N φ).det = ((Dt N φ : ℝ) : ℂ) := by
  have h := congrArg Matrix.det (tM_ch (N := N) φ)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, Matrix.det_diagonal] at h
  rw [mul_left_cancel₀ det_Xm h, Dt]; push_cast; rfl

end

end YangMills.TrackVL
