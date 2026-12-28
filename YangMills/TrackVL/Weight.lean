import YangMills.TrackVL.Compare

/-!
# Track VL, part 7: why the weight of a flat connection is `det Δ_φ ^ (-2)`

The quadratic form of the action for a charged component `A` around the flat connection with twists `φ` is
`Σ_{μ<ν} |D_μ A_ν - D_ν A_μ|²`, `D_μ f x = e^(i φ μ / N μ) f (x + μ) - f x`. Its Gram matrix is `Qc`.
Gauge fixing removes `V` links; `e` splits the links into the fixed ones and the others.

`det_gauge`: the determinant of the form on the other links is `|det F|² (Dt N φ)²`, where `F` is the Faddeev-Popov matrix, the
gauge variation of the fixed links. So the Gaussian integral over a charged component, with its Faddeev-Popov factor `|det F|²`, is a
constant times `(Dt N φ)^(-2)`, in every gauge. This is exact on every torus.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackWC

namespace YangMills.TrackVL

/-! ## Commuting normal differences -/

section
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Fin 4 → Matrix V V ℂ)

/-- Gauge variation. -/
def g0 : Matrix (V × Fin 4) V ℂ := Matrix.of fun p y => D p.2 p.1 y

/-- Linearised plaquettes, for all ordered pairs of directions. -/
def g1 : Matrix (V × Fin 4 × Fin 4) (V × Fin 4) ℂ := Matrix.of fun p q =>
  (if q.2 = p.2.2 then D p.2.1 p.1 q.1 else 0) - if q.2 = p.2.1 then D p.2.2 p.1 q.1 else 0

/-- Gram matrix of the quadratic form of the action. -/
def Qg : Matrix (V × Fin 4) (V × Fin 4) ℂ := (1 / 2 : ℂ) • ((g1 D)ᴴ * g1 D)

/-- The Laplacian. -/
def Lg : Matrix V V ℂ := ∑ μ, (D μ)ᴴ * D μ

theorem g0_gram : (g0 D)ᴴ * g0 D = Lg D := by
  ext x y
  simp only [Lg, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, g0, Matrix.of_apply]
  rw [Fintype.sum_prod_type_right]

theorem Qg_apply (x y : V) (α β : Fin 4) : Qg D (x, α) (y, β) =
    (if α = β then Lg D x y else 0) - ((D β)ᴴ * D α) x y := by
  have h : ((g1 D)ᴴ * g1 D) (x, α) (y, β) = ∑ z, ∑ μ, ∑ ν,
      star ((if α = ν then D μ z x else 0) - if α = μ then D ν z x else 0) *
        ((if β = ν then D μ z y else 0) - if β = μ then D ν z y else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  have h2 : ∀ z, ∑ μ, ∑ ν, star ((if α = ν then D μ z x else 0) - if α = μ then D ν z x else 0) *
        ((if β = ν then D μ z y else 0) - if β = μ then D ν z y else 0) =
      2 * ((if α = β then ∑ μ, star (D μ z x) * D μ z y else 0) - star (D β z x) * D α z y) := fun z => by
    have e : ∀ μ ν, star ((if α = ν then D μ z x else 0) - if α = μ then D ν z x else 0) *
        ((if β = ν then D μ z y else 0) - if β = μ then D ν z y else 0) =
        (if α = ν then if β = ν then star (D μ z x) * D μ z y else 0 else 0) -
          (if α = ν then if β = μ then star (D μ z x) * D ν z y else 0 else 0) -
          (if β = ν then if α = μ then star (D ν z x) * D μ z y else 0 else 0) +
          (if α = μ then if β = μ then star (D ν z x) * D ν z y else 0 else 0) := fun μ ν => by
      split_ifs <;> simp <;> ring
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    have e2 : ∑ μ, ∑ ν, (if α = μ then if β = μ then star (D ν z x) * D ν z y else 0 else 0) =
        if β = α then ∑ ν, star (D ν z x) * D ν z y else 0 := by
      rw [sum_eq_single α (fun μ _ h => sum_eq_zero fun ν _ => if_neg h.symm) (by simp)]
      simp only [if_true]
      split_ifs <;> simp
    rw [e2]
    by_cases hab : α = β
    · subst hab; simp; ring
    · simp [hab, Ne.symm hab]; ring
  rw [Qg, Matrix.smul_apply, h, sum_congr rfl fun z _ => h2 z, ← mul_sum, sum_sub_distrib]
  have h3 : ((D β)ᴴ * D α) x y = ∑ z, star (D β z x) * D α z y := rfl
  have h4 : Lg D x y = ∑ z, ∑ μ, star (D μ z x) * D μ z y := by
    rw [Lg, Matrix.sum_apply, sum_comm]; rfl
  rw [h3, h4]
  split_ifs <;> simp

variable (hN : ∀ α β, D α * (D β)ᴴ = (D β)ᴴ * D α)
include hN

/-- Hodge identity. -/
theorem hodge : Qg D + g0 D * (g0 D)ᴴ = blockDiagonal fun _ : Fin 4 => Lg D := by
  ext ⟨x, α⟩ ⟨y, β⟩
  have h : (g0 D * (g0 D)ᴴ) (x, α) (y, β) = (D α * (D β)ᴴ) x y := rfl
  rw [Matrix.add_apply, Qg_apply, h, hN, blockDiagonal_apply]
  simp

variable (hC : ∀ α β, D α * D β = D β * D α)
include hC

theorem Qg_g0 : Qg D * g0 D = 0 := by
  have h : g1 D * g0 D = 0 := by
    ext ⟨x, μ, ν⟩ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [g1, g0, Matrix.of_apply, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    have := congrFun (congrFun (hC μ ν) x) y
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    rw [this, sub_self]; rfl
  rw [Qg, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_zero, smul_zero]

variable {R : Type*} [Fintype R] [DecidableEq R] (e : V ⊕ R ≃ V × Fin 4)

/-- **Gauge fixing.** -/
theorem det_fix (hL : IsUnit (Lg D).det) : ((Qg D).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det =
    star ((g0 D).submatrix (e ∘ Sum.inl) id).det * ((g0 D).submatrix (e ∘ Sum.inl) id).det * (Lg D).det ^ 2 := by
  set F := (g0 D).submatrix (e ∘ Sum.inl) id with hF
  set G := (g0 D).submatrix (e ∘ Sum.inr) id with hG
  set L := Lg D with hLd
  set Q := (Qg D).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) with hQ
  haveI := invertibleOfIsUnitDet L hL
  have hLH : Lᴴ = L := by rw [hLd, ← g0_gram, conjTranspose_mul, conjTranspose_conjTranspose]
  let T : Matrix (V ⊕ R) (V ⊕ R) ℂ := fromBlocks F 0 G 1
  let H : Matrix (V ⊕ R) (V ⊕ R) ℂ := (Qg D + g0 D * (g0 D)ᴴ).submatrix e e
  have hQH : (Qg D)ᴴ = Qg D := by
    rw [Qg, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]; congr 1; simp
  have hz := Qg_g0 D hN hC
  have hz' : (g0 D)ᴴ * Qg D = 0 := by
    have := congrArg conjTranspose hz
    rwa [conjTranspose_mul, hQH, conjTranspose_zero] at this
  have hT : T = ((fromCols (g0 D) (Matrix.of fun p r => if p = e (Sum.inr r) then (1 : ℂ) else 0)).submatrix e id) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp [T, fromCols]
    · rfl
    · simp [T, fromCols, Matrix.one_apply]
  set P : Matrix (V × Fin 4) R ℂ := Matrix.of fun p r => if p = e (Sum.inr r) then (1 : ℂ) else 0 with hP
  have hPl : ∀ (M : Matrix (V × Fin 4) V ℂ), Pᴴ * M = M.submatrix (e ∘ Sum.inr) id := fun M => by
    ext r y; simp [hP, Matrix.mul_apply]
  have hPQ : Pᴴ * Qg D * P = Q := by
    ext r s; simp [hP, hQ, Matrix.mul_apply]
  have hprod : Tᴴ * H * T = fromBlocks (L * L) (L * ((g0 D)ᴴ * P)) ((Pᴴ * g0 D) * L) (Q + (Pᴴ * g0 D) * ((g0 D)ᴴ * P)) := by
    have h1 : Tᴴ * H * T = (fromCols (g0 D) P)ᴴ * (Qg D + g0 D * (g0 D)ᴴ) * fromCols (g0 D) P := by
      rw [hT, conjTranspose_submatrix]
      change (fromCols (g0 D) P)ᴴ.submatrix id e * (Qg D + g0 D * (g0 D)ᴴ).submatrix e e * (fromCols (g0 D) P).submatrix e id = _
      rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    rw [h1, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_add, hz', zero_add, ← Matrix.mul_assoc, g0_gram, Matrix.mul_assoc, g0_gram]
    · rw [Matrix.mul_add, hz', zero_add, ← Matrix.mul_assoc, g0_gram, Matrix.mul_assoc]
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hz, Matrix.mul_zero, zero_add, Matrix.mul_assoc, Matrix.mul_assoc,
        g0_gram, Matrix.mul_assoc]
    · rw [Matrix.mul_add, Matrix.add_mul, hPQ]; simp only [Matrix.mul_assoc]
  have hd := congrArg det hprod
  haveI : Invertible (L * L) := invertibleMul L L
  have hS : Q + (Pᴴ * g0 D) * ((g0 D)ᴴ * P) - (Pᴴ * g0 D) * L * ⅟ (L * L) * (L * ((g0 D)ᴴ * P)) = Q := by
    have : L * ⅟ (L * L) * L = 1 := by
      rw [invOf_eq_nonsing_inv, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hL, Matrix.one_mul,
        nonsing_inv_mul _ hL]
    have h2 : (Pᴴ * g0 D) * L * ⅟ (L * L) * (L * ((g0 D)ᴴ * P)) =
        (Pᴴ * g0 D) * (L * ⅟ (L * L) * L) * ((g0 D)ᴴ * P) := by simp only [Matrix.mul_assoc]
    rw [h2, this, Matrix.mul_one, add_sub_cancel_right]
  have hTd : T.det = F.det := by
    show (fromBlocks F 0 G 1).det = _
    rw [det_fromBlocks_zero₁₂, det_one, mul_one]
  have hHd : H.det = L.det ^ 4 := by
    show ((Qg D + g0 D * (g0 D)ᴴ).submatrix e e).det = _
    rw [det_submatrix_equiv_self, hodge D hN, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin]
  rw [det_mul, det_mul, det_conjTranspose, hTd, hHd, det_fromBlocks₁₁, hS, det_mul] at hd
  have hL0 : L.det ≠ 0 := hL.ne_zero
  refine mul_left_cancel₀ (mul_ne_zero hL0 hL0) ?_
  rw [← hd]; ring

end

/-! ## The torus -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Covariant difference. -/
def Dm (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) (μ : Fin 4) : Matrix (QTorus N) (QTorus N) ℂ :=
  Matrix.of fun x y => ph N φ μ * (if qshift x μ = y then 1 else 0) - if x = y then 1 else 0

theorem star_ph (φ : Fin 4 → ℝ) (μ : Fin 4) : star (ph N φ μ) = (ph N φ μ)⁻¹ := by
  unfold ph
  rw [← Complex.exp_neg]
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem ph_ne (φ : Fin 4 → ℝ) (μ : Fin 4) : ph N φ μ ≠ 0 := Complex.exp_ne_zero _

/-- The covariant shift. -/
def Sm' (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) (μ : Fin 4) : Matrix (QTorus N) (QTorus N) ℂ :=
  Matrix.of fun x y => ph N φ μ * (if qshift x μ = y then 1 else 0)

theorem Dm_eq (φ : Fin 4 → ℝ) (μ : Fin 4) : Dm N φ μ = Sm' N φ μ - 1 := by
  ext x y; simp [Dm, Sm', Matrix.one_apply]

theorem Sm_mul_apply (φ : Fin 4 → ℝ) (μ : Fin 4) (A : Matrix (QTorus N) (QTorus N) ℂ) (x y : QTorus N) :
    (Sm' N φ μ * A) x y = ph N φ μ * A (qshift x μ) y := by
  simp [Sm', Matrix.mul_apply]

theorem SmH_apply (φ : Fin 4 → ℝ) (μ : Fin 4) (x y : QTorus N) :
    (Sm' N φ μ)ᴴ x y = (ph N φ μ)⁻¹ * if back x μ = y then 1 else 0 := by
  rw [conjTranspose_apply, Sm', Matrix.of_apply, star_mul', star_ph]
  have h : qshift y μ = x ↔ back x μ = y := by
    constructor
    · rintro rfl; exact back_qshift y μ
    · rintro rfl; exact qshift_back x μ
  simp only [h]
  split_ifs <;> simp

theorem SmH_mul_apply (φ : Fin 4 → ℝ) (μ : Fin 4) (A : Matrix (QTorus N) (QTorus N) ℂ) (x y : QTorus N) :
    ((Sm' N φ μ)ᴴ * A) x y = (ph N φ μ)⁻¹ * A (back x μ) y := by
  rw [Matrix.mul_apply]
  simp only [SmH_apply, mul_assoc]
  simp

theorem Sm_comm (φ : Fin 4 → ℝ) (α β : Fin 4) : Sm' N φ α * Sm' N φ β = Sm' N φ β * Sm' N φ α := by
  ext x y
  rw [Sm_mul_apply, Sm_mul_apply]
  simp only [Sm', Matrix.of_apply]
  rw [qshift_comm' x β α]; ring

theorem SmH_Sm (φ : Fin 4 → ℝ) (μ : Fin 4) : (Sm' N φ μ)ᴴ * Sm' N φ μ = 1 := by
  ext x y
  rw [SmH_mul_apply]
  simp only [Sm', Matrix.of_apply, Matrix.one_apply]
  rw [qshift_back, ← mul_assoc, inv_mul_cancel₀ (ph_ne φ μ), one_mul]

theorem Sm_SmH (φ : Fin 4 → ℝ) (μ : Fin 4) : Sm' N φ μ * (Sm' N φ μ)ᴴ = 1 := mul_eq_one_comm.1 (SmH_Sm φ μ)

theorem Sm_normal (φ : Fin 4 → ℝ) (α β : Fin 4) : Sm' N φ α * (Sm' N φ β)ᴴ = (Sm' N φ β)ᴴ * Sm' N φ α := by
  calc _ = (Sm' N φ β)ᴴ * Sm' N φ β * (Sm' N φ α * (Sm' N φ β)ᴴ) := by rw [SmH_Sm, Matrix.one_mul]
    _ = (Sm' N φ β)ᴴ * (Sm' N φ β * Sm' N φ α) * (Sm' N φ β)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (Sm' N φ β)ᴴ * Sm' N φ α * (Sm' N φ β * (Sm' N φ β)ᴴ) := by rw [Sm_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Sm_SmH, Matrix.mul_one]

theorem Dm_normal (φ : Fin 4 → ℝ) (α β : Fin 4) : Dm N φ α * (Dm N φ β)ᴴ = (Dm N φ β)ᴴ * Dm N φ α := by
  simp only [Dm_eq, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Sm_normal φ α β]
  abel

theorem Dm_comm (φ : Fin 4 → ℝ) (α β : Fin 4) : Dm N φ α * Dm N φ β = Dm N φ β * Dm N φ α := by
  simp only [Dm_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Sm_comm φ α β]
  abel

/-- The Laplacian of the differences is the twisted Laplacian. -/
theorem Lg_eq (φ : Fin 4 → ℝ) : Lg (Dm N φ) = tM N φ := by
  ext x y
  rw [Lg, Matrix.sum_apply, tM, Matrix.of_apply, tl]
  refine sum_congr rfl fun μ _ => ?_
  have h : (Dm N φ μ)ᴴ * Dm N φ μ = 2 - Sm' N φ μ - (Sm' N φ μ)ᴴ := by
    rw [Dm_eq, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, SmH_Sm]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [show (2 : Matrix (QTorus N) (QTorus N) ℂ) = 1 + 1 by norm_num]; abel
  rw [h, Matrix.sub_apply, Matrix.sub_apply, SmH_apply]
  have h2 : (2 : Matrix (QTorus N) (QTorus N) ℂ) x y = 2 * (if x = y then 1 else 0) := by
    rw [show (2 : Matrix (QTorus N) (QTorus N) ℂ) = 1 + 1 by norm_num, Matrix.add_apply, Matrix.one_apply]; ring
  rw [h2]
  simp only [Sm', Matrix.of_apply, Pi.single_apply]

/-- Gram matrix of the action of a charged component around the flat connection with twists `φ`. -/
def Qc (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) : Matrix (QTorus N × Fin 4) (QTorus N × Fin 4) ℂ := Qg (Dm N φ)

/-- **The one-loop weight of a flat connection.** For every choice of `V` links fixed by the gauge. -/
theorem det_gauge {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (h : φ ≠ 0)
    {R : Type*} [Fintype R] [DecidableEq R] (e : QTorus N ⊕ R ≃ QTorus N × Fin 4) :
    ((Qc N φ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det =
      ((‖((g0 (Dm N φ)).submatrix (e ∘ Sum.inl) id).det‖ ^ 2 * Dt N φ ^ 2 : ℝ) : ℂ) := by
  have hD := Dt_pos hB hφ h
  have h1 : (Lg (Dm N φ)).det = ((Dt N φ : ℝ) : ℂ) := by rw [Lg_eq, det_tM]
  have h2 := det_fix (Dm N φ) (Dm_normal φ) (Dm_comm φ) e (by
    rw [h1]; exact (Complex.ofReal_ne_zero.2 hD.ne').isUnit)
  rw [Qc, h2, h1]
  push_cast
  congr 1
  exact Complex.conj_mul' _

end YangMills.TrackVL
