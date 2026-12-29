import YangMills.TrackVL.Weight
import YangMills.TrackWC.OneLoop
import YangMills.TrackVW.Torus

/-!
# Track VW, part 2: the charged determinant in the full axial gauge

`Dw`: covariant differences with the twist on the wrapping links. It is conjugate to the uniform `Dm` of Track VL by a diagonal unitary
matrix. `gE i`: the links fixed by the gauge (tree, and the closing link of direction `i`) and the others.
`det_ch`: the determinant of the charged form on the other links is `4 sin² (φ_i / 2) · Dt²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackWC YangMills.TrackVL

namespace YangMills.TrackVW

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The phase of a link: the twist sits on the wrapping links. -/
def Vw (φ : Fin 4 → ℝ) (x : QTorus N) (μ : Fin 4) : ℂ := if x μ = -1 then Complex.exp (φ μ * Complex.I) else 1

variable (N) in
/-- Covariant difference with the twist on the wrapping links. -/
def Dw (φ : Fin 4 → ℝ) (μ : Fin 4) : Matrix (QTorus N) (QTorus N) ℂ :=
  Matrix.of fun x y => Vw φ x μ * (if qshift x μ = y then 1 else 0) - if x = y then 1 else 0

/-- The exponent of the gauge transformation. -/
def ga (φ : Fin 4 → ℝ) (x : QTorus N) : ℝ := ∑ μ, φ μ * (x μ).val / N μ

/-- The gauge transformation. -/
def gw (φ : Fin 4 → ℝ) (x : QTorus N) : ℂ := Complex.exp (ga φ x * Complex.I)

theorem gw_ne (φ : Fin 4 → ℝ) (x : QTorus N) : gw φ x ≠ 0 := Complex.exp_ne_zero _

theorem star_expI (a : ℝ) : star (Complex.exp (a * Complex.I)) = (Complex.exp (a * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg]
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]; congr 1; simp

theorem ga_shift (φ : Fin 4 → ℝ) (x : QTorus N) (μ : Fin 4) :
    ga φ x + φ μ / N μ = (if x μ = -1 then φ μ else 0) + ga φ (qshift x μ) := by
  have hN : (N μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have h : ga φ (qshift x μ) - ga φ x = φ μ / N μ - if x μ = -1 then φ μ else 0 := by
    unfold ga
    rw [← sum_sub_distrib, sum_eq_single μ]
    · rw [qshift_same, val_add_one]
      split_ifs <;> field_simp <;> ring
    · intro ν _ hν; rw [qshift_ne _ hν]; ring
    · simp
  linarith

theorem gw_shift (φ : Fin 4 → ℝ) (x : QTorus N) (μ : Fin 4) :
    gw φ x * TrackVL.ph N φ μ = Vw φ x μ * gw φ (qshift x μ) := by
  have h := ga_shift φ x μ
  have e : (gw φ x * TrackVL.ph N φ μ) = Complex.exp (((ga φ x + φ μ / N μ : ℝ) : ℂ) * Complex.I) := by
    unfold gw TrackVL.ph; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, h]
  unfold Vw gw
  split_ifs
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [one_mul, zero_add]

theorem Dw_eq (φ : Fin 4 → ℝ) (μ : Fin 4) :
    Dw N φ μ = diagonal (gw φ) * Dm N φ μ * diagonal fun x => (gw φ x)⁻¹ := by
  ext x y
  rw [mul_diagonal, diagonal_mul, Dw, Dm, of_apply, of_apply]
  have h1 := gw_shift φ x μ
  have h2 := gw_ne φ x
  have h3 := gw_ne φ y
  have a : (gw φ x * TrackVL.ph N φ μ * if qshift x μ = y then 1 else 0) * (gw φ y)⁻¹ =
      Vw φ x μ * if qshift x μ = y then 1 else 0 := by
    split_ifs with h
    · subst h; rw [mul_one, mul_one, h1, mul_assoc, mul_inv_cancel₀ h3, mul_one]
    · simp
  have b : (gw φ x * if x = y then 1 else 0) * (gw φ y)⁻¹ = if x = y then 1 else 0 := by
    split_ifs with h
    · subst h; rw [mul_one, mul_inv_cancel₀ h2]
    · simp
  rw [mul_sub, sub_mul, ← mul_assoc, a, b]

theorem G_inv (φ : Fin 4 → ℝ) : (diagonal fun x : QTorus N => (gw φ x)⁻¹) * diagonal (gw φ) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x; exact inv_mul_cancel₀ (gw_ne φ x)

theorem G_star (φ : Fin 4 → ℝ) : (diagonal (gw φ))ᴴ = diagonal fun x : QTorus N => (gw φ x)⁻¹ := by
  rw [diagonal_conjTranspose]; congr 1; funext x; exact star_expI _

theorem conj_mul (φ : Fin 4 → ℝ) (A B : Matrix (QTorus N) (QTorus N) ℂ) :
    (diagonal (gw φ) * A * diagonal fun x => (gw φ x)⁻¹) * (diagonal (gw φ) * B * diagonal fun x => (gw φ x)⁻¹) =
      diagonal (gw φ) * (A * B) * diagonal fun x => (gw φ x)⁻¹ := by
  calc _ = diagonal (gw φ) * A * ((diagonal fun x => (gw φ x)⁻¹) * diagonal (gw φ)) * B *
        diagonal (fun x => (gw φ x)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [G_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem DwH_eq (φ : Fin 4 → ℝ) (μ : Fin 4) :
    (Dw N φ μ)ᴴ = diagonal (gw φ) * (Dm N φ μ)ᴴ * diagonal fun x => (gw φ x)⁻¹ := by
  rw [Dw_eq, conjTranspose_mul, conjTranspose_mul, G_star, ← G_star φ, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem Dw_normal (φ : Fin 4 → ℝ) (α β : Fin 4) : Dw N φ α * (Dw N φ β)ᴴ = (Dw N φ β)ᴴ * Dw N φ α := by
  rw [DwH_eq, Dw_eq, conj_mul, conj_mul, Dm_normal]

theorem Dw_comm (φ : Fin 4 → ℝ) (α β : Fin 4) : Dw N φ α * Dw N φ β = Dw N φ β * Dw N φ α := by
  rw [Dw_eq, Dw_eq, conj_mul, conj_mul, Dm_comm]

theorem det_Lg (φ : Fin 4 → ℝ) : (Lg (Dw N φ)).det = ((Dt N φ : ℝ) : ℂ) := by
  have h : Lg (Dw N φ) = diagonal (gw φ) * Lg (Dm N φ) * diagonal fun x => (gw φ x)⁻¹ := by
    unfold Lg
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun μ _ => ?_
    rw [DwH_eq, Dw_eq, conj_mul]
  have h1 := congrArg det (G_inv (N := N) φ)
  rw [det_mul, det_one] at h1
  rw [h, det_mul, det_mul, Lg_eq, det_tM]
  linear_combination ((Dt N φ : ℝ) : ℂ) * h1

/-! ## The links fixed by the gauge -/

/-- The links other than the fixed ones. -/
abbrev Rx (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] := Fin 3 ⊕ Off N

/-- Link as a pair. -/
def pr (ℓ : Link (QTorus N)) : QTorus N × Fin 4 := (ℓ.site, ℓ.dir)

/-- The free links. -/
def fr (i : Fin 4) : Rx N → Link (QTorus N) := Sum.elim (fun j => sp N (i.succAbove j)) Subtype.val

/-- The fixed links: `0` for the closing link of direction `i`, `x ≠ 0` for the tree link ending at `x`. -/
def fx (i : Fin 4) (x : QTorus N) : Link (QTorus N) := if h : x = 0 then sp N i else ((tE N).symm ⟨x, h⟩).1

theorem gE_bij (i : Fin 4) : Function.Bijective (Sum.elim (fun x => pr (fx (N := N) i x)) fun r => pr (fr i r)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, μ⟩
    by_cases ht : Tree (⟨x, μ⟩ : Link (QTorus N))
    · refine ⟨Sum.inl (tE N ⟨_, ht⟩).1, ?_⟩
      show pr (fx i _) = _
      rw [fx, dif_neg (tE N ⟨_, ht⟩).2]
      simp [pr]
    · by_cases hs : Spec (⟨x, μ⟩ : Link (QTorus N))
      · have e := spec_iff.1 hs
        rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
        · refine ⟨Sum.inl 0, ?_⟩
          show pr (fx _ 0) = _
          rw [fx, dif_pos rfl]; exact (congrArg pr e).symm
        · exact ⟨Sum.inr (Sum.inl j), (congrArg pr e).symm⟩
      · exact ⟨Sum.inr (Sum.inr ⟨_, ht, hs⟩), rfl⟩
  · have h := nO_eq (N := N)
    unfold nO nV at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

/-- All links: fixed and free. -/
def gE (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (i : Fin 4) : QTorus N ⊕ Rx N ≃ QTorus N × Fin 4 := Equiv.ofBijective _ (gE_bij i)

/-- Differences along the tree, with the value at the origin. -/
def Mz (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Matrix (QTorus N) (QTorus N) ℂ :=
  Matrix.of fun x y => (if x = y then 1 else 0) - if h : x = 0 then 0 else if par ⟨x, h⟩ = y then 1 else 0

theorem Mz_off {x y : QTorus N} (h : ht (fun _ => True) x ≤ ht (fun _ => True) y) (hne : x ≠ y) : Mz N x y = 0 := by
  rw [Mz, of_apply, if_neg hne]
  split_ifs with h0 h1
  · simp
  · have := par_lt ⟨x, h0⟩; rw [h1] at this; simp only at this; omega
  · simp

theorem Mz_diag (x : QTorus N) : Mz N x x = 1 := by
  rw [Mz, of_apply, if_pos rfl]
  split_ifs with h0 h1
  · simp
  · have := par_lt ⟨x, h0⟩; rw [h1] at this; simp only at this; omega
  · simp

theorem det_Mz : (Mz N).det = 1 := by
  have hB : (Mz N).BlockTriangular fun x => OrderDual.toDual (ht (fun _ => True) x) := fun x y h =>
    Mz_off (le_of_lt h) fun e => by subst e; exact lt_irrefl _ h
  rw [hB.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (Mz N).toSquareBlock (fun x => OrderDual.toDual (ht (fun _ => True) x)) a = 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]; exact Mz_diag x
    · rw [if_neg fun e => hxy (congrArg Subtype.val e)]
      exact Mz_off (le_of_eq (OrderDual.toDual.injective (hx.trans hy.symm))) hxy
  rw [this, Matrix.det_one]

/-- The Faddeev-Popov matrix with a free coefficient. -/
def Fc (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (i : Fin 4) (c : ℂ) : Matrix (QTorus N) (QTorus N) ℂ :=
  (Mz N).updateRow 0 (c • Pi.single 0 1 + (-1 : ℂ) • Pi.single (sp N i).site 1)

theorem det_Fc (i : Fin 4) (c : ℂ) : (Fc N i c).det = c - 1 := by
  have h0 : (Mz N).updateRow 0 (Pi.single 0 1) = Mz N := by
    have : (Pi.single 0 1 : QTorus N → ℂ) = Mz N 0 := by
      funext y; simp [Mz, Pi.single_apply, eq_comm]
    rw [this, updateRow_eq_self]
  have h1 : ∀ c, (Fc N i c).det = c + -1 * ((Mz N).updateRow 0 (Pi.single (sp N i).site 1)).det := fun c => by
    rw [Fc, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, h0, det_Mz, mul_one]
  have h2 : (Fc N i 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
    funext x
    by_cases hx : x = 0
    · subst hx
      rw [mulVec, Fc, updateRow_self]
      simp [dotProduct, sum_add_distrib, Pi.single_apply]
    · rw [mulVec, Fc, updateRow_ne hx]
      simp [dotProduct, Mz, hx, sum_sub_distrib]
  have h3 := h1 1
  rw [h2] at h3
  rw [h1]
  linear_combination -h3

theorem F_eq (i : Fin 4) (φ : Fin 4 → ℝ) :
    (g0 (Dw N φ)).submatrix (gE N i ∘ Sum.inl) id = Fc N i (Complex.exp (φ i * Complex.I)) := by
  ext x y
  have e : (gE N i ∘ Sum.inl) x = pr (fx i x) := rfl
  rw [submatrix_apply, e, id, g0, of_apply]
  show Dw N φ (fx i x).dir (fx i x).site y = _
  by_cases hx : x = 0
  · subst hx
    have e1 : fx (N := N) i 0 = sp N i := dif_pos rfl
    have e2 : qshift (sp N i).site i = (0 : QTorus N) := by
      funext ν
      by_cases h : ν = i
      · subst h; rw [qshift_same]; simp [sp]
      · rw [qshift_ne _ h]; simp [sp, h]
    rw [Fc, updateRow_self, e1, Dw, of_apply]
    show Vw φ (sp N i).site i * (if qshift (sp N i).site i = y then 1 else 0) - _ = _
    rw [e2, Vw, if_pos (show (sp N i).site i = -1 by simp [sp])]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm (a := y)]
    ring
  · have e1 : fx i x = ((tE N).symm ⟨x, hx⟩).1 := dif_neg hx
    have h1 := ((tE N).symm ⟨x, hx⟩).2.2
    have h2 := par_spec ⟨x, hx⟩
    rw [Fc, updateRow_ne hx, e1, Dw, of_apply, Mz, of_apply, dif_neg hx, Vw, if_neg h1, one_mul]
    unfold par at h2 ⊢
    rw [h2]

theorem norm_expI_sub (φ : ℝ) : ‖Complex.exp (φ * Complex.I) - 1‖ ^ 2 = cw φ := by
  have e : Complex.exp (φ * Complex.I) - 1 = ⟨Real.cos φ - 1, Real.sin φ⟩ := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, e, Complex.normSq_mk, cw]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- **The charged determinant in the axial gauge.** -/
theorem det_ch {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (h : φ ≠ 0) (i : Fin 4) :
    ((Qg (Dw N φ)).submatrix (gE N i ∘ Sum.inr) (gE N i ∘ Sum.inr)).det = ((cw (φ i) * Dt N φ ^ 2 : ℝ) : ℂ) := by
  have hD := Dt_pos hB hφ h
  have h2 := det_fix (Dw N φ) (Dw_normal φ) (Dw_comm φ) (gE N i) (by
    rw [det_Lg]; exact (Complex.ofReal_ne_zero.2 hD.ne').isUnit)
  rw [h2, F_eq, det_Fc, det_Lg, ← norm_expI_sub]
  push_cast
  congr 1
  exact Complex.conj_mul' _

end YangMills.TrackVW
