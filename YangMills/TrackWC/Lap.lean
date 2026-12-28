import YangMills.TrackWC.Flux
import YangMills.TrackWC.Lin
import YangMills.TrackWC.Cheb

/-!
# Track WC, part 18: the lattice Laplacian

`Am N`: the matrix of `φ ↦ lap φ + mean φ`. `det_Am`: its determinant is the product of the nonzero eigenvalues
`Σ_μ (2 - 2 cos (2π k_μ / N_μ))`. `Am_posDef`, `form_Am`, `sq_Am`: its two quadratic forms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackE
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- Number of sites. -/
def nV : ℕ := Fintype.card (QTorus N)

theorem nV_eq : (nV N : ℝ) = ∏ μ, (N μ : ℝ) := by
  rw [nV, Fintype.card_pi]; simp only [ZMod.card]; push_cast; rfl

theorem nV_pos : (0 : ℝ) < nV N := by
  rw [nV_eq]; exact Finset.prod_pos fun μ _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))

theorem sum_back {M : Type*} [AddCommMonoid M] (f : QTorus N → M) (μ : Fin 4) :
    ∑ x, f (back x μ) = ∑ x, f x := (shE μ).symm.sum_comp f

theorem back_qshift (x : QTorus N) (μ : Fin 4) : back (qshift x μ) μ = x := (shE μ).left_inv x

/-- The lattice Laplacian (positive). -/
def lap (φ : QTorus N → ℝ) (x : QTorus N) : ℝ := ∑ μ, (2 * φ x - φ (qshift x μ) - φ (back x μ))

theorem sum_lap (φ : QTorus N → ℝ) : ∑ x, lap φ x = 0 := by
  unfold lap
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_shift φ, sum_back φ, ← Finset.mul_sum]; ring

variable (N) in
/-- Laplacian plus the projection to constants. -/
def LA : (QTorus N → ℝ) →ₗ[ℝ] (QTorus N → ℝ) where
  toFun φ x := lap φ x + (∑ y, φ y) / nV N
  map_add' φ ψ := by
    funext x
    simp only [lap, Pi.add_apply, Finset.sum_add_distrib, add_div]
    rw [show (∑ μ, (2 * (φ x + ψ x) - (φ (qshift x μ) + ψ (qshift x μ)) - (φ (back x μ) + ψ (back x μ)))) =
      (∑ μ, (2 * φ x - φ (qshift x μ) - φ (back x μ))) + ∑ μ, (2 * ψ x - ψ (qshift x μ) - ψ (back x μ)) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  map_smul' c φ := by
    funext x
    simp only [lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, ← Finset.mul_sum,
      mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (N) in
/-- Its matrix. -/
def Am : Matrix (QTorus N) (QTorus N) ℝ := LinearMap.toMatrix' (LA N)

theorem Am_mulVec (φ : QTorus N → ℝ) (x : QTorus N) : (Am N *ᵥ φ) x = lap φ x + (∑ y, φ y) / nV N := by
  rw [Am, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

/-- The bilinear form. -/
theorem bil_Am (ψ φ : QTorus N → ℝ) : ψ ⬝ᵥ Am N *ᵥ φ =
    ∑ μ, ∑ x, (ψ (qshift x μ) - ψ x) * (φ (qshift x μ) - φ x) + (∑ x, ψ x) * (∑ x, φ x) / nV N := by
  have h1 : ∀ μ : Fin 4, ∑ x, (ψ (qshift x μ) - ψ x) * (φ (qshift x μ) - φ x) =
      ∑ x, ψ x * (2 * φ x - φ (qshift x μ) - φ (back x μ)) := fun μ => by
    have e1 := sum_shift (fun x => ψ x * φ x) μ
    have e2 := sum_shift (fun x => ψ x * φ (back x μ)) μ
    simp only [back_qshift] at e2
    have e3 : ∀ x, (ψ (qshift x μ) - ψ x) * (φ (qshift x μ) - φ x) = ψ (qshift x μ) * φ (qshift x μ) -
        ψ (qshift x μ) * φ x - ψ x * φ (qshift x μ) + ψ x * φ x := fun x => by ring
    have e4 : ∀ x, ψ x * (2 * φ x - φ (qshift x μ) - φ (back x μ)) = ψ x * φ x -
        ψ x * φ (back x μ) - ψ x * φ (qshift x μ) + ψ x * φ x := fun x => by ring
    simp only [e3, e4, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2]
  simp only [dotProduct, Am_mulVec, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [h1, lap, Finset.mul_sum]
    exact Finset.sum_comm
  · rw [← Finset.sum_mul, mul_div_assoc]

theorem form_Am (φ : QTorus N → ℝ) : φ ⬝ᵥ Am N *ᵥ φ =
    ∑ μ, ∑ x, (φ (qshift x μ) - φ x) ^ 2 + (∑ x, φ x) ^ 2 / nV N := by
  rw [bil_Am]; simp only [← sq]

theorem sq_Am (φ : QTorus N → ℝ) : ∑ x, (Am N *ᵥ φ) x ^ 2 = ∑ x, lap φ x ^ 2 + (∑ x, φ x) ^ 2 / nV N := by
  have hV := nV_pos (N := N)
  simp only [Am_mulVec, add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : ∑ x, 2 * lap φ x * ((∑ y, φ y) / nV N) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_lap]; ring
  rw [e, add_zero]
  congr 1
  show (nV N : ℝ) * _ = _
  field_simp

theorem Am_symm : (Am N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext x y
  have h : ∀ a b : QTorus N, Am N a b = (Pi.single a 1 : QTorus N → ℝ) ⬝ᵥ Am N *ᵥ Pi.single b 1 := fun a b => by
    simp
  rw [Matrix.transpose_apply, h, h, bil_Am, bil_Am]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [mul_comm (∑ x, (Pi.single y 1 : QTorus N → ℝ) x)]

theorem Am_posSemidef : (Am N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Am_symm fun φ => ?_
  rw [star_trivial, form_Am]
  have hV := nV_pos (N := N)
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-! ## Diagonalization -/

/-- Characters. -/
def ch (k x : QTorus N) : ℂ := ∏ μ, ZMod.stdAddChar (k μ * x μ)

theorem ch_add (k x y : QTorus N) : ch k (x + y) = ch k x * ch k y := by
  simp only [ch, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem ch_shift (k x : QTorus N) (μ : Fin 4) : ch k (qshift x μ) = ch k x * ZMod.stdAddChar (k μ) := by
  have e : qshift x μ = x + fun ν => if ν = μ then 1 else 0 := rfl
  rw [e, ch_add]
  congr 1
  rw [ch, Finset.prod_eq_single μ]
  · simp
  · intro ν _ hν; simp [hν]
  · simp

theorem ch_back (k x : QTorus N) (μ : Fin 4) : ch k (back x μ) = ch k x * ZMod.stdAddChar (-(k μ)) := by
  have h := ch_shift k (back x μ) μ
  rw [qshift_back] at h
  rw [h, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one]

theorem sum_ch (x : QTorus N) : ∑ k, ch k x = if x = 0 then (nV N : ℂ) else 0 := by
  have h1 : ∑ k, ch k x = ∏ μ, ∑ j : ZMod (N μ), ZMod.stdAddChar (j * x μ) := by
    rw [Finset.prod_univ_sum]; simp only [Fintype.piFinset_univ]; rfl
  rw [h1]
  have h2 : ∀ μ, ∑ j : ZMod (N μ), ZMod.stdAddChar (j * x μ) = if x μ = 0 then ((N μ : ℕ) : ℂ) else 0 := fun μ => by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (N μ)), ZMod.card]; push_cast; rfl
  simp only [h2]
  split_ifs with h
  · subst h
    have := nV_eq (N := N)
    simp only [Pi.zero_apply, if_true]
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) this
    push_cast at h3
    exact h3.symm
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (if_neg hμ)

theorem ch_comm (k x : QTorus N) : ch k x = ch x k := by
  unfold ch; exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm]

/-- Eigenvalues. -/
def ev (k : QTorus N) : ℝ := ∑ μ, xi (N μ) (k μ)

theorem char_xi (T : ℕ) [NeZero T] (j : ZMod T) :
    (2 : ℂ) - ZMod.stdAddChar j - ZMod.stdAddChar (-j) = (xi T j : ℂ) := by
  have h : ZMod.stdAddChar j = Complex.exp (2 * Real.pi * j.val / T * Complex.I) := by
    have := ZMod.stdAddChar_coe (N := T) (j.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this]; congr 1; push_cast; ring
  have h2 : ZMod.stdAddChar (-j) = Complex.exp (-(2 * Real.pi * j.val / T) * Complex.I) := by
    rw [AddChar.map_neg_eq_inv, h, ← Complex.exp_neg, neg_mul]
  rw [h, h2, xi]
  push_cast
  rw [Complex.cos]; ring

/-- The matrix of characters. -/
def Xm (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Matrix (QTorus N) (QTorus N) ℂ := Matrix.of fun x k => ch k x

theorem det_Xm : (Xm N).det ≠ 0 := by
  have h : Xm N * (Matrix.of fun k y => ch k (-y)) = (nV N : ℂ) • (1 : Matrix (QTorus N) (QTorus N) ℂ) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Xm, Matrix.of_apply, ← ch_add]
    rw [sum_ch, ← sub_eq_add_neg]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [if_neg (sub_ne_zero.2 hxy), if_neg hxy]; simp
  intro h0
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
  have hV : (nV N : ℂ) ≠ 0 := by have := nV_pos (N := N); exact_mod_cast this.ne'
  exact pow_ne_zero _ hV h1.symm

theorem Am_apply (x y : QTorus N) : Am N x y = lap (Pi.single y 1) x + 1 / nV N := by
  have h := Am_mulVec (N := N) (Pi.single y 1) x
  rw [Matrix.mulVec_single_one] at h
  rw [show Am N x y = (Am N).col y x from rfl, h]
  simp

theorem Am_ch : (Am N).map (fun r => (r : ℂ)) * Xm N =
    Xm N * Matrix.diagonal fun k => ((ev k + if k = 0 then 1 else 0 : ℝ) : ℂ) := by
  have hV : (nV N : ℂ) ≠ 0 := by have := nV_pos (N := N); exact_mod_cast this.ne'
  ext x k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [Matrix.map_apply, Am_apply, Xm, Matrix.of_apply]
  have s : ∀ z : QTorus N, ∑ y, (((Pi.single y 1 : QTorus N → ℝ) z : ℝ) : ℂ) * ch k y = ch k z := fun z => by
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb.symm]; simp
    · simp
  have e1 : ∑ y, ((lap (Pi.single y 1) x + 1 / nV N : ℝ) : ℂ) * ch k y =
      (∑ μ, (2 * ch k x - ch k (qshift x μ) - ch k (back x μ))) + (∑ y, ch k y) / nV N := by
    have : ∀ y, ((lap (Pi.single y 1) x + 1 / nV N : ℝ) : ℂ) * ch k y =
        (∑ μ, (2 * ((((Pi.single y 1 : QTorus N → ℝ) x : ℝ) : ℂ) * ch k y) -
          (((Pi.single y 1 : QTorus N → ℝ) (qshift x μ) : ℝ) : ℂ) * ch k y -
          (((Pi.single y 1 : QTorus N → ℝ) (back x μ) : ℝ) : ℂ) * ch k y)) + ch k y / nV N := fun y => by
      unfold lap
      push_cast
      rw [add_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s, s, s]
  rw [e1]
  have e2 : ∑ y, ch k y = if k = 0 then (nV N : ℂ) else 0 := by
    rw [← sum_ch k]; exact Finset.sum_congr rfl fun y _ => ch_comm k y
  rw [e2]
  have e3 : ∀ μ, 2 * ch k x - ch k (qshift x μ) - ch k (back x μ) = ch k x * (xi (N μ) (k μ) : ℂ) := fun μ => by
    rw [ch_shift, ch_back, ← char_xi]; ring
  simp only [e3]
  rw [← Finset.mul_sum]
  unfold ev
  push_cast
  rw [mul_add]
  congr 1
  split_ifs with hk
  · subst hk; rw [div_self hV]; simp [ch]
  · simp

/-- **The determinant.** -/
theorem det_Am : (Am N).det = ∏ k ∈ Finset.univ.erase (0 : QTorus N), ev k := by
  have h := congrArg Matrix.det (Am_ch (N := N))
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, Matrix.det_diagonal] at h
  have h1 := mul_left_cancel₀ det_Xm h
  have h2 : ((Am N).map (fun r => (r : ℂ))).det = (((Am N).det : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (Am N)).symm
  rw [h2] at h1
  have h3 : (Am N).det = ∏ k : QTorus N, (ev k + if k = 0 then 1 else 0) := by
    apply Complex.ofReal_injective; rw [h1]; push_cast; rfl
  rw [h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : QTorus N))]
  have h4 : ev (0 : QTorus N) = 0 := Finset.sum_eq_zero fun μ _ => xi_zero _
  rw [h4, if_pos rfl, zero_add, one_mul]
  exact Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk), add_zero]

theorem xi_pos (T : ℕ) [NeZero T] {j : ZMod T} (hj : j ≠ 0) : 0 < xi T j := by
  have hv0 : j.val ≠ 0 := fun h => hj ((ZMod.val_eq_zero _).1 h)
  have hv1 : j.val < T := ZMod.val_lt _
  have e := xi_int T (j.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
  rw [e]
  have h5 : 0 < Real.sin (Real.pi * (j.val : ℤ) / T) := by
    have hv0' : (0 : ℝ) < j.val := Nat.cast_pos.2 (Nat.pos_of_ne_zero hv0)
    have hv1' : (j.val : ℝ) < T := Nat.cast_lt.2 hv1
    have hM : (0 : ℝ) < T := hv0'.trans hv1'
    rw [Int.cast_natCast]
    refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
    rw [div_lt_iff₀ hM]
    exact mul_lt_mul_of_pos_left hv1' Real.pi_pos
  positivity

theorem ev_pos {k : QTorus N} (hk : k ≠ 0) : 0 < ev k := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hk
  exact Finset.sum_pos' (fun _ _ => xi_nonneg _ _) ⟨μ, Finset.mem_univ μ, xi_pos _ hμ⟩

theorem det_Am_pos : 0 < (Am N).det := by
  rw [det_Am]; exact Finset.prod_pos fun k hk => ev_pos (Finset.ne_of_mem_erase hk)

theorem Am_posDef : (Am N).PosDef := Am_posSemidef.posDef_iff_det_ne_zero.2 det_Am_pos.ne'

end YangMills.TrackWC
