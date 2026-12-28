import YangMills.TrackT3D.AbelianTwist

/-!
# Track AD: the abelian bound on a centre twist, corrected

`TrackT3D.AbelianDomination` is a statement on every periodic box. On boxes that are long in one direction of the
twisted plane it fails numerically (`docs/tracks/AD.md`).

* `not_abelianDomination`: if on one box SU(2) pays at least `δ` and `δ` exceeds the U(1) bound, the lemma is false.
* `FamilyBound K`: the **open** weak form, only on the boxes `2L × 4L × 4L`; `family_onset` is what it gives.
* `spin_twist_lower`: the analogue for spins in SU(2) (the O(4) model) holds on every finite graph. A twist spread
  with angles `f e` costs at most `β ∑ (1 - cos (f e))`, the bound for the plane rotator.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMills.TrackG YangMills.TrackEN YangMills.TrackT3D

noncomputable section

namespace YangMills.TrackAD

local notation "G2" => UGroup.su2.carrier

theorem Ztw2_pos (Γ : Graph) (β : ℝ) : 0 < Ztw2 Γ β 1 := by
  haveI : IsProbabilityMeasure (haarG UGroup.su2) := inferInstance
  unfold Ztw2
  refine integral_exp_pos (integrable_cont ?_)
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
  refine continuous_const.mul (continuous_ht.comp ?_)
  unfold plaqHol; fun_prop

/-- One box on which SU(2) pays more than the U(1) bound refutes the lemma. -/
theorem not_abelianDomination (A B C : ℕ) {β δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hβ : 0 ≤ β)
    (hb : β * (Real.pi ^ 2 * (C + 1) / (2 * ((A + 1) * (B + 1)))) < δ)
    (hf : Ztw2 (box A B C) β (sgn A B C) ≤ Real.exp (-δ) * Ztw2 (box A B C) β 1) :
    ¬ AbelianDomination := fun h => by
  have h1 := (su2_twist_lower h A B C hA hB hC hβ).trans hf
  have h2 := le_of_mul_le_mul_right h1 (Ztw2_pos _ _)
  rw [Real.exp_le_exp] at h2
  linarith

/-- **Open.** On the boxes `2L × 4L × 4L` a centre twist costs SU(2) at most `K β / L`. -/
def FamilyBound (K : ℝ) : Prop := ∀ (L : ℕ) (β : ℝ), 1 ≤ L → 0 ≤ β →
  Real.exp (-(K * β / L)) * Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β 1 ≤
    Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β (sgn (2 * L - 1) (4 * L - 1) (4 * L - 1))

/-- At side `L ≥ K β / δ` the twist changes `Z` by a fraction `δ` at most. -/
theorem family_onset {K : ℝ} (h : FamilyBound K) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (L : ℕ) (hL : 1 ≤ L)
    (hs : K * β / δ ≤ L) :
    (1 - δ) * Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β 1 ≤
      Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β (sgn (2 * L - 1) (4 * L - 1) (4 * L - 1)) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Ztw2_nonneg _ _ _)) (h L β hL hβ)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have : K * β / L ≤ δ := by
    rw [div_le_iff₀ hδ] at hs
    rw [div_le_iff₀ hL0]; linarith
  linarith [Real.add_one_le_exp (-(K * β / L))]

/-! ## Spins -/

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Spins in SU(2) on a finite graph, coupling `β * m e` on the edge `e`. For unit vectors in `ℝ⁴` the energy of an
edge is their scalar product. -/
def Zspin (s t : E → V) (β : ℝ) (m : E → ℝ) : ℝ :=
  ∫ S : V → G2, Real.exp (β * ∑ e, m e * ht (S (s e) * (S (t e))⁻¹)) ∂(Measure.pi fun _ => haarG UGroup.su2)

/-- The part of a link that a diagonal rotation mixes with `ht`. -/
def hy (U : G2) : ℝ := ((U.1 0 0).im - (U.1 1 1).im) / 2

theorem continuous_hy : Continuous hy := by
  unfold hy
  exact ((Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 0)).sub
    (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 1 1))).div_const 2

theorem ht_diag (z : Circle) (U : G2) : ht (ι₁ z * U) = (z : ℂ).re * ht U - (z : ℂ).im * hy U := by
  show (Matrix.trace (!![(z : ℂ), 0; 0, star (z : ℂ)] * U.1)).re / 2 = _
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp [ht, hy, Matrix.trace_fin_two, Fin.sum_univ_two]
  ring

/-- `iσ₂`. -/
def J : G2 := ⟨!![0, 1; -1, 0], by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

theorem hy_J (U : G2) : hy (J * U * J⁻¹) = -hy U := by
  have e : (J * U * J⁻¹).1 = !![0, 1; -1, 0] * U.1 * star !![0, 1; -1, 0] := rfl
  rw [hy, e]
  simp [hy, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply]
  ring

theorem spin_twist_lower (s t : E → V) {β : ℝ} (hβ : 0 ≤ β) (m f : E → ℝ) (c : V → Circle)
    (hc : ∀ e, (m e : ℂ) * (c (s e) * (c (t e))⁻¹ : Circle) = Complex.exp (f e * Complex.I)) :
    Real.exp (-(β * ∑ e, (1 - Real.cos (f e)))) * Zspin s t β 1 ≤ Zspin s t β m := by
  haveI : IsProbabilityMeasure (haarG UGroup.su2) := inferInstance
  set μ : Measure (V → G2) := Measure.pi fun _ => haarG UGroup.su2
  let x : (V → G2) → E → ℝ := fun S e => ht (S (s e) * (S (t e))⁻¹)
  let y : (V → G2) → E → ℝ := fun S e => hy (S (s e) * (S (t e))⁻¹)
  have cx : ∀ e, Continuous fun S => x S e := fun e => continuous_ht.comp (by fun_prop)
  have cy : ∀ e, Continuous fun S => y S e := fun e => continuous_hy.comp (by fun_prop)
  let F : ℝ → (V → G2) → ℝ := fun r S =>
    Real.exp (β * ∑ e, (x S e * Real.cos (f e) - r * (y S e * Real.sin (f e))))
  have cF : ∀ r, Continuous (F r) := fun r => by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
    exact ((cx e).mul continuous_const).sub (continuous_const.mul ((cy e).mul continuous_const))
  have e1 : Zspin s t β m = ∫ S, F 1 S ∂μ := by
    unfold Zspin
    rw [← integral_mul_left_eq_self _ (fun v => ι₁ (c v))]
    refine integral_congr_ae (Eventually.of_forall fun S => ?_)
    show Real.exp _ = Real.exp _
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    have h0 : ht ((ι₁ (c (s e)) * S (s e)) * (ι₁ (c (t e)) * S (t e))⁻¹) =
        ht (ι₁ (c (s e) * (c (t e))⁻¹) * (S (s e) * (S (t e))⁻¹)) := by
      rw [← ht_conj (ι₁ (c (t e)))⁻¹, mul_comm (c (s e)), map_mul, map_inv]
      congr 1; group
    have hr := congrArg Complex.re (hc e)
    have hi := congrArg Complex.im (hc e)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hr
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hi
    show m e * ht ((ι₁ (c (s e)) * S (s e)) * (ι₁ (c (t e)) * S (t e))⁻¹) = _
    rw [h0, ht_diag, ← hr, ← hi]
    simp only [x, y]; ring
  have e2 : ∫ S, F 1 S ∂μ = ∫ S, F (-1) S ∂μ := by
    rw [← integral_mul_left_eq_self (F 1) (fun _ => J)]
    refine integral_congr_ae (Eventually.of_forall fun S => ?_)
    show Real.exp _ = Real.exp _
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    have g : (J * S (s e)) * (J * S (t e))⁻¹ = J * (S (s e) * (S (t e))⁻¹) * J⁻¹ := by group
    show ht ((J * S (s e)) * (J * S (t e))⁻¹) * _ - 1 * (hy ((J * S (s e)) * (J * S (t e))⁻¹) * _) = _
    rw [g, ht_conj, hy_J]
    simp only [x, y]; ring
  have key : ∀ S, Real.exp (-(β * ∑ e, (1 - Real.cos (f e)))) * Real.exp (β * ∑ e, x S e) ≤
      (F 1 S + F (-1) S) / 2 := fun S => by
    set a := β * ∑ e, x S e * Real.cos (f e)
    set b := β * ∑ e, y S e * Real.sin (f e)
    have f1 : F 1 S = Real.exp (a - b) := by
      show Real.exp _ = _
      congr 1; simp only [a, b, one_mul, Finset.sum_sub_distrib]; ring
    have f2 : F (-1) S = Real.exp (a + b) := by
      show Real.exp _ = _
      congr 1; simp only [a, b, neg_mul, one_mul, sub_neg_eq_add, Finset.sum_add_distrib]; ring
    have h1 : Real.exp a ≤ (F 1 S + F (-1) S) / 2 := by
      rw [f1, f2, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      have := Real.one_le_cosh b
      rw [Real.cosh_eq] at this
      nlinarith [Real.exp_pos a]
    refine le_trans ?_ h1
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ∑ e, x S e - ∑ e, (1 - Real.cos (f e)) ≤ ∑ e, x S e * Real.cos (f e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hx : x S e ≤ 1 := (ht_le _).trans_eq ht_one
      nlinarith [Real.cos_le_one (f e)]
    simp only [a]
    nlinarith
  have lhs : Zspin s t β 1 = ∫ S, Real.exp (β * ∑ e, x S e) ∂μ := by simp [Zspin, x, μ]
  have i0 : Integrable (fun S => Real.exp (β * ∑ e, x S e)) μ := integrable_cont
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => cx e)))
  have i1 : ∀ r, Integrable (F r) μ := fun r => integrable_cont (cF r)
  rw [lhs, ← integral_const_mul]
  refine (integral_mono (i0.const_mul _) (((i1 1).add (i1 (-1))).div_const 2) key).trans_eq ?_
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add (i1 1) (i1 (-1)), ← e2, ← e1]; ring

end YangMills.TrackAD
