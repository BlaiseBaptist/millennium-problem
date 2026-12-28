import YangMills.TrackF.Characters

/-!
# Track DS: the sign of a crosscap

Two rules for integrating a link of SU(2) that two spin-1/2 plaquettes share, in half traces `ht`.

* `glue`: if the link is run through in opposite directions, the plaquettes join with a positive factor.
* `crosscap`: if one trace runs through it twice in the same direction, the factor is `-1/2`.

A closed surface with an odd number of crosscaps so has a negative weight in the dual form.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B
open Polynomial (Chebyshev.U)

noncomputable section

namespace YangMills.TrackDS

open YangMills.TrackF

theorem chi_one (u : S2) : chi 1 u = 2 * ht u := by simp [chi]

/-- `∫ ht(y)² dy = 1/4`. -/
theorem int_ht_sq : ∫ y, ht y * ht y ∂hS = 1 / 4 := by
  have hc := cont_ht
  have hA := cont_qA
  have hs : ∫ y, ht y * ht y ∂hS = ∫ y, (qA y - ht y * ht y) ∂hS := by
    rw [← integral_mul_left_eq_self (μ := hS) (fun y => ht y * ht y) (γsu2 (Real.pi / 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hp : ph (Real.pi / 2) = Complex.I := by
      apply Complex.ext
      · rw [ph_re]; simp
      · rw [ph_im]; simp
    have e1 : ea (γsu2 (Real.pi / 2)) = ph (Real.pi / 2) := rfl
    have e2 : ec (γsu2 (Real.pi / 2)) = 0 := rfl
    have e : ea (γsu2 (Real.pi / 2) * y) = Complex.I * ea y := by
      rw [ea_mul, e1, e2, hp]; simp
    show ht (γsu2 (Real.pi / 2) * y) * ht (γsu2 (Real.pi / 2) * y) = qA y - ht y * ht y
    rw [ht_eq, e, ht_eq, qA, Complex.normSq_apply]
    simp
  have hs2 : ∫ y, (qA y - ht y * ht y) ∂hS = ∫ y, qA y ∂hS - ∫ y, ht y * ht y ∂hS :=
    integral_sub (integrable_of_cont _ hA) (integrable_of_cont _ (hc.mul hc))
  rw [hs2, moment_one] at hs
  linarith

/-- Cayley-Hamilton for half traces. -/
theorem ht_cayley (x u : S2) : ht (x * u) = 2 * ht x * ht u - ht (x * u⁻¹) := by
  have h1 : ea u⁻¹ = (starRingEnd ℂ) (ea u) := by simp [ea, UGroup.coe_inv, star_apply]
  have h2 : ec u⁻¹ = -ec u := by
    simp [ec, UGroup.coe_inv, star_apply, (su2_entries u).2]
  simp only [ht_eq, ea_mul, h1, h2, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- **Gluing**: two plaquettes that run through the link `u` in opposite directions. -/
theorem glue (a b : S2) : ∫ u, ht (a * u) * ht (u⁻¹ * b) ∂hS = ht (a * b) / 4 := by
  have h := int_chi_shift (cont_chi 1) (fun g u => by simp only [chi_one, ht_conj]) 1 (a * b)
  simp only [chi_one] at h
  have e : ∫ y, 2 * ht y * (2 * ht y) ∂hS = 1 := by
    have : ∀ y : S2, 2 * ht y * (2 * ht y) = 4 * (ht y * ht y) := fun y => by ring
    simp only [this]; rw [integral_const_mul, int_ht_sq]; norm_num
  rw [e] at h
  have k : ∫ u, ht (a * u) * ht (u⁻¹ * b) ∂hS = ∫ y, ht (a * b * y) * ht y ∂hS := by
    rw [← integral_mul_left_eq_self (μ := hS) (fun u => ht (a * u) * ht (u⁻¹ * b)) b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show ht (a * (b * y)) * ht ((b * y)⁻¹ * b) = ht (a * b * y) * ht y
    rw [_root_.mul_inv_rev, inv_mul_cancel_right, ht_inv, ← mul_assoc]
  have k2 : ∫ y, 2 * ht y * (2 * ht (a * b * y)) ∂hS = 4 * ∫ y, ht (a * b * y) * ht y ∂hS := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [k2] at h
  rw [k]; push_cast at h; linarith

/-- The same with both plaquettes in the same direction. The factor is still positive. -/
theorem glue' (a b : S2) : ∫ u, ht (a * u) * ht (b * u) ∂hS = ht (a * b⁻¹) / 4 := by
  rw [← glue a b⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show ht (a * u) * ht (b * u) = ht (a * u) * ht (u⁻¹ * b⁻¹)
  rw [← _root_.mul_inv_rev, ht_inv]

/-- **Crosscap**: one trace that runs through the link `u` twice in the same direction. -/
theorem crosscap (a b : S2) : ∫ u, ht (a * u * (b * u)) ∂hS = -(ht (a * b⁻¹) / 2) := by
  have hc := cont_ht
  have e : ∀ u : S2, ht (a * u * (b * u)) = 2 * (ht (a * u) * ht (b * u)) - ht (a * b⁻¹) := fun u => by
    rw [ht_cayley, _root_.mul_inv_rev, mul_assoc a u, mul_inv_cancel_left]; ring
  simp only [e]
  rw [integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_const _), integral_const_mul, glue']
  simp; ring

/-- The Frobenius-Schur sign: a disc of spin 1/2 whose boundary is glued to a projective plane. -/
theorem projective_plane : ∫ u, chi 1 (u * u) ∂hS = -1 := by
  have h := crosscap 1 1
  simp only [one_mul, inv_one] at h
  have h1 : ht (1 : S2) = 1 := by simp [ht]
  simp only [chi_one]
  rw [integral_const_mul, h, h1]; norm_num

end YangMills.TrackDS

#print axioms YangMills.TrackDS.glue
#print axioms YangMills.TrackDS.projective_plane
