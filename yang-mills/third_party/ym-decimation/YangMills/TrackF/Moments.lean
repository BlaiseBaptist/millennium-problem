import YangMills.TrackF.Groups
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Track F: under Haar measure on SU(2), `|u₀₀|²` is uniform on `[0, 1]`

`integral_poly`: `∫ P(|u₀₀|²) dHaar = ∫₀¹ P` for polynomials `P`. This is the only integral over
SU(2) needed for the character calculus. The moments follow from invariance of the Haar measure
under left multiplication by rotations (to second order in the angle) and by diagonal phases.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackF

/-- SU(2). -/
abbrev S2 := UGroup.su2.carrier
/-- Its Haar probability measure. -/
abbrev hS : Measure S2 := haarG UGroup.su2

def ea (u : S2) : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0
def ec (u : S2) : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0
/-- `|u₀₀|²`. -/
def qA (u : S2) : ℝ := Complex.normSq (ea u)
def qB (u : S2) : ℝ := Complex.normSq (ec u)
def qX (u : S2) : ℝ := (ea u * conj (ec u)).re
def qY (u : S2) : ℝ := (ea u * conj (ec u)).im

theorem cont_ea : Continuous ea := continuous_subtype_val.matrix_elem 0 0
theorem cont_ec : Continuous ec := continuous_subtype_val.matrix_elem 1 0
theorem cont_qA : Continuous qA := Complex.continuous_normSq.comp cont_ea
theorem cont_qB : Continuous qB := Complex.continuous_normSq.comp cont_ec
theorem cont_qX : Continuous qX :=
  Complex.continuous_re.comp (cont_ea.mul (Complex.continuous_conj.comp cont_ec))
theorem cont_qY : Continuous qY :=
  Complex.continuous_im.comp (cont_ea.mul (Complex.continuous_conj.comp cont_ec))

theorem qA_add_qB (u : S2) : qA u + qB u = 1 := by
  have h := (mem_specialUnitaryGroup_iff.1 u.2).2
  obtain ⟨h1, h2⟩ := su2_entries u
  rw [det_fin_two, h1, h2] at h
  have : ((qA u + qB u : ℝ) : ℂ) = 1 := by
    push_cast [qA, qB, ← Complex.mul_conj]
    simp only [ea, ec]
    linear_combination h
  exact_mod_cast this

theorem qX_sq_add (u : S2) : qX u ^ 2 + qY u ^ 2 = qA u * qB u := by
  have h := Complex.normSq_apply (ea u * conj (ec u))
  rw [Complex.normSq_mul, Complex.normSq_conj] at h
  simp only [qX, qY, qA, qB]; linarith

/-- Left multiplication by `[[a, -c̄], [c, ā]]`. -/
theorem ea_mul (g u : S2) : ea (g * u) = ea g * ea u - conj (ec g) * ec u := by
  have := (su2_entries g).2
  simp only [ea, ec, Submonoid.coe_mul, mul_apply, Fin.sum_univ_two, this]; ring

theorem ec_mul (g u : S2) : ec (g * u) = ec g * ea u + conj (ea g) * ec u := by
  have := (su2_entries g).1
  simp only [ea, ec, Submonoid.coe_mul, mul_apply, Fin.sum_univ_two, this]

def rot (t : ℝ) : S2 := ⟨!![(Real.cos t : ℂ), -conj (Real.sin t : ℂ); (Real.sin t : ℂ),
  conj (Real.cos t : ℂ)], su2_mem (by
    rw [Complex.conj_ofReal, Complex.conj_ofReal]
    exact_mod_cast by nlinarith [Real.sin_sq_add_cos_sq t])⟩

theorem qA_rot (t : ℝ) (u : S2) : qA (rot t * u) =
    qA u + Real.sin t * (-2 * Real.cos t * qX u + Real.sin t * (qB u - qA u)) := by
  have e1 : ea (rot t) = Real.cos t := rfl
  have e2 : ec (rot t) = Real.sin t := rfl
  have hc := Real.sin_sq_add_cos_sq t
  unfold qA
  rw [ea_mul, e1, e2, Complex.conj_ofReal]
  simp only [qX, qB, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination ((ea u).re ^ 2 + (ea u).im ^ 2) * hc

theorem phase_ac (s : ℝ) (u : S2) :
    ea (γsu2 s * u) * conj (ec (γsu2 s * u)) = ph (2 * s) * (ea u * conj (ec u)) := by
  have e1 : ea (γsu2 s) = ph s := rfl
  have e2 : ec (γsu2 s) = 0 := rfl
  rw [ea_mul, ec_mul, e1, e2, two_mul, ph_add]
  simp only [map_zero, zero_mul, sub_zero, zero_add, map_mul, Complex.conj_conj]
  ring

theorem qA_phase (s : ℝ) (u : S2) : qA (γsu2 s * u) = qA u := by
  have e1 : ea (γsu2 s) = ph s := rfl
  have e2 : ec (γsu2 s) = 0 := rfl
  have : Complex.normSq (ph s) = 1 := by
    have := Complex.mul_conj (ph s)
    rw [conj_ph, ph_mul_neg] at this
    exact_mod_cast this.symm
  unfold qA
  rw [ea_mul, e1, e2, map_zero, zero_mul, sub_zero, Complex.normSq_mul, this, one_mul]

theorem qX_half (u : S2) : qX (γsu2 (Real.pi / 2) * u) = -qX u := by
  unfold qX
  rw [phase_ac]
  have : ph (2 * (Real.pi / 2)) = -1 := by
    rw [mul_div_cancel₀ _ two_ne_zero]; simp [ph, Complex.exp_pi_mul_I]
  rw [this]; simp

theorem qX_quarter (u : S2) : qX (γsu2 (Real.pi / 4) * u) = -qY u := by
  unfold qX qY
  rw [phase_ac]
  have : ph (2 * (Real.pi / 4)) = Complex.I := by
    apply Complex.ext
    · rw [ph_re, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; simp
    · rw [ph_im, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; simp
  rw [this]; simp

theorem int_AX (k : ℕ) : ∫ u, qA u ^ k * qX u ∂hS = 0 := by
  have h := integral_mul_left_eq_self (μ := hS) (fun u => qA u ^ k * qX u) (γsu2 (Real.pi / 2))
  simp only [qA_phase, qX_half, mul_neg, integral_neg] at h
  linarith

theorem int_AXX (k : ℕ) : 2 * ∫ u, qA u ^ k * qX u ^ 2 ∂hS = ∫ u, qA u ^ (k + 1) * qB u ∂hS := by
  have h := integral_mul_left_eq_self (μ := hS) (fun u => qA u ^ k * qX u ^ 2) (γsu2 (Real.pi / 4))
  simp only [qA_phase, qX_quarter, neg_sq] at h
  have := cont_qA; have := cont_qB; have := cont_qX; have := cont_qY
  have e : ∫ u, (qA u ^ k * qX u ^ 2 + qA u ^ k * qY u ^ 2) ∂hS =
      ∫ u, qA u ^ k * qX u ^ 2 ∂hS + ∫ u, qA u ^ k * qY u ^ 2 ∂hS :=
    integral_add (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))
  rw [h] at e
  rw [two_mul, ← e]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show qA u ^ k * qX u ^ 2 + qA u ^ k * qY u ^ 2 = qA u ^ (k + 1) * qB u
  rw [← mul_add, qX_sq_add]; ring

/-- Second-order Taylor remainder of `(x + h)^p`. -/
def Rp : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | p + 1, x, h => (x + h) * Rp p x h + p * x ^ (p - 1)

theorem Rp_spec (p : ℕ) (x h : ℝ) :
    (x + h) ^ p = x ^ p + p * x ^ (p - 1) * h + h ^ 2 * Rp p x h := by
  induction p with
  | zero => simp [Rp]
  | succ p ih =>
    rw [pow_succ, ih, Rp]
    rcases p with _ | p
    · simp [Rp]
    · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem Rp_zero (p : ℕ) (x : ℝ) : 2 * Rp (p + 2) x 0 = (p + 2) * (p + 1) * x ^ p := by
  induction p with
  | zero => simp [Rp]
  | succ p ih =>
    have : Rp (p + 1 + 2) x 0 = (x + 0) * Rp (p + 2) x 0 + ((p + 2 : ℕ) : ℝ) * x ^ (p + 1) := rfl
    rw [this, mul_add, add_zero, mul_left_comm, ih]
    push_cast; ring

theorem cont_Rp (p : ℕ) : Continuous fun q : ℝ × ℝ => Rp p q.1 q.2 := by
  induction p with
  | zero => exact continuous_const
  | succ p ih =>
    simp only [Rp]
    exact ((continuous_fst.add continuous_snd).mul ih).add (by fun_prop)

theorem moment_step (p : ℕ) :
    ((p : ℝ) + 3) * ∫ u, qA u ^ (p + 2) ∂hS = (p + 2) * ∫ u, qA u ^ (p + 1) ∂hS := by
  have cA := cont_qA; have cB := cont_qB; have cX := cont_qX
  set H : ℝ → S2 → ℝ := fun t u => -2 * Real.cos t * qX u + Real.sin t * (qB u - qA u) with hH
  set F : ℝ → S2 → ℝ := fun t u => ((p + 2 : ℕ) : ℝ) * qA u ^ (p + 1) * (qB u - qA u) +
    H t u ^ 2 * Rp (p + 2) (qA u) (Real.sin t * H t u) with hF
  have cH : Continuous fun q : ℝ × S2 => H q.1 q.2 := by
    simp only [hH]; fun_prop
  have cF : Continuous fun q : ℝ × S2 => F q.1 q.2 := by
    have c1 : Continuous fun q : ℝ × S2 =>
        ((p + 2 : ℕ) : ℝ) * qA q.2 ^ (p + 1) * (qB q.2 - qA q.2) := by fun_prop
    have c2 : Continuous fun q : ℝ × S2 => (qA q.2, Real.sin q.1 * H q.1 q.2) :=
      (cA.comp continuous_snd).prodMk ((Real.continuous_sin.comp continuous_fst).mul cH)
    have c3 : Continuous fun q : ℝ × S2 => Rp (p + 2) (qA q.2) (Real.sin q.1 * H q.1 q.2) :=
      (cont_Rp (p + 2)).comp c2
    exact c1.add ((cH.pow 2).mul c3)
  have cFt : ∀ t, Continuous (F t) := fun t => by
    have h : Continuous fun u : S2 => (t, u) := continuous_const.prodMk continuous_id
    exact cF.comp h
  have hz : ∀ t, Real.sin t ≠ 0 → ∫ u, F t u ∂hS = 0 := by
    intro t ht
    have h := integral_mul_left_eq_self (μ := hS) (fun u => qA u ^ (p + 2)) (rot t)
    have e : ∀ u, qA (rot t * u) ^ (p + 2) = qA u ^ (p + 2) + Real.sin t ^ 2 * F t u
        + (-2 * (p + 2 : ℕ) * Real.sin t * Real.cos t) * (qA u ^ (p + 1) * qX u) := by
      intro u
      rw [qA_rot, Rp_spec]
      simp only [hF, hH, show p + 2 - 1 = p + 1 from rfl]
      ring
    simp only [e] at h
    have i1 : Integrable (fun u => qA u ^ (p + 2)) hS := integrable_of_cont hS (cA.pow (p + 2))
    have i2 : Integrable (fun u => Real.sin t ^ 2 * F t u) hS :=
      integrable_of_cont hS (continuous_const.mul (cFt t))
    have i3 : Integrable (fun u => (-2 * (p + 2 : ℕ) * Real.sin t * Real.cos t) *
        (qA u ^ (p + 1) * qX u)) hS :=
      integrable_of_cont hS (continuous_const.mul ((cA.pow (p + 1)).mul cX))
    have e1 := integral_add (i1.add i2) i3
    have e2 := integral_add i1 i2
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul, integral_const_mul, int_AX, mul_zero, add_zero] at h
    have : Real.sin t ^ 2 * ∫ u, F t u ∂hS = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ht)
  have cJ : Continuous fun t => ∫ u, F t u ∂hS := by
    have := continuous_parametric_integral_of_continuous (μ := hS) (f := F) cF
      (isCompact_univ (X := S2))
    simpa using this
  have h0 : ∫ u, F 0 u ∂hS = 0 := by
    have t1 : Tendsto (fun t => ∫ u, F t u ∂hS) (𝓝[>] 0) (𝓝 (∫ u, F 0 u ∂hS)) :=
      (cJ.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    exact (hz t (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne').symm
  have e : ∀ u, F 0 u = ((p + 2 : ℕ) : ℝ) * (qA u ^ (p + 1) * qB u) -
      ((p + 2 : ℕ) : ℝ) * qA u ^ (p + 2) +
      (p + 2) * (p + 1) * (2 * (qA u ^ p * qX u ^ 2)) := by
    intro u
    simp only [hF, hH, Real.sin_zero, Real.cos_zero, zero_mul, add_zero]
    linear_combination (2 * qX u ^ 2) * Rp_zero p (qA u)
  simp only [e] at h0
  have i1 : Integrable (fun u => ((p + 2 : ℕ) : ℝ) * (qA u ^ (p + 1) * qB u)) hS :=
    integrable_of_cont _ (by fun_prop)
  have i2 : Integrable (fun u => ((p + 2 : ℕ) : ℝ) * qA u ^ (p + 2)) hS :=
    integrable_of_cont _ (by fun_prop)
  have i3 : Integrable (fun u => ((p : ℝ) + 2) * (p + 1) * (2 * (qA u ^ p * qX u ^ 2))) hS :=
    integrable_of_cont _ (by fun_prop)
  have e1 := integral_add (i1.sub i2) i3
  have e2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    int_AXX] at h0
  have e4 : ∫ u, qA u ^ (p + 1) * qB u ∂hS =
      ∫ u, qA u ^ (p + 1) ∂hS - ∫ u, qA u ^ (p + 2) ∂hS := by
    rw [← integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show qA u ^ (p + 1) * qB u = qA u ^ (p + 1) - qA u ^ (p + 2)
    rw [show qB u = 1 - qA u by linarith [qA_add_qB u]]; ring
  rw [e4] at h0
  push_cast at h0
  have hp : ((p : ℝ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  linear_combination -h0

theorem moment_one : ∫ u, qA u ∂hS = 1 / 2 := by
  have h := integral_mul_left_eq_self (μ := hS) qA (rot (Real.pi / 2))
  have e : ∀ u, qA (rot (Real.pi / 2) * u) = 1 - qA u := fun u => by
    rw [qA_rot, Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith [qA_add_qB u]
  simp only [e] at h
  rw [integral_sub (integrable_const _) (integrable_of_cont _ cont_qA)] at h
  simp at h; linarith

/-- **Moments**: `∫ |u₀₀|^{2p} = 1/(p+1)`. -/
theorem moment (p : ℕ) : ∫ u, qA u ^ p ∂hS = 1 / (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rcases p with _ | p
    · simpa using moment_one.trans (by norm_num)
    · have h := moment_step p
      rw [ih] at h
      have h3 : (p : ℝ) + 3 ≠ 0 := by positivity
      apply mul_left_cancel₀ h3
      rw [h]; push_cast; field_simp; ring

/-- **`|u₀₀|²` is uniform on `[0, 1]`**, tested on polynomials. -/
theorem integral_poly (P : Polynomial ℝ) :
    ∫ u, P.eval (qA u) ∂hS = ∫ x in (0 : ℝ)..1, P.eval x := by
  have cA := cont_qA
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add]
    have e : ∫ u, (P.eval (qA u) + Q.eval (qA u)) ∂hS =
        ∫ u, P.eval (qA u) ∂hS + ∫ u, Q.eval (qA u) ∂hS :=
      integral_add (integrable_of_cont _ (P.continuous.comp cA))
        (integrable_of_cont _ (Q.continuous.comp cA))
    rw [e, hP, hQ,
      intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _)
        (Q.continuous.intervalIntegrable _ _)]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, moment, intervalIntegral.integral_const_mul, integral_pow]
    simp

end YangMills.TrackF

#print axioms YangMills.TrackF.integral_poly
