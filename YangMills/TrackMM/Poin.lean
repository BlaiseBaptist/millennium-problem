import YangMills.TrackCA.Smooth
import YangMills.TrackBK.Marg

/-!
# Track MM (1): the variance of a Lipschitz function on SU(2)

`var_unif`: a function on SU(2) with chordal Lipschitz constant `a` has variance at most `5π²/96 · a²`
under Haar measure (`5π²/96 < 0.5141`). Track BK used the constant 1.

Proof. `2 Var f = ∫∫ (f(sg) - f(s))²`. Join `s` to `sg` by the path `s (cos τ + sin τ v)`, where
`g = cos α + sin α v`. By Cauchy-Schwarz and right invariance the inner integral over `s` is at most
`α² ∫ (Df_s(s v))²`. Averaging `g` over 12 conjugations replaces `(Df_s(s v))²` by `|Df_s|²/3`, and
`∫ α² ≤ 5π²/16`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B Set
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackCA TrackSD

/-- An imaginary quaternion. -/
def im3 (x y z : ℝ) : ℍ[ℝ] := ⟨0, x, y, z⟩

theorem norm_im3 {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖im3 x y z‖ = 1 := by
  have : ‖im3 x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp [im3]; linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The path `cos τ + sin τ v`. -/
def pth (v : ℍ[ℝ]) (τ : ℝ) : ℍ[ℝ] := (Real.cos τ) • (1 : ℍ[ℝ]) + (Real.sin τ) • v

theorem norm_pth {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (τ : ℝ) : ‖pth (im3 x y z) τ‖ = 1 := by
  have : ‖pth (im3 x y z) τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp [im3, pth]
    have := Real.sin_sq_add_cos_sq τ
    linear_combination this + Real.sin τ ^ 2 * h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem im3_sq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : im3 x y z * im3 x y z = -1 := by
  ext <;> simp [im3] <;> linarith

theorem pth_deriv {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (τ : ℝ) :
    HasDerivAt (pth (im3 x y z)) (pth (im3 x y z) τ * im3 x y z) τ := by
  have h1 := ((Real.hasDerivAt_cos τ).smul_const (1 : ℍ[ℝ])).add
    ((Real.hasDerivAt_sin τ).smul_const (im3 x y z))
  refine h1.congr_deriv ?_
  unfold pth
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, im3_sq h, one_mul, smul_neg, neg_smul]; abel

theorem continuous_pth (v : ℍ[ℝ]) : Continuous (pth v) := by unfold pth; fun_prop

/-- Haar measure is invariant on the right, for functions of the quaternion. -/
theorem int_right {G : ℍ[ℝ] → ℝ} {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    ∫ s, G (qt s * p) ∂sig = ∫ s, G (qt s) ∂sig := by
  obtain ⟨P, rfl⟩ := exists_qt hp
  have := integral_mul_right_eq_self (μ := sig) (fun g => G (qt g)) P
  rw [← this]; congr 1; funext s; rw [qt_mul]

/-- Cauchy-Schwarz on an interval. -/
theorem sq_int_le {ψ : ℝ → ℝ} (hψ : Continuous ψ) {α : ℝ} (hα : 0 ≤ α) :
    (∫ τ in (0:ℝ)..α, ψ τ) ^ 2 ≤ α * ∫ τ in (0:ℝ)..α, ψ τ ^ 2 := by
  rcases hα.eq_or_lt with rfl | h0
  · simp
  set m := ∫ τ in (0:ℝ)..α, ψ τ with hm
  have h1 : 0 ≤ ∫ τ in (0:ℝ)..α, (ψ τ - m / α) ^ 2 :=
    intervalIntegral.integral_nonneg hα fun _ _ => sq_nonneg _
  have e : ∫ τ in (0:ℝ)..α, (ψ τ - m / α) ^ 2
      = (∫ τ in (0:ℝ)..α, ψ τ ^ 2) - m ^ 2 / α := by
    have : (fun τ => (ψ τ - m / α) ^ 2) = fun τ => (ψ τ ^ 2 - 2 * (m / α) * ψ τ) + (m / α) ^ 2 := by
      funext τ; ring
    rw [this, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm, smul_eq_mul]
    field_simp; ring
  rw [e] at h1
  have : m ^ 2 / α ≤ ∫ τ in (0:ℝ)..α, ψ τ ^ 2 := by linarith
  rwa [div_le_iff₀ h0, mul_comm] at this

/-- A quaternion of norm 1 in the form `cos α + sin α v`. -/
theorem polar {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
    q = pth (im3 x y z) (Real.arccos q.re) := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', normSq_eq_norm_mul_self, hq, one_mul]
  have h1 : -1 ≤ q.re := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h2 : q.re ≤ 1 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hc := Real.cos_arccos h1 h2
  have hs := Real.sin_sq_add_cos_sq (Real.arccos q.re)
  rw [hc] at hs
  set S := Real.sin (Real.arccos q.re) with hS
  by_cases h0 : S = 0
  · rw [h0] at hs
    have a1 : q.imI = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have a2 : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have a3 : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    refine ⟨1, 0, 0, by norm_num, ?_⟩
    unfold pth; rw [hc, ← hS, h0]
    ext <;> simp [a1, a2, a3]
  · refine ⟨q.imI / S, q.imJ / S, q.imK / S, ?_, ?_⟩
    · field_simp; linarith
    · unfold pth; rw [hc, ← hS]
      ext <;> simp [im3] <;> field_simp

/-- Conjugation. -/
theorem int_conj {G : ℍ[ℝ] → ℝ} {h : ℍ[ℝ]} (hh : ‖h‖ = 1) :
    ∫ g, G (h * qt g * star h) ∂sig = ∫ g, G (qt g) ∂sig := by
  have hs : ‖star h‖ = 1 := by rwa [norm_star]
  have := int_right (G := fun u => G (h * u)) hs
  simp only [← mul_assoc] at this
  rw [this]; exact integral_left G hh

theorem conj_pth (h v : ℍ[ℝ]) (hh : ‖h‖ = 1) (α : ℝ) :
    h * pth v α * star h = pth (h * v * star h) α := by
  have : h * star h = 1 := by
    rw [Quaternion.self_mul_star, normSq_eq_norm_mul_self, hh]; simp
  unfold pth
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, this]

/-- `(1 + i + j + k)/2` and its powers permute the axes. -/
def om : ℍ[ℝ] := ⟨1/2, 1/2, 1/2, 1/2⟩

theorem norm_om : ‖om‖ = 1 := by
  have : ‖om‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; norm_num [om]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem conj_i (x y z : ℝ) : im3 1 0 0 * im3 x y z * star (im3 1 0 0) = im3 x (-y) (-z) := by
  ext <;> simp [im3]
theorem conj_j (x y z : ℝ) : im3 0 1 0 * im3 x y z * star (im3 0 1 0) = im3 (-x) y (-z) := by
  ext <;> simp [im3]
theorem conj_k (x y z : ℝ) : im3 0 0 1 * im3 x y z * star (im3 0 0 1) = im3 (-x) (-y) z := by
  ext <;> simp [im3]
theorem conj_om (x y z : ℝ) : om * im3 x y z * star om = im3 z x y := by
  ext <;> simp [im3, om] <;> ring

/-- The mean of the square of the angle. -/
theorem angle_sq : ∫ g : S2, (Real.arccos (qt g).re) ^ 2 ∂sig ≤ 5 * Real.pi ^ 2 / 16 := by
  have cq := continuous_qt
  have cr : Continuous fun g : S2 => (qt g).re := continuous_re.comp cq
  have ca := Real.continuous_arccos
  have e := integral_left (fun u => (Real.arccos u.re) ^ 2) (q := -1) (by simp)
  simp only [neg_mul, one_mul, re_neg, Real.arccos_neg] at e
  have h2 : ∀ g : S2, (Real.arccos (qt g).re) ^ 2 + (Real.pi - Real.arccos (qt g).re) ^ 2
      ≤ Real.pi ^ 2 / 2 + Real.pi ^ 2 / 2 * ⟪(1 : ℍ[ℝ]), qt g⟫_ℝ ^ 2 := by
    intro g
    set c := (qt g).re with hc
    have hin : ⟪(1 : ℍ[ℝ]), qt g⟫_ℝ = c := by rw [real_inner_comm, inner_one_left]
    have hb := abs_inner_qt_le 1 g
    rw [hin, norm_one, abs_le] at hb
    rw [hin, Real.arccos]
    set a := Real.arcsin c with ha
    have hs : Real.sin a = c := Real.sin_arcsin hb.1 hb.2
    have key : a ^ 2 ≤ Real.pi ^ 2 / 4 * c ^ 2 := by
      have hp := Real.pi_pos
      have h1 : |a| ≤ Real.pi / 2 := abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin c, Real.arcsin_le_pi_div_two c⟩
      have h2 := Real.mul_le_sin (abs_nonneg a) h1
      have h3 : Real.sin |a| ^ 2 = c ^ 2 := by
        rcases abs_choice a with h | h <;> rw [h]
        · rw [hs]
        · rw [Real.sin_neg, hs, neg_sq]
      have h4 : |a| ≤ Real.pi / 2 * Real.sin |a| := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi / 2)
        refine le_trans (le_of_eq ?_) this
        field_simp
      have h5 := pow_le_pow_left₀ (abs_nonneg a) h4 2
      rw [sq_abs, mul_pow, h3] at h5
      linarith
    nlinarith
  have h3 := integral_mono (intg (by fun_prop)) (intg (by fun_prop)) h2
  have m2 : ∫ g, ⟪(1 : ℍ[ℝ]), qt g⟫_ℝ ^ 2 ∂sig = 1 / 4 := by
    have := mom_02 (e := (0 : ℍ[ℝ])) (a := 1)
    simpa [mom] using this
  rw [integral_add (intg (by fun_prop)) (intg (by fun_prop)), e,
    integral_add (integrable_const _) (intg (by fun_prop)), integral_const_mul, m2] at h3
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h3
  linarith

theorem iadd {f g : S2 → ℝ} (cf : Continuous f) (cg : Continuous g) :
    ∫ s, f s ∂sig + ∫ s, g s ∂sig = ∫ s, (f s + g s) ∂sig := (integral_add (intg cf) (intg cg)).symm

set_option linter.unusedSectionVars false

section smooth

variable {F : ℍ[ℝ] → ℝ} (hF : ContDiff ℝ 1 F) (hb : ∀ x, ‖fderiv ℝ F x‖ ≤ 1)
include hF hb

/-- **One translation.** -/
theorem trans_le {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) {α : ℝ} (hα : 0 ≤ α) :
    ∫ s, (F (qt s * pth (im3 x y z) α) - F (qt s)) ^ 2 ∂sig
      ≤ α ^ 2 * ∫ s, (fderiv ℝ F (qt s) (qt s * im3 x y z)) ^ 2 ∂sig := by
  have cq := continuous_qt
  set v := im3 x y z with hv
  have cp := continuous_pth v
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have nv : ‖v‖ = 1 := norm_im3 h
  let ψ : S2 → ℝ → ℝ := fun s τ => fderiv ℝ F (qt s * pth v τ) (qt s * pth v τ * v)
  have cψ2 : Continuous fun p : S2 × ℝ => ψ p.1 p.2 := by
    have h1 : Continuous fun p : S2 × ℝ => qt p.1 * pth v p.2 :=
      (cq.comp continuous_fst).mul (cp.comp continuous_snd)
    exact (hD.comp h1).clm_apply (h1.mul continuous_const)
  have cψ : ∀ s, Continuous (ψ s) := fun s => cψ2.comp (Continuous.prodMk_right s)
  have bψ : ∀ s τ, |ψ s τ| ≤ 1 := by
    intro s τ
    have h1 := (fderiv ℝ F (qt s * pth v τ)).le_opNorm (qt s * pth v τ * v)
    rw [norm_mul, norm_mul, norm_qt, norm_pth h, nv, one_mul, mul_one, mul_one] at h1
    exact h1.trans (hb _)
  have dφ : ∀ s τ, HasDerivAt (fun τ => F (qt s * pth v τ)) (ψ s τ) τ := by
    intro s τ
    have h1 := (pth_deriv h τ).const_mul (qt s)
    have h2 := ((hF.differentiable one_ne_zero) (qt s * pth v τ)).hasFDerivAt.comp_hasDerivAt τ h1
    show HasDerivAt _ (fderiv ℝ F (qt s * pth v τ) (qt s * pth v τ * v)) τ
    rw [mul_assoc (qt s) (pth v τ) v]; exact h2
  have p0 : pth v 0 = 1 := by simp [pth]
  have ftc : ∀ s, F (qt s * pth v α) - F (qt s) = ∫ τ in (0:ℝ)..α, ψ s τ := by
    intro s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => dφ s τ)
      ((cψ s).intervalIntegrable _ _), p0, mul_one]
  have cs : ∀ s, (F (qt s * pth v α) - F (qt s)) ^ 2 ≤ α * ∫ τ in (0:ℝ)..α, ψ s τ ^ 2 := fun s => by
    rw [ftc]; exact sq_int_le (cψ s) hα
  have cF := hF.continuous
  have cR : Continuous fun s => α * ∫ τ in (0:ℝ)..α, ψ s τ ^ 2 :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s τ => ψ s τ ^ 2)
      (show Continuous fun p : S2 × ℝ => ψ p.1 p.2 ^ 2 from cψ2.pow 2) 0 α)
  refine (integral_mono (intg (by fun_prop)) (intg cR) cs).trans (le_of_eq ?_)
  rw [integral_const_mul]
  simp only [intervalIntegral.integral_of_le hα]
  rw [integral_integral_swap]
  · have : ∀ τ, ∫ s, ψ s τ ^ 2 ∂sig = ∫ s, (fderiv ℝ F (qt s) (qt s * v)) ^ 2 ∂sig := fun τ =>
      int_right (G := fun u => (fderiv ℝ F u (u * v)) ^ 2) (norm_pth h τ)
    simp only [this]
    rw [setIntegral_const]
    simp [hα]; ring
  · refine Integrable.of_bound (C := 1) (cψ2.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (bψ _ _)

/-- The three derivatives at a point. -/
theorem grad3 (s : S2) : (fderiv ℝ F (qt s) (qt s * im3 1 0 0)) ^ 2 + (fderiv ℝ F (qt s) (qt s * im3 0 1 0)) ^ 2
    + (fderiv ℝ F (qt s) (qt s * im3 0 0 1)) ^ 2 ≤ 1 := by
  set D := fderiv ℝ F (qt s)
  set a := D (qt s * im3 1 0 0)
  set b := D (qt s * im3 0 1 0)
  set c := D (qt s * im3 0 0 1)
  have e : D (qt s * im3 a b c) = a ^ 2 + b ^ 2 + c ^ 2 := by
    have : qt s * im3 a b c = a • (qt s * im3 1 0 0) + b • (qt s * im3 0 1 0) + c • (qt s * im3 0 0 1) := by
      rw [← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, ← mul_add]
      congr 1; ext <;> simp [im3]
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    change a * a + b * b + c * c = _; ring
  have n : ‖im3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp [im3]; ring
  have h1 := (le_abs_self _).trans (D.le_opNorm (qt s * im3 a b c))
  rw [norm_mul, norm_qt, one_mul, e, ← n] at h1
  have h2 := hb (qt s)
  have h3 := norm_nonneg (im3 a b c)
  rw [← n]
  have h4 : ‖im3 a b c‖ ^ 2 ≤ 1 * ‖im3 a b c‖ := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
  nlinarith

theorem dir_eq (s : S2) (x y z : ℝ) : fderiv ℝ F (qt s) (qt s * im3 x y z)
    = x * fderiv ℝ F (qt s) (qt s * im3 1 0 0) + y * fderiv ℝ F (qt s) (qt s * im3 0 1 0)
      + z * fderiv ℝ F (qt s) (qt s * im3 0 0 1) := by
  have : qt s * im3 x y z = x • (qt s * im3 1 0 0) + y • (qt s * im3 0 1 0) + z • (qt s * im3 0 0 1) := by
    rw [← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, ← mul_add]
    congr 1; ext <;> simp [im3]
  rw [this, map_add, map_add, map_smul, map_smul, map_smul]; rfl

/-- The mean square of a right translation. -/
def Phi (F : ℍ[ℝ] → ℝ) (p : ℍ[ℝ]) : ℝ := ∫ s, (F (qt s * p) - F (qt s)) ^ 2 ∂sig

/-- **Twelve conjugate translations together.** -/
theorem twelve {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) {α : ℝ} (hα : 0 ≤ α) :
    (Phi F (pth (im3 x y z) α) + Phi F (pth (im3 x (-y) (-z)) α) + Phi F (pth (im3 (-x) y (-z)) α)
      + Phi F (pth (im3 (-x) (-y) z) α))
    + (Phi F (pth (im3 z x y) α) + Phi F (pth (im3 z (-x) (-y)) α) + Phi F (pth (im3 (-z) x (-y)) α)
      + Phi F (pth (im3 (-z) (-x) y) α))
    + (Phi F (pth (im3 y z x) α) + Phi F (pth (im3 y (-z) (-x)) α) + Phi F (pth (im3 (-y) z (-x)) α)
      + Phi F (pth (im3 (-y) (-z) x) α)) ≤ 4 * α ^ 2 := by
  have cq := continuous_qt
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have cc : ∀ w : ℍ[ℝ], Continuous fun s : S2 => fderiv ℝ F (qt s) (qt s * w) := fun w =>
    (hD.comp cq).clm_apply (cq.mul continuous_const)
  have T : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → Phi F (pth (im3 x y z) α)
      ≤ ∫ s, α ^ 2 * (fderiv ℝ F (qt s) (qt s * im3 x y z)) ^ 2 ∂sig := fun x y z h => by
    rw [integral_const_mul]; exact trans_le hF hb h hα
  have four : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      Phi F (pth (im3 x y z) α) + Phi F (pth (im3 x (-y) (-z)) α) + Phi F (pth (im3 (-x) y (-z)) α)
        + Phi F (pth (im3 (-x) (-y) z) α)
      ≤ ∫ s, 4 * α ^ 2 * (x ^ 2 * (fderiv ℝ F (qt s) (qt s * im3 1 0 0)) ^ 2
          + y ^ 2 * (fderiv ℝ F (qt s) (qt s * im3 0 1 0)) ^ 2
          + z ^ 2 * (fderiv ℝ F (qt s) (qt s * im3 0 0 1)) ^ 2) ∂sig := by
    intro x y z h
    have h1 := add_le_add (add_le_add (add_le_add (T x y z h) (T x (-y) (-z) (by linarith)))
      (T (-x) y (-z) (by linarith))) (T (-x) (-y) z (by linarith))
    refine h1.trans (le_of_eq ?_)
    have c1 := cc (im3 x y z); have c2 := cc (im3 x (-y) (-z)); have c3 := cc (im3 (-x) y (-z))
    have c4 := cc (im3 (-x) (-y) z)
    rw [iadd (by fun_prop) (by fun_prop), iadd (by fun_prop) (by fun_prop), iadd (by fun_prop) (by fun_prop)]
    congr 1; funext s
    rw [dir_eq hF hb s x y z, dir_eq hF hb s x (-y) (-z), dir_eq hF hb s (-x) y (-z), dir_eq hF hb s (-x) (-y) z]
    ring
  have c1 := cc (im3 1 0 0); have c2 := cc (im3 0 1 0); have c3 := cc (im3 0 0 1)
  refine (add_le_add (add_le_add (four x y z h) (four z x y (by linarith))) (four y z x (by linarith))).trans ?_
  rw [iadd (by fun_prop) (by fun_prop), iadd (by fun_prop) (by fun_prop)]
  have : (4 * α ^ 2 : ℝ) = ∫ _s : S2, 4 * α ^ 2 ∂sig := by simp
  refine le_trans ?_ this.ge
  refine integral_mono (intg (by fun_prop)) (integrable_const _) fun s => ?_
  have g := grad3 hF hb s
  beta_reduce
  set a := (fderiv ℝ F (qt s) (qt s * im3 1 0 0)) ^ 2
  set b := (fderiv ℝ F (qt s) (qt s * im3 0 1 0)) ^ 2
  set c := (fderiv ℝ F (qt s) (qt s * im3 0 0 1)) ^ 2
  have e : 4 * α ^ 2 * (x ^ 2 * a + y ^ 2 * b + z ^ 2 * c) + 4 * α ^ 2 * (z ^ 2 * a + x ^ 2 * b + y ^ 2 * c)
      + 4 * α ^ 2 * (y ^ 2 * a + z ^ 2 * b + x ^ 2 * c) = 4 * α ^ 2 * (a + b + c) := by
    linear_combination 4 * α ^ 2 * (a + b + c) * h
  rw [e]
  have : 0 ≤ 4 * α ^ 2 := by positivity
  nlinarith

theorem continuous_Phi : Continuous (Phi F) := by
  have cq := continuous_qt
  have cF := hF.continuous
  have : Continuous fun p : ℍ[ℝ] × S2 => (F (qt p.2 * p.1) - F (qt p.2)) ^ 2 := by
    have : Continuous fun p : ℍ[ℝ] × S2 => qt p.2 := cq.comp continuous_snd
    fun_prop
  exact TrackBK.continuous_sigint (f := fun p s => (F (qt s * p) - F (qt s)) ^ 2) this

/-- **The mean over all translations.** -/
theorem mean_Phi : ∫ g, Phi F (qt g) ∂sig ≤ 5 * Real.pi ^ 2 / 48 := by
  have cq := continuous_qt
  have cP := continuous_Phi hF hb
  have cr : Continuous fun g : S2 => (qt g).re := continuous_re.comp cq
  have ca := Real.continuous_arccos
  have ni : ‖im3 1 0 0‖ = 1 := norm_im3 (by norm_num)
  have nj : ‖im3 0 1 0‖ = 1 := norm_im3 (by norm_num)
  have nk : ‖im3 0 0 1‖ = 1 := norm_im3 (by norm_num)
  have no2 : ‖om * om‖ = 1 := by rw [norm_mul, norm_om, one_mul]
  set J := ∫ g, Phi F (qt g) ∂sig with hJ
  have cj : ∀ {h : ℍ[ℝ]}, ‖h‖ = 1 → ∫ g, Phi F (h * qt g * star h) ∂sig = J := fun hh => int_conj hh
  have mm : ∀ {h h' : ℍ[ℝ]}, ‖h‖ = 1 → ‖h'‖ = 1 → ‖h * h'‖ = 1 := fun h h' => by rw [norm_mul, h, h', one_mul]
  have key : ∀ g : S2, (Phi F (qt g) + Phi F (im3 1 0 0 * qt g * star (im3 1 0 0))
        + Phi F (im3 0 1 0 * qt g * star (im3 0 1 0)) + Phi F (im3 0 0 1 * qt g * star (im3 0 0 1)))
      + (Phi F (om * qt g * star om) + Phi F (im3 0 1 0 * om * qt g * star (im3 0 1 0 * om))
        + Phi F (im3 0 0 1 * om * qt g * star (im3 0 0 1 * om))
        + Phi F (im3 1 0 0 * om * qt g * star (im3 1 0 0 * om)))
      + (Phi F (om * om * qt g * star (om * om))
        + Phi F (im3 0 0 1 * (om * om) * qt g * star (im3 0 0 1 * (om * om)))
        + Phi F (im3 1 0 0 * (om * om) * qt g * star (im3 1 0 0 * (om * om)))
        + Phi F (im3 0 1 0 * (om * om) * qt g * star (im3 0 1 0 * (om * om))))
      ≤ 4 * Real.arccos (qt g).re ^ 2 := by
    intro g
    obtain ⟨x, y, z, hn, e⟩ := polar (norm_qt g)
    have t := twelve hF hb hn (Real.arccos_nonneg (qt g).re)
    set α := Real.arccos (qt g).re with hα
    have o1 : ∀ x y z, om * im3 x y z * star om = im3 z x y := conj_om
    have as : ∀ p r u : ℍ[ℝ], p * r * u * star (p * r) = p * (r * u * star r) * star p := by
      intro p r u; rw [star_mul]; simp only [mul_assoc]
    have c : ∀ h : ℍ[ℝ], ‖h‖ = 1 → h * qt g * star h = pth (h * im3 x y z * star h) α := fun h hh => by
      rw [e]; exact conj_pth h _ hh α
    rw [c _ ni, c _ nj, c _ nk, c _ (norm_om), c _ (mm nj (norm_om)), c _ (mm nk (norm_om)),
      c _ (mm ni (norm_om)), c _ no2, c _ (mm nk no2), c _ (mm ni no2), c _ (mm nj no2)]
    simp only [as, o1, conj_i, conj_j, conj_k]
    rw [show Phi F (qt g) = Phi F (pth (im3 x y z) α) by rw [← e]]
    linarith
  have h12 := integral_mono (intg (by fun_prop)) (intg (by fun_prop)) key
  rw [← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop),
    ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop),
    ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop),
    ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), integral_const_mul,
    cj ni, cj nj, cj nk, cj (norm_om), cj (mm nj (norm_om)), cj (mm nk (norm_om)),
    cj (mm ni (norm_om)), cj no2, cj (mm nk no2), cj (mm ni no2), cj (mm nj no2)] at h12
  have := angle_sq
  linarith

end smooth

/-- `∫∫ (f(sg) - f(s))²` is twice the variance. -/
theorem two_var {f : S2 → ℝ} (cf : Continuous f) :
    ∫ g, ∫ s, (f (s * g) - f s) ^ 2 ∂sig ∂sig = 2 * ∫ s, (f s - ∫ t, f t ∂sig) ^ 2 ∂sig := by
  set m := ∫ t, f t ∂sig with hm
  have c2 : Continuous fun p : S2 × S2 => (f (p.2 * p.1) - f p.2) ^ 2 := by fun_prop
  rw [integral_integral_swap]
  · have : ∀ s, ∫ g, (f (s * g) - f s) ^ 2 ∂sig = (∫ g, f g ^ 2 ∂sig) - 2 * f s * m + f s ^ 2 := by
      intro s
      rw [integral_mul_left_eq_self (μ := sig) (fun g => (f g - f s) ^ 2) s]
      have : (fun g => (f g - f s) ^ 2) = fun g => (f g ^ 2 + -(2 * f s) * f g) + f s ^ 2 := by
        funext g; ring
      rw [this, ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), integral_const_mul, ← hm]
      simp; ring
    simp only [this]
    have e2 : (fun s => (f s - m) ^ 2) = fun g => (f g ^ 2 + -(2 * m) * f g) + m ^ 2 := by
      funext g; ring
    have e1 : (fun s => (∫ g, f g ^ 2 ∂sig) - 2 * f s * m + f s ^ 2)
        = fun s => ((∫ g, f g ^ 2 ∂sig) + -(2 * m) * f s) + f s ^ 2 := by funext s; ring
    rw [e1, e2, ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop),
      ← iadd (by fun_prop) (by fun_prop), ← iadd (by fun_prop) (by fun_prop), integral_const_mul, ← hm]
    simp; ring
  · obtain ⟨C, hC⟩ := (isCompact_univ.image c2).isBounded.exists_norm_le
    exact Integrable.of_bound c2.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

/-- For chordal Lipschitz constant 1. -/
theorem var_one {f : S2 → ℝ} (hf : Lip1 f) :
    ∫ s, (f s - ∫ t, f t ∂sig) ^ 2 ∂sig ≤ 5 * Real.pi ^ 2 / 96 := by
  have cq := continuous_qt
  have cf := hf.continuous
  suffices h : ∫ g, ∫ s, (f (s * g) - f s) ^ 2 ∂sig ∂sig ≤ 5 * Real.pi ^ 2 / 48 by
    rw [two_var cf] at h; linarith
  obtain ⟨G, hG, eG⟩ := exists_ext hf
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min 1 (δ / 12) with hε
  have ε0 : 0 < ε := lt_min one_pos (by positivity)
  have ε1 : ε ≤ 1 := min_le_left _ _
  have ε2 : ε ≤ δ / 12 := min_le_right _ _
  obtain ⟨F, hF, hb, hc⟩ := exists_smooth hG ε0
  have cF := hF.continuous
  have pt : ∀ g s : S2, (f (s * g) - f s) ^ 2 ≤ (F (qt s * qt g) - F (qt s)) ^ 2 + δ := by
    intro g s
    have h1 := hc (qt s * qt g)
    have h2 := hc (qt s)
    rw [← qt_mul, eG] at h1
    rw [eG] at h2
    rw [← qt_mul]
    have h3 := (hf (s * g) s).trans (dq_le_two _ _)
    rw [abs_le] at h1 h2 h3
    set A := F (qt (s * g)) - F (qt s)
    set B := f (s * g) - f s
    have h4 : |B - A| ≤ 2 * ε := by rw [abs_le]; constructor <;> simp only [A, B] <;> linarith
    have h5 : |B + A| ≤ 4 + 2 * ε := by rw [abs_le]; constructor <;> simp only [A, B] <;> linarith
    have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h6
    have h7 := (le_abs_self _).trans h6
    nlinarith
  have cP := continuous_Phi hF hb
  have c1 : Continuous fun g => ∫ s, (f (s * g) - f s) ^ 2 ∂sig :=
    TrackBK.continuous_sigint (f := fun g s => (f (s * g) - f s) ^ 2) (by
      show Continuous fun p : S2 × S2 => (f (p.2 * p.1) - f p.2) ^ 2; fun_prop)
  have h1 : ∀ g, ∫ s, (f (s * g) - f s) ^ 2 ∂sig ≤ Phi F (qt g) + δ := by
    intro g
    refine (integral_mono (intg (by fun_prop)) (intg (by fun_prop)) (pt g)).trans (le_of_eq ?_)
    rw [← iadd (by fun_prop) (by fun_prop)]; simp [Phi]
  refine (integral_mono (intg c1) (intg (by fun_prop)) h1).trans ?_
  rw [← iadd (by fun_prop) (by fun_prop)]
  have := mean_Phi hF hb
  simp; linarith

/-- **The variance of a Lipschitz function on SU(2).** -/
theorem var_unif {f : S2 → ℝ} {a : ℝ} (ha : 0 ≤ a) (cf : Continuous f)
    (hf : ∀ s t, |f s - f t| ≤ a * dq s t) :
    ∫ s, (f s - ∫ t, f t ∂sig) ^ 2 ∂sig ≤ 5 * Real.pi ^ 2 / 96 * a ^ 2 := by
  rcases ha.eq_or_lt with rfl | h0
  · have : ∀ s, f s = f 1 := fun s => by
      have := hf s 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    simp [this]
  · have h1 : Lip1 fun s => a⁻¹ * f s := fun s t => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h0)]
      exact (inv_mul_le_iff₀ h0).2 (hf s t)
    have h2 := var_one h1
    simp only [integral_const_mul, ← mul_sub, mul_pow] at h2
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
    linarith

theorem pi_const : 5 * Real.pi ^ 2 / 96 < 0.5141 := by
  have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith

end YangMills.TrackMM

#print axioms YangMills.TrackMM.var_unif
