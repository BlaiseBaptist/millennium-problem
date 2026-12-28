import YangMills.TrackBE.Conv

/-!
# Track SF: the sharp uncertainty principle on `S³`

`cramer_rao`: for a positive weight `w` whose logarithm has second differences `≥ -K s²`, the mean of
`|x₁₀|²` (squared distance from the maximal torus) is at least `2/(K + 8)`. The `2` is `dim S³ - 1`, the
number of directions orthogonal to the torus; `2/K` is the Gaussian value, so the constant is sharp.
Track BE has `3/(20 (2 + K))`.

Proof: a Cramér-Rao inequality in finite-difference form (`w` need not be differentiable), for the test
function `ψ = Re (x₁₀ x̄₀₀)`, which has derivative `1 - 2|x₁₀|²` along `rot`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackSF

open YangMills.TrackF YangMills.TrackBE

/-- `Re (x₁₀ x̄₀₀)`. -/
def psi (x : S2) : ℝ := (ec x).re * (ea x).re + (ec x).im * (ea x).im

/-- `Im (x₁₀ x̄₀₀)`. -/
def psi' (x : S2) : ℝ := (ec x).im * (ea x).re - (ec x).re * (ea x).im

theorem cont_psi : Continuous psi := by
  have h1 : Continuous ea := cont_ea
  have h2 : Continuous ec := cont_ec
  unfold psi; fun_prop

theorem psi_sq (x : S2) : psi x ^ 2 + psi' x ^ 2 = qA x * qB x := by
  unfold psi psi' qA qB; simp only [Complex.normSq_apply]; ring

theorem psi_rot (s : ℝ) (x : S2) :
    psi (rot s * x) = Real.sin (2 * s) / 2 * (1 - 2 * qB x) + Real.cos (2 * s) * psi x := by
  have e1 : ea (rot s) = Real.cos s := rfl
  have e2 : ec (rot s) = Real.sin s := rfl
  have h1 := qA_add_qB x
  have h2 : (1 : ℝ) - 2 * qB x = qA x - qB x := by linarith
  rw [h2]
  unfold psi qA qB
  rw [ea_mul, ec_mul, e1, e2, Complex.conj_ofReal, Complex.conj_ofReal, Real.sin_two_mul,
    Real.cos_two_mul']
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Moving by `γ(π/4)` turns the real part into the imaginary part. -/
theorem psi_quarter (x : S2) : psi (γsu2 (-(Real.pi / 4)) * x) ^ 2 = psi' x ^ 2 := by
  have e1 : ea (γsu2 (-(Real.pi / 4))) = ph (-(Real.pi / 4)) := rfl
  have e2 : ec (γsu2 (-(Real.pi / 4))) = 0 := rfl
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold psi psi'
  rw [ea_mul, ec_mul, e1, e2]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ph_re, ph_im, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, map_zero, Complex.zero_re,
    Complex.zero_im]
  set r := Real.sqrt 2 / 2
  linear_combination (4 * (r ^ 2 + 1 / 2) *
    ((ec x).im * (ea x).re - (ec x).re * (ea x).im) ^ 2) * h2

/-- The weight class: second differences of `log w` at least `-K s²` along every conjugate of the torus. -/
def LogCurv (w : S2 → ℝ) (K : ℝ) : Prop :=
  ∀ (u : S2) (s : ℝ) (x : S2), -(K * s ^ 2) ≤ Real.log (w (u * γsu2 s * u⁻¹ * x)) +
      Real.log (w (u * γsu2 (-s) * u⁻¹ * x)) - 2 * Real.log (w x)

/-- **Finite-difference Cramér-Rao** along `rot s`. -/
theorem fd_cramer_rao {w : S2 → ℝ} {K s : ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi) (h : LogCurv w K) :
    (Real.sin (2 * s) * ∫ x, w x * (1 - 2 * qB x) ∂hS) ^ 2 ≤
      (Real.sin (2 * s) ^ 2 / 2 * (∫ x, w x * (1 - 2 * qB x) ^ 2 ∂hS) +
        2 * Real.cos (2 * s) ^ 2 * ∫ x, w x * psi x ^ 2 ∂hS) *
      (2 * (1 - Real.exp (-(K * s ^ 2))) * ∫ x, w x ∂hS) := by
  obtain ⟨u, t, ht, e1, e2⟩ := rot_conj hs0 hs1
  set E := Real.exp (-(K * s ^ 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have cq := cont_qB
  have cp := cont_psi
  set p : S2 → ℝ := fun x => w (rot s * x) with hp
  set q : S2 → ℝ := fun x => w (rot (-s) * x) with hq
  have cwp : Continuous p := by fun_prop
  have cwq : Continuous q := by fun_prop
  have hp0 : ∀ x, 0 < p x := fun x => hw0 _
  have hq0 : ∀ x, 0 < q x := fun x => hw0 _
  have hpq : ∀ x, E * w x ^ 2 ≤ p x * q x := fun x => by
    rw [← Real.log_le_log_iff (by have := hw0 x; positivity) (mul_pos (hp0 x) (hq0 x)),
      Real.log_mul hE0.ne' (by have := hw0 x; positivity), Real.log_mul (hp0 x).ne' (hq0 x).ne', hE,
      Real.log_exp, Real.log_pow]
    have := h u t x
    rw [← e1, ← e2, ht] at this
    push_cast
    simp only [hp, hq]
    linarith
  -- shifts of the integrals
  have hcan : ∀ x : S2, rot (-s) * (rot s * x) = x := fun x => by
    rw [← rot_inv, inv_mul_cancel_left]
  have hcan' : ∀ x : S2, rot s * (rot (-s) * x) = x := fun x => by
    rw [← rot_inv, mul_inv_cancel_left]
  have shp : ∀ φ : S2 → ℝ, ∫ x, φ x * p x ∂hS = ∫ x, φ (rot (-s) * x) * w x ∂hS := fun φ => by
    rw [← integral_mul_left_eq_self (μ := hS) (fun x => φ (rot (-s) * x) * w x) (rot s)]
    simp only [hcan, hp]
  have shq : ∀ φ : S2 → ℝ, ∫ x, φ x * q x ∂hS = ∫ x, φ (rot s * x) * w x ∂hS := fun φ => by
    rw [← integral_mul_left_eq_self (μ := hS) (fun x => φ (rot s * x) * w x) (rot (-s))]
    simp only [hcan', hq]
  have I : ∀ {φ : S2 → ℝ}, Continuous φ → Integrable φ hS := fun h => integrable_of_cont hS h
  -- the numerator
  have num : ∫ x, psi x * (q x - p x) ∂hS = Real.sin (2 * s) * ∫ x, w x * (1 - 2 * qB x) ∂hS := by
    simp only [mul_sub]
    rw [integral_sub (I (by fun_prop)) (I (by fun_prop)), shp, shq,
      ← integral_sub (I (by fun_prop)) (I (by fun_prop)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [psi_rot, mul_neg, Real.sin_neg, Real.cos_neg]
    ring
  -- first factor
  have den : ∫ x, psi x ^ 2 * (p x + q x) ∂hS =
      Real.sin (2 * s) ^ 2 / 2 * (∫ x, w x * (1 - 2 * qB x) ^ 2 ∂hS) +
        2 * Real.cos (2 * s) ^ 2 * ∫ x, w x * psi x ^ 2 ∂hS := by
    simp only [mul_add]
    rw [integral_add (I (by fun_prop)) (I (by fun_prop)), shp (fun x => psi x ^ 2),
      shq (fun x => psi x ^ 2), ← integral_add (I (by fun_prop)) (I (by fun_prop)),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (I (by fun_prop)) (I (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [psi_rot, mul_neg, Real.sin_neg, Real.cos_neg]
    ring
  -- second factor
  have fis : ∫ x, (q x - p x) ^ 2 / (p x + q x) ∂hS ≤ 2 * (1 - E) * ∫ x, w x ∂hS := by
    have cdiv : Continuous fun x => (q x - p x) ^ 2 / (p x + q x) :=
      ((cwq.sub cwp).pow 2).div (cwp.add cwq) fun x => (add_pos (hp0 x) (hq0 x)).ne'
    have pt : ∀ x, (q x - p x) ^ 2 / (p x + q x) ≤ (1 + E) * (1 * p x + 1 * q x) - 4 * E * w x := by
      intro x
      have h1 := hp0 x
      have h2 := hq0 x
      have h3 := hpq x
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hE0.le (sq_nonneg (p x + q x - 2 * w x))]
    refine (integral_mono (I cdiv) (I (by fun_prop)) pt).trans (le_of_eq ?_)
    rw [integral_sub (I (by fun_prop)) (I (by fun_prop)), integral_const_mul, integral_const_mul,
      integral_add (I (by fun_prop)) (I (by fun_prop)), shp (fun _ => 1), shq (fun _ => 1)]
    simp only [one_mul]
    ring
  -- Cauchy-Schwarz
  have cs : (∫ x, psi x * (q x - p x) ∂hS) ^ 2 ≤
      (∫ x, psi x ^ 2 * (p x + q x) ∂hS) * ∫ x, (q x - p x) ^ 2 / (p x + q x) ∂hS := by
    have cdiv : Continuous fun x => (q x - p x) ^ 2 / (p x + q x) :=
      ((cwq.sub cwp).pow 2).div (cwp.add cwq) fun x => (add_pos (hp0 x) (hq0 x)).ne'
    set A := ∫ x, psi x ^ 2 * (p x + q x) ∂hS
    set B := ∫ x, psi x * (q x - p x) ∂hS
    set C := ∫ x, (q x - p x) ^ 2 / (p x + q x) ∂hS
    have quad : ∀ l : ℝ, 0 ≤ A * (l * l) + (2 * B) * l + C := fun l => by
      have h1 : 0 ≤ ∫ x, (l * l * (psi x ^ 2 * (p x + q x)) + 2 * l * (psi x * (q x - p x)) +
          (q x - p x) ^ 2 / (p x + q x)) ∂hS := by
        refine integral_nonneg fun x => ?_
        have h2 := add_pos (hp0 x) (hq0 x)
        have e : l * l * (psi x ^ 2 * (p x + q x)) + 2 * l * (psi x * (q x - p x)) +
          (q x - p x) ^ 2 / (p x + q x) = (l * psi x * (p x + q x) + (q x - p x)) ^ 2 / (p x + q x) := by
          field_simp; ring
        simp only [Pi.zero_apply]
        rw [e]; positivity
      rw [integral_add (I (by fun_prop)) (I cdiv), integral_add (I (by fun_prop)) (I (by fun_prop)),
        integral_const_mul, integral_const_mul] at h1
      linarith
    have := discrim_le_zero quad
    unfold discrim at this
    nlinarith
  rw [num, den] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left fis ?_)
  have h1 : 0 ≤ ∫ x, w x * (1 - 2 * qB x) ^ 2 ∂hS :=
    integral_nonneg fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  have h2 : 0 ≤ ∫ x, w x * psi x ^ 2 ∂hS :=
    integral_nonneg fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  positivity

theorem tendsto_sin_two : Tendsto (fun s : ℝ => Real.sin (2 * s) / s) (𝓝[>] 0) (𝓝 2) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) 2 0 := by
    have := (Real.hasDerivAt_sin (2 * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    simpa [Function.comp_def] using this
  have := h.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using this

/-- **Cramér-Rao** for `psi`. -/
theorem cramer_rao_one {w : S2 → ℝ} {K : ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h : LogCurv w K) :
    (∫ x, w x * (1 - 2 * qB x) ∂hS) ^ 2 ≤ K * (∫ x, w x ∂hS) * ∫ x, w x * psi x ^ 2 ∂hS := by
  set M := ∫ x, w x * (1 - 2 * qB x) ∂hS
  set D := ∫ x, w x * (1 - 2 * qB x) ^ 2 ∂hS with hD
  set P := ∫ x, w x * psi x ^ 2 ∂hS with hP
  set W := ∫ x, w x ∂hS with hW
  have hD0 : 0 ≤ D := integral_nonneg fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  have hP0 : 0 ≤ P := integral_nonneg fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  have hW0 : 0 ≤ W := integral_nonneg fun x => (hw0 x).le
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, (Real.sin (2 * s) / s) ^ 2 * M ^ 2 ≤
      (Real.sin (2 * s) ^ 2 / 2 * D + 2 * Real.cos (2 * s) ^ 2 * P) * (2 * K * W) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
    have h1 := fd_cramer_rao hw hw0 hs.1.le hs.2.le h
    have h2 : 1 - Real.exp (-(K * s ^ 2)) ≤ K * s ^ 2 := by
      linarith [Real.add_one_le_exp (-(K * s ^ 2))]
    have hs2 : 0 < s ^ 2 := pow_pos hs.1 2
    have h3 : (Real.sin (2 * s) * M) ^ 2 ≤
        (Real.sin (2 * s) ^ 2 / 2 * D + 2 * Real.cos (2 * s) ^ 2 * P) * (2 * (K * s ^ 2) * W) :=
      h1.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hs2]
    linarith
  have l1 : Tendsto (fun s : ℝ => (Real.sin (2 * s) / s) ^ 2 * M ^ 2) (𝓝[>] 0) (𝓝 (2 ^ 2 * M ^ 2)) :=
    (tendsto_sin_two.pow 2).mul_const _
  have l2 : Tendsto (fun s : ℝ => (Real.sin (2 * s) ^ 2 / 2 * D + 2 * Real.cos (2 * s) ^ 2 * P) *
      (2 * K * W)) (𝓝[>] 0) (𝓝 ((Real.sin (2 * 0) ^ 2 / 2 * D + 2 * Real.cos (2 * 0) ^ 2 * P) *
      (2 * K * W))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto l1 l2 key
  simp only [mul_zero, Real.sin_zero, Real.cos_zero] at this
  nlinarith

/-- **The sharp uncertainty principle on SU(2).** The mean of `|x₁₀|²` is at least `2/(K + 8)`. -/
theorem cramer_rao {w : S2 → ℝ} {K : ℝ} (hK : 0 ≤ K) (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h : LogCurv w K) : 2 / (K + 8) * ∫ x, w x ∂hS ≤ ∫ x, w x * qB x ∂hS := by
  have cq := cont_qB
  have cp := cont_psi
  have I : ∀ {φ : S2 → ℝ}, Continuous φ → Integrable φ hS := fun h => integrable_of_cont hS h
  set k := γsu2 (Real.pi / 4) with hk
  have hki : k⁻¹ = γsu2 (-(Real.pi / 4)) := γ_inv _
  have h1 := cramer_rao_one hw hw0 h
  have h2 := cramer_rao_one (w := fun x => w (k * x)) (K := K) (by fun_prop) (fun x => hw0 _)
    fun u s x => by
      have := h (k * u) s (k * x)
      have e : ∀ r, k * u * γsu2 r * (k * u)⁻¹ * (k * x) = k * (u * γsu2 r * u⁻¹ * x) := fun r => by
        group
      rw [e, e] at this
      exact this
  have s1 : ∫ x, w (k * x) * (1 - 2 * qB x) ∂hS = ∫ x, w x * (1 - 2 * qB x) ∂hS := by
    rw [← integral_mul_left_eq_self (μ := hS) (fun x => w x * (1 - 2 * qB x)) k]
    simp only [hk, qB_phase]
  have s2 : ∫ x, w (k * x) ∂hS = ∫ x, w x ∂hS := integral_mul_left_eq_self w k
  have s3 : ∫ x, w (k * x) * psi x ^ 2 ∂hS = ∫ x, w x * psi' x ^ 2 ∂hS := by
    rw [← integral_mul_left_eq_self (μ := hS) (fun x => w x * psi' x ^ 2) k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← psi_quarter, ← hki, inv_mul_cancel_left]
  rw [s1, s2, s3] at h2
  have cp' : Continuous psi' := by
    have h1 : Continuous ea := cont_ea
    have h2 : Continuous ec := cont_ec
    unfold psi'; fun_prop
  have sum : ∫ x, w x * psi x ^ 2 ∂hS + ∫ x, w x * psi' x ^ 2 ∂hS ≤ ∫ x, w x * qB x ∂hS := by
    rw [← integral_add (I (by fun_prop)) (I (by fun_prop))]
    refine integral_mono (I (by fun_prop)) (I (by fun_prop)) fun x => ?_
    simp only
    rw [← mul_add, psi_sq]
    have a1 := qA_add_qB x
    have a2 := qB_nonneg x
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hw0 x).le
  have lin : ∫ x, w x * (1 - 2 * qB x) ∂hS = ∫ x, w x ∂hS - 2 * ∫ x, w x * qB x ∂hS := by
    rw [← integral_const_mul, ← integral_sub (I hw) (I (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  have hW : 0 < ∫ x, w x ∂hS := integral_pos_of_cont hS hw hw0
  rw [lin] at h1 h2
  set W := ∫ x, w x ∂hS
  set Q := ∫ x, w x * qB x ∂hS
  have h3 : 2 * (W - 2 * Q) ^ 2 ≤ K * W * Q :=
    le_trans (by linarith) (mul_le_mul_of_nonneg_left sum (by positivity))
  have h4 : W * (2 * W) ≤ W * ((K + 8) * Q) := by nlinarith [sq_nonneg Q]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith [le_of_mul_le_mul_left h4 hW]

end YangMills.TrackSF
