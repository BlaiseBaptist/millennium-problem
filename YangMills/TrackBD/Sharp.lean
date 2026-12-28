import Mathlib

/-!
# Track BD, part 6: the logarithm in the window bound cannot be relaxed to a higher power

`model σ β L = exp(−L exp(−(1−β)^{−σ}))` is a defect-like family with correlation length
`ξ = exp((1−β)^{−σ})`, infinite at `β = 1` (the Kosterlitz–Thouless form for `σ = 1/2`). It has the
purity property used in part 5 at every `β < 1`, tends to `1` at every scale as `β → 1`, and inside
the window its `β`-derivative is at most `σ (log L)^{1 + 1/σ}`. So purity together with a window
bound `(log L)^{1+ε}`, for any `ε > 0`, does not exclude a transition. This is a model, not a gauge
theory.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace YangMills.TrackBD

/-- The model defect. -/
def model (σ β : ℝ) (L : ℕ) : ℝ := Real.exp (-(L * Real.exp (-(1 - β) ^ (-σ))))

/-- Purity for the model: one small value gives a smaller one at scale `400 L`. -/
theorem model_upgrade {σ β : ℝ} {L : ℕ} (h : model σ β L ≤ 0.058) :
    model σ β (400 * L) < 0.037 := by
  have e : model σ β (400 * L) = model σ β L ^ 400 := by
    unfold model
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h0 : 0 ≤ model σ β L := (Real.exp_pos _).le
  rw [e]
  calc model σ β L ^ 400 ≤ model σ β L ^ 2 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
    _ ≤ 0.058 ^ 2 := pow_le_pow_left₀ h0 h 2
    _ < 0.037 := by norm_num

/-- Below `β = 1` the model defect tends to `0` with the scale. -/
theorem model_tendsto_scale (σ β : ℝ) : Tendsto (model σ β) atTop (𝓝 0) := by
  unfold model
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos _))

/-- At every fixed scale the model defect tends to `1` at the transition. -/
theorem model_tendsto_one {σ : ℝ} (hσ : 0 < σ) (L : ℕ) :
    Tendsto (fun β => model σ β L) (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (fun β : ℝ => 1 - β) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun β : ℝ => 1 - β) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact Set.mem_Ioi.2 (sub_pos.2 hβ)
  have h2 : Tendsto (fun β : ℝ => (1 - β) ^ (-σ)) (𝓝[<] 1) atTop := by
    have h3 := ((tendsto_rpow_atTop hσ).comp tendsto_inv_nhdsGT_zero).comp h1
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have : 0 ≤ 1 - β := (sub_pos.2 hβ).le
    simp only [Function.comp_apply]
    rw [Real.inv_rpow this, Real.rpow_neg this]
  have h4 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (L : ℝ)).neg.rexp
  simpa [model] using h4

theorem hasDerivAt_model {σ β : ℝ} (hβ : β < 1) (L : ℕ) :
    HasDerivAt (fun b => model σ b L)
      (model σ β L * (L * Real.exp (-(1 - β) ^ (-σ))) * (σ * (1 - β) ^ (-σ - 1))) β := by
  have h1 : HasDerivAt (fun b : ℝ => 1 - b) (-1) β := by
    simpa using (hasDerivAt_id β).const_sub 1
  have h2 := h1.rpow_const (p := -σ) (Or.inl (sub_pos.2 hβ).ne')
  refine ((h2.neg.exp.const_mul (L : ℝ)).neg.exp).congr_deriv ?_
  simp only [Pi.neg_apply]
  unfold model; ring

/-- **Inside the window the model derivative is at most `σ (log L)^{1+1/σ}`.** -/
theorem model_window {σ β : ℝ} (hσ : 0 < σ) (hβ : β < 1) {L : ℕ} (hL : 1 ≤ L)
    (h1 : 0.037 ≤ model σ β L) (h2 : model σ β L ≤ 0.058) :
    deriv (fun b => model σ b L) β ≤ σ * Real.log L ^ (1 + 1 / σ) := by
  rw [(hasDerivAt_model hβ L).deriv]
  have ht : 0 < 1 - β := sub_pos.2 hβ
  set w := (1 - β) ^ (-σ) with hw
  set y := (L : ℝ) * Real.exp (-w) with hy
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : model σ β L = Real.exp (-y) := rfl
  have hw0 : 0 < w := Real.rpow_pos_of_pos ht _
  -- `1 ≤ y ≤ 4`
  have he := Real.exp_one_gt_d9
  have hy1 : 1 ≤ y := by
    by_contra hlt
    have h3 : Real.exp (-1) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith [not_le.1 hlt])
    have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_one_lt_d9
    rw [hm] at h2
    nlinarith [Real.exp_pos (-1)]
  have hy4 : y ≤ 4 := by
    by_contra hlt
    have h3 : Real.exp (-y) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith [not_le.1 hlt])
    have h4 : Real.exp (-4) * Real.exp 1 ^ 4 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h5 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [hm] at h1
    nlinarith [Real.exp_pos (-4)]
  have hwL : w ≤ Real.log L := by
    have : Real.log y = Real.log L - w := by
      rw [hy, Real.log_mul hL0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    linarith [Real.log_nonneg hy1]
  have hpow : (1 - β) ^ (-σ - 1) = w ^ (1 + 1 / σ) := by
    rw [hw, ← Real.rpow_mul ht.le]
    congr 1; field_simp; ring
  rw [hpow]
  have hle : w ^ (1 + 1 / σ) ≤ Real.log L ^ (1 + 1 / σ) :=
    Real.rpow_le_rpow hw0.le hwL (by positivity)
  have h0 : 0 ≤ w ^ (1 + 1 / σ) := (Real.rpow_pos_of_pos hw0 _).le
  have hmy : model σ β L * y ≤ 1 := by nlinarith [Real.exp_pos (-y)]
  calc _ ≤ 1 * (σ * w ^ (1 + 1 / σ)) := mul_le_mul_of_nonneg_right hmy (by positivity)
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hle hσ.le

end YangMills.TrackBD

#print axioms YangMills.TrackBD.model_upgrade
#print axioms YangMills.TrackBD.model_tendsto_one
#print axioms YangMills.TrackBD.model_window
