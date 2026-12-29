import YangMills.TrackF.Flow

/-!
# Track F: the Migdal–Kadanoff step and its global convergence in dimension `d ≤ 4`

`mkStep μ b ζ f = (f^ζ)^{* b²} / (∫ f^ζ)^{b²}` and `mkFlow μ b d f n` is its `n`-th iterate at
`ζ = b^(d-2)`. Headline: `mkFlow_log_le`, `mkFlow_eventually_small`; `Curv.mkFlow_basin` is
the explicit basin in every dimension.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology

noncomputable section

namespace YangMills.TrackF

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- `(j+1)`-fold convolution power. -/
def convPow (g : G → ℝ) : ℕ → G → ℝ
  | 0 => g
  | j + 1 => conv μ (convPow g j) g

/-- One Migdal–Kadanoff step: bond moving power `ζ`, then `b²`-fold convolution, normalized. -/
def mkStep (b ζ : ℕ) (f : G → ℝ) (x : G) : ℝ :=
  convPow μ (fun y => f y ^ ζ) (b ^ 2 - 1) x / (∫ y, f y ^ ζ ∂μ) ^ (b ^ 2)

/-- The Migdal–Kadanoff flow in dimension `d` with scale factor `b`. -/
def mkFlow (b d : ℕ) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n + 1 => mkStep μ b (b ^ (d - 2)) (mkFlow b d f n)

variable {g : G → ℝ}

theorem convPow_cont_pos (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (j : ℕ) :
    Continuous (convPow μ g j) ∧ ∀ x, 0 < convPow μ g j x := by
  induction j with
  | zero => exact ⟨hg, hg0⟩
  | succ j ih => exact ⟨continuous_conv μ ih.1 hg, conv_pos μ ih.1 hg ih.2 hg0⟩

theorem mkStep_cont_pos {f : G → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (b ζ : ℕ) :
    Continuous (mkStep μ b ζ f) ∧ ∀ x, 0 < mkStep μ b ζ f x := by
  have h := convPow_cont_pos μ (g := fun y => f y ^ ζ) (by fun_prop) (fun x => pow_pos (hf0 x) _)
    (b ^ 2 - 1)
  have hZ : 0 < (∫ y, f y ^ ζ ∂μ) ^ (b ^ 2) :=
    pow_pos (integral_pos_of_cont μ (by fun_prop) fun x => pow_pos (hf0 x) _) _
  exact ⟨h.1.div_const _, fun x => div_pos (h.2 x) hZ⟩

theorem mkFlow_cont_pos {f : G → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (b d n : ℕ) :
    Continuous (mkFlow μ b d f n) ∧ ∀ x, 0 < mkFlow μ b d f n x := by
  induction n with
  | zero => exact ⟨hf, hf0⟩
  | succ n ih => exact mkStep_cont_pos μ ih.1 ih.2 _ _

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

/-- `∫ (φ * h) = ∫ φ · ∫ h`. -/
theorem integral_conv {φ h : G → ℝ} (hφ : Continuous φ) (hh : Continuous h) :
    ∫ z, conv μ φ h z ∂μ = (∫ x, φ x ∂μ) * ∫ x, h x ∂μ := by
  unfold conv
  have hF : Continuous fun p : G × G => φ p.2 * h (p.2⁻¹ * p.1) := by fun_prop
  rw [integral_integral_swap (f := fun z x => φ x * h (x⁻¹ * z))
    (integrable_of_cont (μ.prod μ) hF)]
  have : ∀ x, ∫ z, φ x * h (x⁻¹ * z) ∂μ = φ x * ∫ y, h y ∂μ := fun x => by
    rw [integral_const_mul, integral_mul_left_eq_self]
  simp only [this, integral_mul_const]

theorem integral_convPow (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (j : ℕ) :
    ∫ z, convPow μ g j z ∂μ = (∫ x, g x ∂μ) ^ (j + 1) := by
  induction j with
  | zero => simp [convPow]
  | succ j ih =>
    rw [convPow, integral_conv μ (convPow_cont_pos μ hg hg0 j).1 hg, ih, pow_succ _ (j + 1)]

theorem integral_mkStep {f : G → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) {b : ℕ} (hb : 1 ≤ b)
    (ζ : ℕ) : ∫ x, mkStep μ b ζ f x ∂μ = 1 := by
  have hZ : 0 < ∫ y, f y ^ ζ ∂μ :=
    integral_pos_of_cont μ (by fun_prop) fun x => pow_pos (hf0 x) _
  have hb2 : b ^ 2 - 1 + 1 = b ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hb)
  unfold mkStep
  rw [integral_div, integral_convPow μ (by fun_prop) (fun x => pow_pos (hf0 x) _), hb2]
  exact div_self (pow_pos hZ _).ne'

variable {T : MaxTorus G}

theorem Curv.convPow {κ : ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hκ : 0 ≤ κ)
    (C : Curv T g κ) (j : ℕ) : Curv T (TrackF.convPow μ g j) (κ / (j + 1)) := by
  induction j with
  | zero => simpa [TrackF.convPow] using C
  | succ j ih =>
    have hj : (0 : ℝ) < j + 1 := by positivity
    have h := convPow_cont_pos μ hg hg0 j
    refine (Curv.conv μ h.1 hg h.2 hg0 (by positivity) hκ ih C (((j : ℝ) + 1) / (j + 2))).mono ?_
    have e : (((j : ℝ) + 1) / (j + 2)) ^ 2 * (κ / (j + 1)) + (1 - ((j : ℝ) + 1) / (j + 2)) ^ 2 * κ
        = κ / ((j + 1 : ℕ) + 1) := by push_cast; field_simp; ring
    rw [e]
    have h0 : 0 ≤ κ / (((j + 1 : ℕ) : ℝ) + 1) := by positivity
    nlinarith [Real.exp_pos (-((κ / ((j : ℝ) + 1) + κ) * Real.pi ^ 2))]

/-- With at least two factors there is a strict gain. -/
theorem Curv.convPow_strict {κ : ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hκ : 0 ≤ κ)
    (C : Curv T g κ) (j : ℕ) : Curv T (TrackF.convPow μ g (j + 1))
      ((1 - Real.exp (-(2 * κ * Real.pi ^ 2))) * (κ / (j + 2))) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have h := convPow_cont_pos μ hg hg0 j
  refine (Curv.conv μ h.1 hg h.2 hg0 (by positivity) hκ (Curv.convPow μ hg hg0 hκ C j) C
    (((j : ℝ) + 1) / (j + 2))).mono ?_
  have e : (((j : ℝ) + 1) / (j + 2)) ^ 2 * (κ / (j + 1)) + (1 - ((j : ℝ) + 1) / (j + 2)) ^ 2 * κ
      = κ / (j + 2) := by field_simp; ring
  rw [e]
  have h0 : 0 ≤ κ / ((j : ℝ) + 2) := by positivity
  have h1 : κ / ((j : ℝ) + 1) ≤ κ := div_le_self hκ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h2 : Real.exp (-(2 * κ * Real.pi ^ 2)) ≤
      Real.exp (-((κ / ((j : ℝ) + 1) + κ) * Real.pi ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg Real.pi])
  exact mul_le_mul_of_nonneg_right (by linarith) h0

/-- The one-step contraction factor at curvature `κ` and scale factor `b`. -/
def rate (b : ℕ) (κ : ℝ) : ℝ := 1 - Real.exp (-(2 * ((b : ℝ) ^ 2 * κ) * Real.pi ^ 2))

theorem rate_nonneg {b : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ rate b κ := by
  unfold rate
  have : Real.exp (-(2 * ((b : ℝ) ^ 2 * κ) * Real.pi ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  linarith

theorem rate_lt_one (b : ℕ) (κ : ℝ) : rate b κ < 1 := by
  unfold rate; linarith [Real.exp_pos (-(2 * ((b : ℝ) ^ 2 * κ) * Real.pi ^ 2))]

theorem rate_mono {b : ℕ} {κ κ' : ℝ} (h : κ ≤ κ') : rate b κ ≤ rate b κ' := by
  unfold rate
  have : Real.exp (-(2 * ((b : ℝ) ^ 2 * κ') * Real.pi ^ 2)) ≤
      Real.exp (-(2 * ((b : ℝ) ^ 2 * κ) * Real.pi ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  linarith

/-- **One step contracts**, provided `ζ ≤ b²`, that is `d ≤ 4`. -/
theorem Curv.mkStep {f : G → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hκ : 0 ≤ κ)
    (C : Curv T f κ) {b ζ : ℕ} (hb : 2 ≤ b) (hζ : ζ ≤ b ^ 2) :
    Curv T (TrackF.mkStep μ b ζ f) (rate b κ * κ) := by
  obtain ⟨j, hj⟩ : ∃ j, b ^ 2 - 1 = j + 1 := ⟨b ^ 2 - 2, by
    have : 4 ≤ b ^ 2 := by nlinarith
    omega⟩
  have hb2 : b ^ 2 = j + 2 := by omega
  have hbR : (b : ℝ) ^ 2 = j + 2 := by exact_mod_cast hb2
  have hζR : (ζ : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hζ
  have hc : Continuous fun y => f y ^ ζ := by fun_prop
  have hp : ∀ x, 0 < f x ^ ζ := fun x => pow_pos (hf0 x) _
  have h := Curv.convPow_strict μ hc hp (by positivity) ((C.pow ζ).mono
    (mul_le_mul_of_nonneg_right hζR hκ)) j
  have h' := h.div_const (convPow_cont_pos μ hc hp (j + 1)).2
    (pow_pos (integral_pos_of_cont μ hc hp) (b ^ 2))
  have e : (b : ℝ) ^ 2 * κ / (j + 2) = κ := by rw [hbR]; field_simp
  rw [e] at h'
  unfold TrackF.mkStep
  rw [hj]
  exact h'

theorem pow_dim_le {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) : b ^ (d - 2) ≤ b ^ 2 :=
  Nat.pow_le_pow_right (by omega) (by omega)

/-- The curvature constant decays geometrically along the flow, for `d ≤ 4`. -/
theorem Curv.mkFlow {f : G → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hκ : 0 ≤ κ)
    (C : Curv T f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) (n : ℕ) :
    Curv T (TrackF.mkFlow μ b d f n) (rate b κ ^ n * κ) := by
  induction n with
  | zero => simpa [TrackF.mkFlow] using C
  | succ n ih =>
    have h := mkFlow_cont_pos μ hf hf0 b d n
    have hr := rate_nonneg (b := b) hκ
    have h0 : 0 ≤ rate b κ ^ n * κ := by positivity
    have h1 : rate b κ ^ n * κ ≤ κ :=
      mul_le_of_le_one_left hκ (pow_le_one₀ hr (rate_lt_one b κ).le)
    refine (Curv.mkStep μ h.1 h.2 h0 ih hb (pow_dim_le hb hd)).mono ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (rate_mono h1) h0

/-- One step in ANY dimension: `κ` is mapped to at most `(2π²ζ²/b²) κ²`. -/
theorem Curv.mkStep_quadratic {f : G → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (hκ : 0 ≤ κ) (C : Curv T f κ) {b ζ : ℕ} (hb : 2 ≤ b) :
    Curv T (TrackF.mkStep μ b ζ f) (2 * Real.pi ^ 2 * (ζ : ℝ) ^ 2 / (b : ℝ) ^ 2 * κ * κ) := by
  obtain ⟨j, hj⟩ : ∃ j, b ^ 2 - 1 = j + 1 := ⟨b ^ 2 - 2, by
    have : 4 ≤ b ^ 2 := by nlinarith
    omega⟩
  have hb2 : b ^ 2 = j + 2 := by omega
  have hbR : (b : ℝ) ^ 2 = j + 2 := by exact_mod_cast hb2
  have hc : Continuous fun y => f y ^ ζ := by fun_prop
  have hp : ∀ x, 0 < f x ^ ζ := fun x => pow_pos (hf0 x) _
  have h := (Curv.convPow_strict μ hc hp (by positivity) (C.pow ζ) j).div_const
    (convPow_cont_pos μ hc hp (j + 1)).2 (pow_pos (integral_pos_of_cont μ hc hp) (b ^ 2))
  unfold TrackF.mkStep
  rw [hj]
  refine h.mono ?_
  rw [hbR]
  have h1 := Real.add_one_le_exp (-(2 * ((ζ : ℝ) * κ) * Real.pi ^ 2))
  have h2 : 0 ≤ (ζ : ℝ) * κ / (j + 2) := by positivity
  calc _ ≤ (2 * ((ζ : ℝ) * κ) * Real.pi ^ 2) * ((ζ : ℝ) * κ / (j + 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) h2
    _ = _ := by ring

/-- **Explicit basin of the strong coupling fixed point, in every dimension `d`.** If
`(2π² b^(2(d-2)) / b²) κ ≤ q < 1` then the curvature constant is at most `qⁿ κ` after `n` steps. -/
theorem Curv.mkFlow_basin {f : G → ℝ} {κ q : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (hκ : 0 ≤ κ) (C : Curv T f κ) {b d : ℕ} (hb : 2 ≤ b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : 2 * Real.pi ^ 2 * ((b ^ (d - 2) : ℕ) : ℝ) ^ 2 / (b : ℝ) ^ 2 * κ ≤ q) (n : ℕ) :
    Curv T (TrackF.mkFlow μ b d f n) (q ^ n * κ) := by
  induction n with
  | zero => simpa [TrackF.mkFlow] using C
  | succ n ih =>
    have h := mkFlow_cont_pos μ hf hf0 b d n
    have h0 : 0 ≤ q ^ n * κ := by positivity
    have h1 : q ^ n * κ ≤ κ := mul_le_of_le_one_left hκ (pow_le_one₀ hq0 hq1.le)
    refine (Curv.mkStep_quadratic μ h.1 h.2 h0 ih hb).mono ?_
    rw [show q ^ (n + 1) * κ = q * (q ^ n * κ) by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hq) h0

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
/-- A positive continuous weight with `∫ f = 1` takes values on both sides of `1`. -/
theorem abs_log_le_of_osc {f : G → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (h1 : ∫ x, f x ∂μ = 1) {A : ℝ} (hA : ∀ x y, Real.log (f x) - Real.log (f y) ≤ A) (x : G) :
    |Real.log (f x)| ≤ A := by
  have up : ∃ y, 1 ≤ f y := by
    by_contra! h
    have := integral_pos_of_cont μ (φ := fun x => 1 - f x) (by fun_prop) fun x => by
      linarith [h x]
    rw [integral_sub (integrable_const _) (integrable_of_cont μ hf), h1] at this
    simp at this
  have dn : ∃ y, f y ≤ 1 := by
    by_contra! h
    have := integral_pos_of_cont μ (φ := fun x => f x - 1) (by fun_prop) fun x => by
      linarith [h x]
    rw [integral_sub (integrable_of_cont μ hf) (integrable_const _), h1] at this
    simp at this
  obtain ⟨y, hy⟩ := up
  obtain ⟨z, hz⟩ := dn
  have a1 := Real.log_nonneg hy
  have a2 := Real.log_nonpos (hf0 z).le hz
  exact abs_le.2 ⟨by linarith [hA y x], by linarith [hA x z]⟩

/-- **Global flow to strong coupling (`d ≤ 4`), explicit rate.** Every positive continuous weight
with finite curvature constant `κ` has `|log f_n| ≤ π² κ q^n` for `n ≥ 1`, `q = rate b κ < 1`. -/
theorem mkFlow_log_le {f : G → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hκ : 0 ≤ κ)
    (C : Curv T f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) (n : ℕ) (x : G) :
    |Real.log (mkFlow μ b d f (n + 1) x)| ≤ rate b κ ^ (n + 1) * κ * Real.pi ^ 2 := by
  have h := mkFlow_cont_pos μ hf hf0 b d n
  have h' := mkFlow_cont_pos μ hf hf0 b d (n + 1)
  have hr := rate_nonneg (b := b) hκ
  exact abs_log_le_of_osc μ h'.1 h'.2 (integral_mkStep μ h.1 h.2 (by omega) _)
    (fun x y => (Curv.mkFlow μ hf hf0 hκ C hb hd (n + 1)).osc (by positivity) h'.1 h'.2 x y) x

/-- **The weight flows to `1` uniformly**, in every dimension `d ≤ 4`. -/
theorem mkFlow_eventually_small {f : G → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (hκ : 0 ≤ κ) (C : Curv T f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ x, |Real.log (mkFlow μ b d f n x)| ≤ ε := by
  have ht : Tendsto (fun n => rate b κ ^ n * κ * Real.pi ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg hκ)
      (rate_lt_one b κ)).mul_const κ).mul_const (Real.pi ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_le_const hε)
  refine ⟨N + 1, fun n hn x => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (mkFlow_log_le μ hf hf0 hκ C hb hd m x).trans (hN _ (by omega))

end YangMills.TrackF

#print axioms YangMills.TrackF.mkFlow_log_le
#print axioms YangMills.TrackF.Curv.mkFlow_basin
