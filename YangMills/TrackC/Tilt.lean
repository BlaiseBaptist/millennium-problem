import DobWilson

/-!
# Track C: the sharp influence bound `TV ≤ tanh (osc/4)`

`tv_tilt_tanh` and `wilson_infl_tanh` sharpen `Dob.tv_tilt` and `Dob.Wilson.wilson_kerDataTV`
(vendor, MIT, José Cláudio da Silva Junior), whose proofs are adapted here: the vendor bounds
`2 tanh (ω/4)` by `ω/2` in the last step, and we do not.
-/

set_option autoImplicit false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace YangMills.TrackC

open Dob Dob.Wilson

theorem tanh_eq_ratio (z : ℝ) :
    Real.tanh (z / 2) = (Real.exp z - 1) / (Real.exp z + 1) := by
  have h : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-(z / 2)) = (Real.exp (z / 2))⁻¹ := Real.exp_neg _
  have hp := Real.exp_pos (z / 2)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h, h1]
  field_simp

theorem tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  have h := tanh_eq_ratio (2 * x)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
  rw [h]
  have := Real.one_le_exp (show 0 ≤ 2 * x by linarith)
  exact div_nonneg (by linarith) (by linarith)

theorem tanh_mono' {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have h := tanh_eq_ratio (2 * x)
  have h' := tanh_eq_ratio (2 * y)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h h'
  rw [h, h', div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_le_exp.mpr (show 2 * x ≤ 2 * y by linarith)
  nlinarith

theorem tanh_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.tanh (x + y) ≤ Real.tanh x + Real.tanh y := by
  have h := tanh_eq_ratio (2 * x)
  have h' := tanh_eq_ratio (2 * y)
  have h'' := tanh_eq_ratio (2 * x + 2 * y)
  rw [show (2 * x + 2 * y) / 2 = x + y by ring, Real.exp_add] at h''
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h h'
  have ha := Real.one_le_exp (show 0 ≤ 2 * x by linarith)
  have hb := Real.one_le_exp (show 0 ≤ 2 * y by linarith)
  rw [h, h', h'']
  set a := Real.exp (2 * x)
  set b := Real.exp (2 * y)
  rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have e : ((a - 1) * (b + 1) + (a + 1) * (b - 1)) * (a * b + 1)
      - (a * b - 1) * ((a + 1) * (b + 1)) = (a * b - 1) * ((a - 1) * (b - 1)) := by ring
  have : 0 ≤ (a * b - 1) * ((a - 1) * (b - 1)) :=
    mul_nonneg (by nlinarith) (mul_nonneg (by linarith) (by linarith))
  linarith

theorem tanh_nat_mul_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.tanh (m * x) ≤ m * Real.tanh x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul]
    exact (tanh_add_le (by positivity) hx).trans (by linarith)

section
variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- **Tilting, sharp form.** If `f₂ − f₁` oscillates by at most `ω`, the normalized densities
differ in `L¹` by at most `2 tanh (ω/4)`. Adapted from `Dob.tv_tilt`. -/
theorem tv_tilt_tanh (σ : Measure S) [IsProbabilityMeasure σ] {f₁ f₂ : S → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) {ω : ℝ} (hω : 0 ≤ ω)
    (hosc : ∀ s s', (f₂ s - f₁ s) - (f₂ s' - f₁ s') ≤ ω) :
    ∫ s, |Real.exp (-f₁ s) / (∫ r, Real.exp (-f₁ r) ∂σ)
        - Real.exp (-f₂ s) / (∫ r, Real.exp (-f₂ r) ∂σ)| ∂σ ≤ 2 * Real.tanh (ω / 4) := by
  haveI : Nonempty S := by
    by_contra hS; rw [not_nonempty_iff] at hS
    have h := measure_univ (μ := σ)
    rw [Set.univ_eq_empty_iff.mpr hS, measure_empty] at h
    exact zero_ne_one h
  have Zpos : ∀ {f : S → ℝ}, Continuous f → 0 < ∫ r, Real.exp (-f r) ∂σ := by
    intro f hf
    have hc : Continuous fun s => Real.exp (-f s) := hf.neg.rexp
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have : ∫ _s, Real.exp (-f a) ∂σ ≤ ∫ r, Real.exp (-f r) ∂σ :=
      integral_mono (integrable_const _) (integrable_cont_S' hc) fun s => ha (Set.mem_univ s)
    simp only [integral_const, probReal_univ, one_smul] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  set Z₁ := ∫ r, Real.exp (-f₁ r) ∂σ with hZ₁def
  set Z₂ := ∫ r, Real.exp (-f₂ r) ∂σ with hZ₂def
  have hZ₁ : 0 < Z₁ := Zpos h₁
  have hZ₂ : 0 < Z₂ := Zpos h₂
  have hh : Continuous fun s => f₂ s - f₁ s := h₂.sub h₁
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  set c := Z₁ / Z₂ with hcdef
  have hc : 0 < c := div_pos hZ₁ hZ₂
  set k₁ : S → ℝ := fun s => Real.exp (-f₁ s) / Z₁ with hk₁def
  set ρ : S → ℝ := fun s => c * Real.exp (-(f₂ s - f₁ s)) with hρdef
  have hk₁c : Continuous k₁ := h₁.neg.rexp.div_const _
  have hρc : Continuous ρ := continuous_const.mul hh.neg.rexp
  have hk₁0 : ∀ s, 0 ≤ k₁ s := fun s => div_nonneg (Real.exp_pos _).le hZ₁.le
  have hk2 : ∀ s, Real.exp (-f₂ s) / Z₂ = k₁ s * ρ s := by
    intro s
    have e : Real.exp (-f₂ s) = Real.exp (-f₁ s) * Real.exp (-(f₂ s - f₁ s)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hk₁def, hρdef, hcdef, e]
    field_simp
  have int1 : ∫ s, k₁ s ∂σ = 1 := by
    simp only [hk₁def]; rw [integral_div]; exact div_self hZ₁.ne'
  have int2 : ∫ s, k₁ s * ρ s ∂σ = 1 := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hk2)]
    rw [integral_div]; exact div_self hZ₂.ne'
  set u := c * Real.exp (-(f₂ b - f₁ b)) with hudef
  set v := c * Real.exp (-(f₂ a - f₁ a)) with hvdef
  have hu : 0 < u := mul_pos hc (Real.exp_pos _)
  have hρu : ∀ s, u ≤ ρ s := fun s => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (hb (Set.mem_univ s)))) hc.le
  have hρv : ∀ s, ρ s ≤ v := fun s => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (ha (Set.mem_univ s)))) hc.le
  have iK : Integrable (fun s => k₁ s) σ := integrable_cont_S' hk₁c
  have iKρ : Integrable (fun s => k₁ s * ρ s) σ := integrable_cont_S' (hk₁c.mul hρc)
  have hu1 : u ≤ 1 := by
    have : ∫ s, k₁ s * u ∂σ ≤ ∫ s, k₁ s * ρ s ∂σ :=
      integral_mono (iK.mul_const _) iKρ fun s => mul_le_mul_of_nonneg_left (hρu s) (hk₁0 s)
    rw [integral_mul_const, int1, int2, one_mul] at this; exact this
  have hv1 : 1 ≤ v := by
    have : ∫ s, k₁ s * ρ s ∂σ ≤ ∫ s, k₁ s * v ∂σ :=
      integral_mono iKρ (iK.mul_const _) fun s => mul_le_mul_of_nonneg_left (hρv s) (hk₁0 s)
    rw [integral_mul_const, int1, int2, one_mul] at this; exact this
  -- o integrando
  set X := ∫ s, |k₁ s - k₁ s * ρ s| ∂σ with hXdef
  have hgoal : ∫ s, |Real.exp (-f₁ s) / Z₁ - Real.exp (-f₂ s) / Z₂| ∂σ = X := by
    apply integral_congr_ae; exact Filter.Eventually.of_forall fun s => by
      show |Real.exp (-f₁ s) / Z₁ - Real.exp (-f₂ s) / Z₂| = |k₁ s - k₁ s * ρ s|
      rw [hk2 s]
  rw [hgoal]
  have iX : Integrable (fun s => |k₁ s - k₁ s * ρ s|) σ :=
    integrable_cont_S' (hk₁c.sub (hk₁c.mul hρc)).abs
  have hX0 : 0 ≤ X := integral_nonneg fun s => abs_nonneg _
  -- cota pela corda
  have chord : (v - u) * X ≤ 2 * (1 - u) * (v - 1) := by
    have pw : ∀ s, (v - u) * |k₁ s - k₁ s * ρ s|
        ≤ ((1 - u) * v - (v - 1) * u) * k₁ s + ((v - 1) - (1 - u)) * (k₁ s * ρ s) := by
      intro s
      have e : |k₁ s - k₁ s * ρ s| = k₁ s * |1 - ρ s| := by
        rw [← mul_one_sub, abs_mul, abs_of_nonneg (hk₁0 s)]
      rw [e]
      have h1 := hρu s; have h2 := hρv s; have h0 := hk₁0 s
      rcases le_total (ρ s) 1 with hr | hr
      · rw [abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hv1))]
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hu1))]
    have iA : Integrable (fun s => ((1 - u) * v - (v - 1) * u) * k₁ s) σ := iK.const_mul _
    have iB : Integrable (fun s => ((v - 1) - (1 - u)) * (k₁ s * ρ s)) σ := iKρ.const_mul _
    have iL : Integrable (fun s => (v - u) * |k₁ s - k₁ s * ρ s|) σ := iX.const_mul _
    have iAB : Integrable (fun s => ((1 - u) * v - (v - 1) * u) * k₁ s
        + ((v - 1) - (1 - u)) * (k₁ s * ρ s)) σ := iA.add iB
    have := integral_mono iL iAB pw
    rw [integral_const_mul, integral_add iA iB,
      integral_const_mul, integral_const_mul, int1, int2] at this
    linarith
  -- v = u y²
  set y := Real.exp (((f₂ b - f₁ b) - (f₂ a - f₁ a)) / 2) with hydef
  have hy1 : 1 ≤ y := Real.one_le_exp (div_nonneg (sub_nonneg.mpr (hb (Set.mem_univ a))) two_pos.le)
  have hvy : v = u * y ^ 2 := by
    rw [hvdef, hudef, hydef, mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hyω : y ≤ Real.exp (ω / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hosc b a) two_pos.le)
  have hT : 2 * Real.tanh (ω / 4) = 2 * ((Real.exp (ω / 2) - 1) / (Real.exp (ω / 2) + 1)) := by
    rw [← tanh_eq_ratio]; congr 2; ring
  have hY : 1 ≤ Real.exp (ω / 2) := hy1.trans hyω
  have key : 2 * (y - 1) ≤ 2 * Real.tanh (ω / 4) * (y + 1) := by
    rw [hT, mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  rcases eq_or_lt_of_le hy1 with hy | hy
  · have huv : u = v := by rw [hvy, ← hy]; ring
    have hu' : u = 1 := le_antisymm hu1 (huv ▸ hv1)
    have : X = 0 := by
      rw [hXdef]
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun s => by
        have hr : ρ s = 1 := le_antisymm (hu' ▸ huv ▸ hρv s) (hu' ▸ hρu s)
        simp [hr]
    rw [this]
    exact mul_nonneg two_pos.le (tanh_nonneg' (by linarith))
  · have hsq : (1 - u) * (v - 1) ≤ u * (y - 1) ^ 2 := by
      rw [hvy]; nlinarith [sq_nonneg (u * y - 1)]
    have hvu : v - u = u * (y - 1) * (y + 1) := by rw [hvy]; ring
    have hpos : 0 < u * (y - 1) := mul_pos hu (by linarith)
    have hy0 : 0 < y + 1 := by linarith
    have h3 : (u * (y - 1) * (y + 1)) * X ≤ 2 * (u * (y - 1) ^ 2) := by
      rw [← hvu]; linarith
    have h5 := mul_le_mul_of_nonneg_left key hpos.le
    refine le_of_mul_le_mul_right ?_ (mul_pos hpos hy0)
    nlinarith

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sharp form of `Dob.condK_infl`. -/
theorem condK_infl_tanh (σ : Measure S) [IsProbabilityMeasure σ] {V : (I → S) → ℝ}
    (hV : Continuous V) (i j : I) {ω : ℝ} (hω : 0 ≤ ω)
    (hosc : ∀ x t s s', (V (update (update x j t) i s) - V (update x i s))
      - (V (update (update x j t) i s') - V (update x i s')) ≤ ω)
    (x : I → S) (t : S) :
    ∫ s, |condK σ V i (update x j t) s - condK σ V i x s| ∂σ ≤ 2 * Real.tanh (ω / 4) := by
  have h₁ : Continuous fun s => V (update x i s) :=
    hV.comp (continuous_const.update i continuous_id)
  have h₂ : Continuous fun s => V (update (update x j t) i s) :=
    hV.comp (continuous_const.update i continuous_id)
  have := tv_tilt_tanh σ h₁ h₂ hω (hosc x t)
  simp only [condK, condZ]
  calc _ = _ := by congr 1; funext s; rw [abs_sub_comm]
    _ ≤ _ := this

end

variable {d : ℕ} {G : UGroup d}
variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- Influence of link `j` on the Wilson kernel at `i`: at most `tanh β` per shared plaquette. -/
theorem wilson_infl_tanh {β : ℝ} (hβ : 0 ≤ β) {i j : Link Site} (hji : j ≠ i)
    (x : GaugeConfig G Site) (t : G.carrier) :
    ∫ s, |wilsonK β i (update x j t) s - wilsonK β i x s| ∂(haarG G)
      ≤ 2 * (Real.tanh β * (mult i j : ℝ)) := by
  have hV := continuous_wilsonAction' (G := G) (Site := Site) β
  have hω : 0 ≤ 2 * 2 * β * (mult i j : ℝ) := by positivity
  have hosc : ∀ (x : GaugeConfig G Site) (t s s' : G.carrier),
      (wilsonAction β (update (update x j t) i s) - wilsonAction β (update x i s))
        - (wilsonAction β (update (update x j t) i s') - wilsonAction β (update x i s'))
      ≤ 2 * 2 * β * (mult i j : ℝ) := by
    intro x t s s'
    have := osc_local (I := Link Site) (S := G.carrier) (P := Plaquette Site)
      (fun p U => plaqTerm U p) plaqSupp (B := 2) hβ
      (fun p U => plaqTerm_nonneg U p) (fun p U => plaqTerm_le_two U p)
      (fun p U ℓ t h => plaqTerm_update_of_not_mem p U ℓ t h) hji x t s s'
    simpa [wilsonAction, mult] using this
  have h := condK_infl_tanh (haarG G) hV i j hω hosc x t
  have h' := tanh_nat_mul_le hβ (mult i j)
  rw [show 2 * 2 * β * (mult i j : ℝ) / 4 = (mult i j : ℝ) * β by ring] at h
  unfold wilsonK
  linarith

end YangMills.TrackC
