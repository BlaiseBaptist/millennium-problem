import MassGap.Gap

/-! Energy gap from exponential decay of `⟨φ, e^{-tH} φ⟩`.

For a state `φ`, `T.euclideanDecay φ t = ∫ e^{-t p⁰} dμ_φ(p)` is the spectral form of
`⟨φ, e^{-tH} φ⟩`. Everything here is proved.

* `energyGap_of_decay`: from W0 alone, decay at rate `Δ` (constants depending on the
  state, times in any unbounded set) on a family whose closed span contains `Ω^⊥`
  gives `EnergyGap Δ`.
* `energyGap_of_connected_decay`: the same with `|⟨Ω, φ⟩|²` subtracted, so that the
  family need not be orthogonal to the vacuum.
* `EnergyGap.decay`, `EnergyGap.connected_decay`: the converses, with constant `‖φ‖²`
  and all `t ≥ 0`.
* `energyGap_iff_lightMomenta`: for `0 ≤ Δ`, the energy gap is the Lorentz-invariant
  gap `P(lightMomenta Δ) = 0`.

About the vacuum. W0 does not say that `Ω` is translation invariant or normalized; it
only says that every invariant state is a multiple of `Ω`. The first criterion holds
anyway (`energyGap_of_vanishing_on_orthogonal`): if `P(energyWindow Δ)` had rank one,
a small boost would give a second, orthogonal direction in its range. The connected
criterion does take `‖Ω‖ = 1` and invariance (W1 and W2) as hypotheses. Invariance is
really used: without it `|⟨Ω, φ⟩|²` is not the limit of `⟨φ, e^{-tH} φ⟩`, and
the connected bound can hold for trivial reasons.

Source. The boosts, the covariance of the spectral measure, the Markov-inequality
estimate and the support argument are adapted from
`YangMillsMassGap/{Spectral,Covariance,Boost,Equivalence,Decay}.lean` of
https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean (branch `main`, read
2026-12-28), whose boost construction in turn follows `YM/Mink/Boost.lean` of
https://github.com/yang-mills-group/OpenAI-YM-20261028 (Apache-2.0, see
`third_party/openai-ym`). Changed here: our `EnergyGap`, `energyWindow` and
`lightMomenta`; unbounded sets of times; W0-only treatment of the vacuum; connected
form; converses. The first source is under this license:

MIT License. Copyright (c) 2026 José Cláudio da Silva Junior

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE. -/

noncomputable section

namespace YangMills.Decay
open Real

/-! ## Time–space coordinates -/

/-- The spacetime vector with time `τ` and spatial part `s`. -/
def spacetimeMk (τ : ℝ) (s : Space) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin 3 => s j) τ)

@[simp] theorem time_spacetimeMk (τ : ℝ) (s : Space) : time (spacetimeMk τ s) = τ := by
  simp [spacetimeMk, time]

@[simp] theorem spatial_spacetimeMk (τ : ℝ) (s : Space) : spatial (spacetimeMk τ s) = s := by
  ext j
  simp [spacetimeMk, spatial]

theorem spacetime_ext {x y : Spacetime} (ht : time x = time y)
    (hs : spatial x = spatial y) : x = y := by
  ext i
  induction i using Fin.lastCases with
  | last => exact ht
  | cast j =>
    have h := congrArg (fun v : Space => v j) hs
    simpa [spatial] using h

@[simp] theorem time_add (x y : Spacetime) : time (x + y) = time x + time y := by
  simp [time]

@[simp] theorem time_smul (c : ℝ) (x : Spacetime) : time (c • x) = c * time x := by
  simp [time]

@[simp] theorem spatial_add (x y : Spacetime) : spatial (x + y) = spatial x + spatial y := by
  ext j
  simp [spatial]

@[simp] theorem spatial_smul (c : ℝ) (x : Spacetime) : spatial (c • x) = c • spatial x := by
  ext j
  simp [spatial]

/-- `⟨x, y⟩ = x⁰ y⁰ + ⟨x⃗, y⃗⟩`. -/
theorem inner_spacetime (x y : Spacetime) :
    inner ℝ x y = time x * time y + inner ℝ (spatial x) (spatial y) := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, time, spatial, timeAxis]
  ring

theorem mem_forwardCone_iff (x : Spacetime) :
    x ∈ forwardCone ↔ 0 ≤ time x ∧ 0 ≤ minkowskiSquare x := by
  unfold minkowskiSquare
  have hn := norm_nonneg (spatial x)
  constructor
  · intro h
    have h' : ‖spatial x‖ ≤ time x := h
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    show ‖spatial x‖ ≤ time x
    nlinarith

/-! ## The boost -/

/-- Component of the spatial part along `e`. -/
def along (e : Space) (x : Spacetime) : ℝ := inner ℝ (spatial x) e

theorem along_abs_le {e : Space} (he : ‖e‖ = 1) (x : Spacetime) :
    |along e x| ≤ ‖spatial x‖ := by
  have h := abs_real_inner_le_norm (spatial x) e
  rwa [he, mul_one] at h

/-- The boost along `e` with rapidity `t`, as a function. -/
def boostFun (e : Space) (t : ℝ) (x : Spacetime) : Spacetime :=
  spacetimeMk (cosh t * time x + sinh t * along e x)
    (spatial x + (sinh t * time x + (cosh t - 1) * along e x) • e)

/-- The boost along `e` with rapidity `t`. -/
def boostL (e : Space) (t : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := boostFun e t
      map_add' := fun x y => by
        apply spacetime_ext
        · simp only [boostFun, time_spacetimeMk, time_add, along, spatial_add, inner_add_left]
          ring
        · simp only [boostFun, spatial_spacetimeMk, time_add, along, spatial_add,
            inner_add_left]
          module
      map_smul' := fun c x => by
        apply spacetime_ext
        · simp only [boostFun, time_spacetimeMk, time_smul, along, spatial_smul,
            real_inner_smul_left, RingHom.id_apply]
          ring
        · simp only [boostFun, spatial_spacetimeMk, time_smul, along, spatial_smul,
            real_inner_smul_left, RingHom.id_apply]
          module }

theorem boostL_apply (e : Space) (t : ℝ) (x : Spacetime) :
    boostL e t x = boostFun e t x := rfl

theorem time_boost (e : Space) (t : ℝ) (x : Spacetime) :
    time (boostL e t x) = cosh t * time x + sinh t * along e x := by
  rw [boostL_apply, boostFun, time_spacetimeMk]

theorem spatial_boost (e : Space) (t : ℝ) (x : Spacetime) :
    spatial (boostL e t x) =
      spatial x + (sinh t * time x + (cosh t - 1) * along e x) • e := by
  rw [boostL_apply, boostFun, spatial_spacetimeMk]

theorem along_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    along e (boostL e t x) = sinh t * time x + cosh t * along e x := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [along, spatial_boost, inner_add_left, real_inner_smul_left, hee]
  unfold along
  ring

theorem boost_zero (e : Space) (x : Spacetime) : boostL e 0 x = x := by
  apply spacetime_ext
  · rw [time_boost]; simp
  · rw [spatial_boost]; simp

theorem boost_add {e : Space} (he : ‖e‖ = 1) (t s : ℝ) (x : Spacetime) :
    boostL e t (boostL e s x) = boostL e (t + s) x := by
  apply spacetime_ext
  · simp only [time_boost, along_boost he, cosh_add, sinh_add]
    ring
  · simp only [spatial_boost, time_boost, along_boost he, cosh_add, sinh_add]
    module

theorem boost_ne_zero {e : Space} (he : ‖e‖ = 1) (t : ℝ) {p : Spacetime} (hp : p ≠ 0) :
    boostL e t p ≠ 0 := by
  intro h
  apply hp
  have h' := boost_add he (-t) t p
  rw [h, map_zero, neg_add_cancel, boost_zero] at h'
  exact h'.symm

/-! ## Minkowski square and forward cone -/

theorem minkowskiSquare_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    minkowskiSquare (boostL e t x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [time_boost, spatial_boost, norm_add_sq_real, real_inner_smul_right, norm_smul, he,
    Real.norm_eq_abs, mul_one, sq_abs]
  rw [show inner ℝ (spatial x) e = along e x from rfl]
  linear_combination (time x ^ 2 - along e x ^ 2) * cosh_sq_sub_sinh_sq t

theorem boost_mem_forwardCone {e : Space} (he : ‖e‖ = 1) (t : ℝ) {x : Spacetime}
    (hx : x ∈ forwardCone) : boostL e t x ∈ forwardCone := by
  have hx' : ‖spatial x‖ ≤ time x := hx
  have hx0 := (mem_forwardCone_iff x).1 hx
  rw [mem_forwardCone_iff, minkowskiSquare_boost he, time_boost]
  refine ⟨?_, hx0.2⟩
  have hcs := cosh_sq_sub_sinh_sq t
  have hc := cosh_pos t
  have hS : |sinh t| ≤ cosh t := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hprod : |sinh t * along e x| ≤ cosh t * time x := by
    rw [abs_mul]
    exact mul_le_mul hS ((along_abs_le he x).trans hx') (abs_nonneg _) hc.le
  linarith [neg_abs_le (sinh t * along e x)]

theorem boost_mem_forwardCone_iff {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    boostL e t x ∈ forwardCone ↔ x ∈ forwardCone := by
  refine ⟨fun h => ?_, boost_mem_forwardCone he t⟩
  have h' := boost_mem_forwardCone he (-t) h
  rwa [boost_add he, neg_add_cancel, boost_zero] at h'

/-! ## Determinant -/

/-- Spatial reflection `(τ, s) ↦ (τ, -s)`. -/
def reflectL : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => spacetimeMk (time x) (-spatial x)
      map_add' := fun x y => by
        apply spacetime_ext
        · simp
        · simp
          abel
      map_smul' := fun c x => by
        apply spacetime_ext <;> simp }

theorem time_reflect (x : Spacetime) : time (reflectL x) = time x :=
  time_spacetimeMk _ _

theorem spatial_reflect (x : Spacetime) : spatial (reflectL x) = -spatial x :=
  spatial_spacetimeMk _ _

theorem reflect_reflect (x : Spacetime) : reflectL (reflectL x) = x := by
  apply spacetime_ext
  · rw [time_reflect, time_reflect]
  · rw [spatial_reflect, spatial_reflect, neg_neg]

theorem along_reflect (e : Space) (x : Spacetime) :
    along e (reflectL x) = -along e x := by
  rw [along, spatial_reflect, inner_neg_left, along]

theorem reflect_boost_reflect (e : Space) (t : ℝ) (x : Spacetime) :
    reflectL (boostL e t (reflectL x)) = boostL e (-t) x := by
  apply spacetime_ext
  · simp only [time_reflect, time_boost, along_reflect, cosh_neg, sinh_neg]
    ring
  · simp only [spatial_reflect, spatial_boost, time_reflect, along_reflect, cosh_neg, sinh_neg]
    module

/-- Determinant of the boost. -/
def boostDet (e : Space) (t : ℝ) : ℝ :=
  LinearMap.det (boostL e t : Spacetime →ₗ[ℝ] Spacetime)

theorem boostDet_add {e : Space} (he : ‖e‖ = 1) (a b : ℝ) :
    boostDet e (a + b) = boostDet e a * boostDet e b := by
  unfold boostDet
  rw [← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun x => (boost_add he a b x).symm

theorem boostDet_zero (e : Space) : boostDet e 0 = 1 := by
  unfold boostDet
  rw [show (boostL e 0 : Spacetime →ₗ[ℝ] Spacetime) = LinearMap.id from
    LinearMap.ext fun x => boost_zero e x, LinearMap.det_id]

theorem boostDet_neg (e : Space) (s : ℝ) : boostDet e (-s) = boostDet e s := by
  unfold boostDet
  have hconj : (boostL e (-s) : Spacetime →ₗ[ℝ] Spacetime) =
      (reflectL : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ (boostL e s : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ
        (reflectL : Spacetime →ₗ[ℝ] Spacetime) :=
    LinearMap.ext fun x => (reflect_boost_reflect e s x).symm
  have hRR : LinearMap.det (reflectL : Spacetime →ₗ[ℝ] Spacetime) *
      LinearMap.det (reflectL : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
    rw [← LinearMap.det_comp,
      show (reflectL : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ (reflectL : Spacetime →ₗ[ℝ] Spacetime) =
        LinearMap.id from LinearMap.ext reflect_reflect, LinearMap.det_id]
  rw [hconj, LinearMap.det_comp, LinearMap.det_comp]
  linear_combination (LinearMap.det (boostL e s : Spacetime →ₗ[ℝ] Spacetime)) * hRR

theorem det_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) :
    LinearMap.det (boostL e t : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
  have h1 : boostDet e t * boostDet e t = 1 := by
    have h := boostDet_add he t (-t)
    rw [add_neg_cancel, boostDet_zero, boostDet_neg] at h
    linarith
  have h2 : boostDet e t = boostDet e (t / 2) * boostDet e (t / 2) := by
    rw [← boostDet_add he, add_halves]
  have h3 : boostDet e t = 1 := by nlinarith [sq_nonneg (boostDet e (t / 2))]
  exact h3

/-! ## The boost as a proper Lorentz transformation -/

/-- The boost as a unit, with inverse the opposite boost. -/
def boostUnit {e : Space} (he : ‖e‖ = 1) (t : ℝ) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := boostL e t
  inv := boostL e (-t)
  val_inv := ContinuousLinearMap.ext fun x => by
    show boostL e t (boostL e (-t) x) = x
    rw [boost_add he, add_neg_cancel, boost_zero]
  inv_val := ContinuousLinearMap.ext fun x => by
    show boostL e (-t) (boostL e t x) = x
    rw [boost_add he, neg_add_cancel, boost_zero]

/-- The boost as an element of the public `ProperLorentz`. -/
def boostLorentz {e : Space} (he : ‖e‖ = 1) (t : ℝ) : ProperLorentz :=
  ⟨boostUnit he t, det_boost he t, minkowskiSquare_boost he t,
    boost_mem_forwardCone_iff he t⟩

/-- Boosts are self-adjoint for the Euclidean inner product. -/
theorem boost_adjoint {e : Space} (t : ℝ) :
    ContinuousLinearMap.adjoint (boostL e t) = boostL e t := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_spacetime, inner_spacetime, time_boost, time_boost, spatial_boost, spatial_boost,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (spatial y) e]
  unfold along
  ring

/-! ## Boosting a light momentum below the threshold -/

/-- Real-variable core: if `0 < n ≤ τ` and `τ² − n² < Δ²`, some rapidity brings
`cosh t · τ + sinh t · n` below `Δ`. -/
theorem exists_rapidity_lt {τ n Δ : ℝ} (hn : 0 < n) (hτ : n ≤ τ) (hΔ : 0 < Δ)
    (hm : τ ^ 2 - n ^ 2 < Δ ^ 2) : ∃ t : ℝ, cosh t * τ + sinh t * n < Δ := by
  have hA : 0 < τ + n := by linarith
  have hm0 : 0 ≤ τ ^ 2 - n ^ 2 := by nlinarith
  set c := (Δ ^ 2 + (τ ^ 2 - n ^ 2)) / (2 * Δ) with hc_def
  have hc : 0 < c := div_pos (by nlinarith) (by linarith)
  have hcΔ : c < Δ := by
    rw [hc_def, div_lt_iff₀ (by linarith)]
    nlinarith
  have hcm : τ ^ 2 - n ^ 2 < c * c := by
    rw [hc_def, div_mul_div_comm, lt_div_iff₀ (by nlinarith)]
    nlinarith [pow_pos (sub_pos.2 hm) 2]
  refine ⟨Real.log (c / (τ + n)), ?_⟩
  rw [cosh_eq, sinh_eq, Real.exp_neg, Real.exp_log (div_pos hc hA), inv_div]
  have e1 : c / (τ + n) * (τ + n) = c := div_mul_cancel₀ c hA.ne'
  have e2 : (τ + n) / c * (τ - n) = (τ ^ 2 - n ^ 2) / c := by
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have e3 : (τ ^ 2 - n ^ 2) / c < c := by
    rw [div_lt_iff₀ hc]
    exact hcm
  calc _ = (c / (τ + n) * (τ + n) + (τ + n) / c * (τ - n)) / 2 := by ring
    _ = (c + (τ ^ 2 - n ^ 2) / c) / 2 := by rw [e1, e2]
    _ < Δ := by linarith

/-- Every momentum in the forward cone with `p² < Δ²` is boosted to energy
below `Δ`. -/
theorem exists_boost_time_lt {Δ : ℝ} (hΔ : 0 < Δ) {p : Spacetime} (hp : p ∈ forwardCone)
    (hm : minkowskiSquare p < Δ ^ 2) :
    ∃ (e : Space) (_ : ‖e‖ = 1) (t : ℝ), time (boostL e t p) < Δ := by
  have hp' : ‖spatial p‖ ≤ time p := hp
  unfold minkowskiSquare at hm
  by_cases hs : spatial p = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, 0, ?_⟩
    rw [boost_zero]
    rw [hs, norm_zero] at hm hp'
    nlinarith
  · have hn : 0 < ‖spatial p‖ := norm_pos_iff.2 hs
    have he : ‖‖spatial p‖⁻¹ • spatial p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have ha : along (‖spatial p‖⁻¹ • spatial p) p = ‖spatial p‖ := by
      rw [along, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
    obtain ⟨t, ht⟩ := exists_rapidity_lt hn hp' hΔ hm
    exact ⟨_, he, t, by rw [time_boost, ha]; exact ht⟩

end YangMills.Decay

namespace YangMills.Decay
open MeasureTheory Set

/-! ## Spectral measures -/

section Spectral
variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

/-- Spectral projections are idempotent. -/
theorem projection_idem {A : Set Spacetime} (hA : MeasurableSet A) :
    (E.projection A).comp (E.projection A) = E.projection A := by
  rw [E.intersection hA hA, Set.inter_self]

/-- `⟨ψ, P(A) ψ⟩ = ‖P(A) ψ‖²`. -/
theorem inner_projection_self {A : Set Spacetime} (hA : MeasurableSet A)
    (ψ : H.carrier) :
    inner ℂ ψ (E.projection A ψ) = ((‖E.projection A ψ‖ ^ 2 : ℝ) : ℂ) := by
  calc inner ℂ ψ (E.projection A ψ)
      = inner ℂ ψ (E.projection A (E.projection A ψ)) := by
        rw [← ContinuousLinearMap.comp_apply, projection_idem E hA]
    _ = inner ℂ ((E.projection A).adjoint ψ) (E.projection A ψ) := by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (E.projection A ψ) (E.projection A ψ) := by
        rw [E.selfAdjoint hA]
    _ = ((‖E.projection A ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast

/-- The diagonal measure of `ψ` gives `A` the mass `‖P(A) ψ‖²`. -/
theorem diagonal_real_eq {A : Set Spacetime} (hA : MeasurableSet A)
    (ψ : H.carrier) :
    (E.diagonal ψ).real A = ‖E.projection A ψ‖ ^ 2 := by
  have h := E.diagonalIdentity hA ψ
  rw [inner_projection_self E hA ψ] at h
  exact_mod_cast h

/-- `μ_ψ(A) = 0` iff `P(A) ψ = 0`. -/
theorem diagonal_eq_zero_iff {A : Set Spacetime} (hA : MeasurableSet A) (ψ : H.carrier) :
    E.diagonal ψ A = 0 ↔ E.projection A ψ = 0 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _), diagonal_real_eq E hA,
    pow_eq_zero_iff two_ne_zero, norm_eq_zero]

end Spectral

/-! ## Poincaré covariance of the spectral measure -/

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- `Λ⁻¹` for the Lorentz part `Λ` of a symmetry, as a continuous linear map. -/
def lorentzInv (T : WightmanTheory H Labels) (g : T.poincare.Symmetry) :
    Spacetime →L[ℝ] Spacetime :=
  ((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ).val

/-- `Λ (Λ⁻¹ z) = z` for the Lorentz part of a symmetry. -/
theorem lorentz_apply_inv_apply (g : T.poincare.Symmetry) (z : Spacetime) :
    ((T.poincare.coordinates g).1.val : Spacetime →L[ℝ] Spacetime)
      (lorentzInv T g z) = z := by
  show (((T.poincare.coordinates g).1.val : Spacetime →L[ℝ] Spacetime) * lorentzInv T g) z = z
  rw [lorentzInv, Units.mul_inv]
  rfl

/-- In the symmetry group, `t(z) · g = g · t(Λ⁻¹ z)`. -/
theorem translation_mul_eq_mul_translation (g : T.poincare.Symmetry) (z : Spacetime) :
    T.poincare.pureTranslation z * g =
      g * T.poincare.pureTranslation
        (lorentzInv T g z) := by
  apply T.poincare.coordinates.injective
  obtain ⟨h1, h2⟩ := T.poincare.productCoordinates (T.poincare.pureTranslation z) g
  obtain ⟨h3, h4⟩ := T.poincare.productCoordinates g
    (T.poincare.pureTranslation
      (lorentzInv T g z))
  obtain ⟨t1, t2⟩ := T.poincare.translationCoordinates z
  obtain ⟨t3, t4⟩ := T.poincare.translationCoordinates
    (lorentzInv T g z)
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [h1, h3, t1, t3, one_mul, mul_one]
  · rw [h2, h4, t1, t2, t4, lorentz_apply_inv_apply]
    simp [add_comm]

/-- `U(t(z)) U(g) ψ = U(g) U(t(Λ⁻¹ z)) ψ`. -/
theorem onStates_translation_comm (g : T.poincare.Symmetry) (z : Spacetime)
    (ψ : H.carrier) :
    T.poincare.onStates (T.poincare.pureTranslation z) (T.poincare.onStates g ψ) =
      T.poincare.onStates g (T.poincare.onStates (T.poincare.pureTranslation
        (lorentzInv T g z)) ψ) := by
  rw [← ContinuousLinearMap.comp_apply, ← T.poincare.composition,
    translation_mul_eq_mul_translation, T.poincare.composition,
    ContinuousLinearMap.comp_apply]

/-- `⟨U(g) ψ, T(z) U(g) ψ⟩ = ⟨ψ, T(Λ⁻¹ z) ψ⟩`. -/
theorem inner_translation_onStates (g : T.poincare.Symmetry) (z : Spacetime)
    (ψ : H.carrier) :
    inner ℂ (T.poincare.onStates g ψ)
        (T.translations.operator z (T.poincare.onStates g ψ)) =
      inner ℂ ψ (T.translations.operator
        (lorentzInv T g z) ψ) := by
  rw [← T.translationCompatibility, ← T.translationCompatibility,
    onStates_translation_comm]
  let V : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(T.poincare.onStates g).toLinearMap, T.poincare.unitary g⟩
  exact V.inner_map_map _ _

/-- **Poincaré covariance of the diagonal spectral measures**, from the public
axioms: `μ_{U(g) ψ} = ((Λ⁻¹)†)_* μ_ψ`. -/
theorem diagonal_onStates (hT : T.W0) (g : T.poincare.Symmetry) (ψ : H.carrier) :
    T.energyMomentum.diagonal (T.poincare.onStates g ψ) =
      (T.energyMomentum.diagonal ψ).map (ContinuousLinearMap.adjoint
        (lorentzInv T g)) := by
  apply Measure.ext_of_charFun
  funext z
  have hR : charFun ((T.energyMomentum.diagonal ψ).map (ContinuousLinearMap.adjoint
        (lorentzInv T g))) z =
      charFun (T.energyMomentum.diagonal ψ)
        (lorentzInv T g z) := by
    rw [charFun_apply, charFun_apply,
      integral_map (ContinuousLinearMap.continuous _).aemeasurable]
    · simp only [ContinuousLinearMap.adjoint_inner_left]
    · exact (show Continuous fun y : Spacetime => Complex.exp (↑(inner ℝ y z) * Complex.I) by
        fun_prop).aestronglyMeasurable
  rw [hR, hT.spectralRepresentation, hT.spectralRepresentation, inner_translation_onStates]

/-- Some symmetry moves momenta by the given boost. -/
theorem exists_symmetry_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) :
    ∃ g : T.poincare.Symmetry,
      ContinuousLinearMap.adjoint (lorentzInv T g) = boostL e t := by
  refine ⟨T.poincare.coordinates.symm (boostLorentz he (-t), 0), ?_⟩
  have hL : lorentzInv T (T.poincare.coordinates.symm (boostLorentz he (-t), 0)) =
      boostL e t := by
    unfold lorentzInv
    rw [T.poincare.coordinates.apply_symm_apply]
    show boostL e (-(-t)) = boostL e t
    rw [neg_neg]
  rw [hL, boost_adjoint]

end YangMills.Decay

namespace YangMills
open MeasureTheory Measure Set Filter Topology Decay
open scoped InnerProductSpace

/-! ## Decay of Laplace transforms -/

/-- `f t ≤ A e^{-Δ t}` for some `A` and all `t` in some unbounded set of positive times. -/
def DecaysAtRate (f : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ (A : ℝ) (I : Set ℝ), I ⊆ Ioi 0 ∧ ¬ BddAbove I ∧ ∀ t ∈ I, f t ≤ A * Real.exp (-(Δ * t))

namespace Decay

theorem integrable_exp_neg_time {μ : Measure Spacetime} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, 0 ≤ time p) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : Spacetime => Real.exp (-(t * time p))) μ := by
  have hcont : Continuous fun p : Spacetime => Real.exp (-(t * time p)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_time).neg
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (hμ.mono fun p hp => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  linarith [mul_nonneg ht hp]

/-- A finite measure on `p⁰ ≥ 0` whose Laplace transform in `p⁰` decays at rate `Δ`
gives no mass to `p⁰ < Δ`. -/
theorem measure_time_lt_eq_zero {μ : Measure Spacetime} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, 0 ≤ time p) {Δ : ℝ}
    (h : DecaysAtRate (fun t => ∫ p, Real.exp (-(t * time p)) ∂μ) Δ) :
    μ {p | time p < Δ} = 0 := by
  obtain ⟨A, I, hI, hunb, hA⟩ := h
  have hE : ∀ c < Δ, μ {p | time p ≤ c} = 0 := by
    intro c hc
    have hbound : ∀ t ∈ I, μ.real {p | time p ≤ c} ≤ A * Real.exp (-((Δ - c) * t)) := by
      intro t htI
      have ht : 0 < t := hI htI
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (Eventually.of_forall fun p => (Real.exp_pos (-(t * time p))).le)
        (integrable_exp_neg_time hμ ht.le) (Real.exp (-(t * c)))
      have hsub : {p : Spacetime | time p ≤ c} ⊆
          {p | Real.exp (-(t * c)) ≤ Real.exp (-(t * time p))} := fun p hp =>
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hp ht.le))
      have hexp : Real.exp (-(Δ * t)) =
          Real.exp (-(t * c)) * Real.exp (-((Δ - c) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos := Real.exp_pos (-(t * c))
      refine le_of_mul_le_mul_left ?_ hpos
      calc _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le
        _ ≤ _ := hm
        _ ≤ _ := hA t htI
        _ = _ := by rw [hexp]; ring
    have hlim : Tendsto (fun t : ℝ => A * Real.exp (-((Δ - c) * t))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 hc))).const_mul A
    have hle : μ.real {p | time p ≤ c} ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
      obtain ⟨t, htI, ht⟩ := not_bddAbove_iff.1 hunb N
      linarith [hbound t htI, hN t ht.le]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm hle measureReal_nonneg)
  refine measure_mono_null (fun p hp => ?_)
    (measure_iUnion_null fun n : ℕ => hE (Δ - 1 / ((n : ℝ) + 1))
      (sub_lt_self _ (by positivity)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show time p < Δ from hp))
  exact mem_iUnion.2 ⟨n, by simp only [mem_setOf_eq]; linarith⟩

end Decay

namespace WightmanTheory
variable {H : HilbertSpace} {L : FieldLabels}

/-- `⟨φ, e^{-tH} φ⟩`, written through the joint spectral measure. -/
def euclideanDecay (T : WightmanTheory H L) (φ : H.carrier) (t : ℝ) : ℝ :=
  ∫ p, Real.exp (-(t * time p)) ∂(T.energyMomentum.diagonal φ)

variable {T : WightmanTheory H L}

theorem ae_mem_forwardCone (w : T.W0) (φ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal φ), p ∈ forwardCone :=
  T.energyMomentum.diagonal_eq_zero measurableSet_forwardCone.compl w.positiveEnergy φ

theorem ae_time_nonneg (w : T.W0) (φ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal φ), 0 ≤ time p :=
  (ae_mem_forwardCone w φ).mono fun p hp => (norm_nonneg (spatial p)).trans hp

/-! ## Decay kills the spectral projection -/

/-- Decay of one state at rate `Δ` puts it in the kernel of `P(energyWindow Δ)`. -/
theorem projection_energyWindow_eq_zero_of_decay (w : T.W0) {Δ : ℝ} {φ : H.carrier}
    (h : DecaysAtRate (T.euclideanDecay φ) Δ) :
    T.energyMomentum.projection (energyWindow Δ) φ = 0 :=
  (diagonal_eq_zero_iff _ (measurableSet_energyWindow Δ) φ).1
    (measure_mono_null (fun _ hp => hp.2) (measure_time_lt_eq_zero (ae_time_nonneg w φ) h))

/-- If `P(energyWindow Δ)` vanishes on the orthogonal complement of the vacuum it is
zero. W0 suffices: neither invariance nor normalization of the vacuum is used. -/
theorem energyGap_of_vanishing_on_orthogonal (w : T.W0) {Δ : ℝ}
    (h : ∀ φ : H.carrier, ⟪T.fields.vacuum.1, φ⟫_ℂ = 0 →
      T.energyMomentum.projection (energyWindow Δ) φ = 0) : T.EnergyGap Δ := by
  set E := T.energyMomentum with hEdef
  have hW := measurableSet_energyWindow Δ
  set v := E.projection (energyWindow Δ) T.fields.vacuum.1 with hv
  have hrange : ∀ ψ, ∃ c : ℂ, E.projection (energyWindow Δ) ψ = c • v := by
    intro ψ
    by_cases h0 : T.fields.vacuum.1 = 0
    · exact ⟨0, by rw [zero_smul]; exact h ψ (by rw [h0, inner_zero_left])⟩
    · refine ⟨⟪T.fields.vacuum.1, ψ⟫_ℂ / ⟪T.fields.vacuum.1, T.fields.vacuum.1⟫_ℂ, ?_⟩
      have h1 := h (ψ - (⟪T.fields.vacuum.1, ψ⟫_ℂ / ⟪T.fields.vacuum.1, T.fields.vacuum.1⟫_ℂ) • T.fields.vacuum.1) (by
        rw [inner_sub_right, inner_smul_right,
          div_mul_cancel₀ _ (inner_self_ne_zero.2 h0), sub_self])
      rwa [map_sub, map_smul, sub_eq_zero] at h1
  by_contra hne
  have hv0 : v ≠ 0 := fun h0 => hne (ContinuousLinearMap.ext fun ψ => by
    obtain ⟨c, hc⟩ := hrange ψ
    rw [hc, h0, smul_zero]; rfl)
  -- a point of the support of `μ_v` inside the window
  have hout : E.diagonal v (energyWindow Δ)ᶜ = 0 := by
    rw [diagonal_eq_zero_iff _ hW.compl, hv, ← ContinuousLinearMap.comp_apply,
      E.intersection hW.compl hW, compl_inter_self, E.empty]
    rfl
  obtain ⟨p, hpW, hps⟩ : ∃ p ∈ energyWindow Δ, p ∈ (E.diagonal v).support := by
    by_contra hcon
    push Not at hcon
    have h1 : E.diagonal v univ = 0 := by
      rw [← union_compl_self (energyWindow Δ)]
      exact measure_union_null (measure_mono_null (fun p hp => hcon p hp)
        measure_compl_support) hout
    rw [diagonal_eq_zero_iff _ MeasurableSet.univ, E.univ] at h1
    exact hv0 h1
  -- a small boost moving `p` inside the window
  obtain ⟨e, he⟩ : ∃ e : Space, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨t, htW, htne⟩ : ∃ t, boostL e t p ∈ energyWindow Δ ∧
      time (boostL e t p) ≠ time p := by
    have hc : Continuous fun t => time (boostL e t p) := by
      simp only [time_boost]
      exact (Real.continuous_cosh.mul continuous_const).add
        (Real.continuous_sinh.mul continuous_const)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), time (boostL e t p) ∈ Ioo 0 Δ :=
      hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
        show time (boostL e 0 p) ∈ Ioo 0 Δ
        rw [boost_zero]; exact hpW))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have h2 := hball (y := -(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
    by_cases h3 : time (boostL e (ε / 2) p) = time p
    · refine ⟨_, h2, fun h4 => ?_⟩
      have h5 : 1 < Real.cosh (ε / 2) := Real.one_lt_cosh.2 (half_pos hε).ne'
      rw [time_boost] at h3 h4
      rw [Real.cosh_neg, Real.sinh_neg] at h4
      nlinarith [hpW.1]
    · exact ⟨_, h1, h3⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hdisj⟩ := t2_separation htne.symm
  have hWo : IsOpen (energyWindow Δ) :=
    (isOpen_lt continuous_const continuous_time).inter
      (isOpen_lt continuous_time continuous_const)
  have hN₁ : IsOpen (time ⁻¹' U₁) := hU₁.preimage continuous_time
  have hN₂ : IsOpen (energyWindow Δ ∩ time ⁻¹' U₂) := hWo.inter (hU₂.preimage continuous_time)
  obtain ⟨g, hg⟩ := exists_symmetry_boost (T := T) he t
  set u := E.projection (energyWindow Δ ∩ time ⁻¹' U₂) (T.poincare.onStates g v) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [hu, ← diagonal_eq_zero_iff _ hN₂.measurableSet, hEdef, diagonal_onStates w, hg,
      Measure.map_apply (boostL e t).continuous.measurable hN₂.measurableSet] at h0
    exact ((Measure.mem_support_iff_forall p).1 hps _
      ((hN₂.preimage (boostL e t).continuous).mem_nhds ⟨htW, hp₂⟩)).ne' h0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, u = c • v := by
    obtain ⟨c, hc⟩ := hrange u
    refine ⟨c, ?_⟩
    rw [← hc, hu, ← ContinuousLinearMap.comp_apply (E.projection (energyWindow Δ)),
      E.intersection hW hN₂.measurableSet, ← inter_assoc, inter_self]
  have hc0 : c ≠ 0 := by rintro rfl; exact hu0 (by rw [hc, zero_smul])
  have h1 : E.projection (time ⁻¹' U₁) u = 0 := by
    rw [hu, ← ContinuousLinearMap.comp_apply,
      E.intersection hN₁.measurableSet hN₂.measurableSet,
      show time ⁻¹' U₁ ∩ (energyWindow Δ ∩ time ⁻¹' U₂) = ∅ from
        eq_empty_of_forall_notMem fun q hq => disjoint_left.1 hdisj hq.1 hq.2.2, E.empty]
    rfl
  rw [hc, map_smul, smul_eq_zero_iff_right hc0, ← diagonal_eq_zero_iff _ hN₁.measurableSet] at h1
  exact ((Measure.mem_support_iff_forall p).1 hps _ (hN₁.mem_nhds hp₁)).ne' h1

theorem energyGap_of_vanishing_on_total (w : T.W0) {Δ : ℝ} {S : Set H.carrier}
    (hS : (ℂ ∙ T.fields.vacuum.1)ᗮ ≤ (Submodule.span ℂ S).topologicalClosure)
    (h : ∀ φ ∈ S, T.energyMomentum.projection (energyWindow Δ) φ = 0) : T.EnergyGap Δ := by
  refine energyGap_of_vanishing_on_orthogonal w fun φ hφ => ?_
  have hle : (Submodule.span ℂ S).topologicalClosure ≤
      LinearMap.ker (T.energyMomentum.projection (energyWindow Δ)).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h)
      (isClosed_eq (T.energyMomentum.projection _).continuous continuous_const)
  exact hle (hS (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hφ))

/-- **Decay on a total family gives the energy gap**, from W0 alone. The closed span of
`S` contains the orthogonal complement of the vacuum and each state of `S` decays at
rate `Δ` along some unbounded set of times. States of `S` are not asked to be orthogonal
to the vacuum: for `Δ > 0` and an invariant vacuum, decay forces it
(`inner_vacuum_eq_zero_of_decay`). -/
theorem energyGap_of_decay (w : T.W0) {Δ : ℝ} {S : Set H.carrier}
    (hS : (ℂ ∙ T.fields.vacuum.1)ᗮ ≤ (Submodule.span ℂ S).topologicalClosure)
    (hdecay : ∀ φ ∈ S, DecaysAtRate (T.euclideanDecay φ) Δ) : T.EnergyGap Δ :=
  energyGap_of_vanishing_on_total w hS fun φ hφ =>
    projection_energyWindow_eq_zero_of_decay w (hdecay φ hφ)

/-! ## The vacuum component -/

theorem W2.translation_vacuum (w : T.W2) (x : Spacetime) :
    T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
  rw [← T.translationCompatibility]; exact w.vacuumInvariant _

/-- An invariant vacuum has all its spectral mass at zero momentum. -/
theorem projection_vacuum (w : T.W0) (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1)
    {A : Set Spacetime} (hA : MeasurableSet A) (h0 : (0 : Spacetime) ∉ A) :
    T.energyMomentum.projection A T.fields.vacuum.1 = 0 := by
  have hd : T.energyMomentum.diagonal T.fields.vacuum.1 = (ENNReal.ofReal (‖T.fields.vacuum.1‖ ^ 2)) • Measure.dirac 0 := by
    have : IsFiniteMeasure ((ENNReal.ofReal (‖T.fields.vacuum.1‖ ^ 2)) • Measure.dirac (0 : Spacetime)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    apply Measure.ext_of_charFun
    funext x
    rw [w.spectralRepresentation, hinv, inner_self_eq_norm_sq_to_K, charFun_apply,
      integral_smul_measure, integral_dirac]
    simp
  rw [← diagonal_eq_zero_iff _ hA, hd]
  simp [Measure.dirac_apply' _ hA, h0]

/-- The spectral measure splits into the vacuum part, a point mass at zero, and the
measure of the part orthogonal to the vacuum. -/
theorem diagonal_eq_add_vacuum (w : T.W0) (hn : ‖T.fields.vacuum.1‖ = 1)
    (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1) (φ : H.carrier) :
    T.energyMomentum.diagonal φ =
      T.energyMomentum.diagonal (φ - ⟪T.fields.vacuum.1, φ⟫_ℂ • T.fields.vacuum.1) +
        (ENNReal.ofReal (‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2)) • Measure.dirac 0 := by
  set c := ⟪T.fields.vacuum.1, φ⟫_ℂ with hc
  set χ := φ - c • T.fields.vacuum.1 with hχ
  have hvv : ⟪T.fields.vacuum.1, T.fields.vacuum.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  have h1 : ⟪T.fields.vacuum.1, χ⟫_ℂ = 0 := by
    rw [hχ, inner_sub_right, inner_smul_right, hvv, mul_one, ← hc, sub_self]
  have h1' : ⟪χ, T.fields.vacuum.1⟫_ℂ = 0 := inner_eq_zero_symm.1 h1
  have h2 : ∀ x, ⟪T.fields.vacuum.1, T.translations.operator x χ⟫_ℂ = 0 := fun x => by
    let V : H.carrier →ₗᵢ[ℂ] H.carrier :=
      ⟨(T.translations.operator x).toLinearMap, T.translations.unitary x⟩
    have h3 : ⟪T.translations.operator x T.fields.vacuum.1, T.translations.operator x χ⟫_ℂ = ⟪T.fields.vacuum.1, χ⟫_ℂ :=
      V.inner_map_map _ _
    rwa [hinv, h1] at h3
  have : IsFiniteMeasure ((ENNReal.ofReal (‖c‖ ^ 2)) • Measure.dirac (0 : Spacetime)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hφ : φ = χ + c • T.fields.vacuum.1 := by rw [hχ, sub_add_cancel]
  apply Measure.ext_of_charFun
  funext x
  have hint : ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ],
      Integrable (fun y : Spacetime => Complex.exp (⟪y, x⟫_ℝ * Complex.I)) μ := fun μ _ =>
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y => by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply (μ := _ + _), integral_add_measure (hint _) (hint _), ← charFun_apply,
    w.spectralRepresentation, w.spectralRepresentation, integral_smul_measure, integral_dirac]
  conv_lhs => rw [hφ]
  rw [map_add, map_smul, hinv, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h1', h2, hvv]
  have h4 := Complex.conj_mul' c
  simp [h4]

/-- `⟨φ, e^{-tH} φ⟩ = |⟨Ω, φ⟩|² + ⟨χ, e^{-tH} χ⟩`, with `χ` the part of `φ` orthogonal to
the vacuum. -/
theorem euclideanDecay_eq_add_vacuum (w : T.W0) (hn : ‖T.fields.vacuum.1‖ = 1)
    (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1) (φ : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    T.euclideanDecay φ t =
      ‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2 + T.euclideanDecay (φ - ⟪T.fields.vacuum.1, φ⟫_ℂ • T.fields.vacuum.1) t := by
  have : IsFiniteMeasure
      ((ENNReal.ofReal (‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2)) • Measure.dirac (0 : Spacetime)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hdirac : Integrable (fun p : Spacetime => Real.exp (-(t * time p)))
      ((ENNReal.ofReal (‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2)) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold euclideanDecay
  rw [diagonal_eq_add_vacuum w hn hinv φ,
    integral_add_measure (integrable_exp_neg_time (ae_time_nonneg w _) ht) hdirac,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), add_comm]
  simp [time]

/-- With an invariant normalized vacuum, a state decaying at a positive rate is
orthogonal to the vacuum. -/
theorem inner_vacuum_eq_zero_of_decay (w : T.W0) (hn : ‖T.fields.vacuum.1‖ = 1)
    (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1) {Δ : ℝ} (hΔ : 0 < Δ) {φ : H.carrier}
    (h : DecaysAtRate (T.euclideanDecay φ) Δ) : ⟪T.fields.vacuum.1, φ⟫_ℂ = 0 := by
  have h0 := measure_time_lt_eq_zero (ae_time_nonneg w φ) h
  rw [diagonal_eq_add_vacuum w hn hinv φ, Measure.add_apply, add_eq_zero] at h0
  have h1 := h0.2
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem (by simpa [time] using hΔ)] at h1
  simpa using h1

/-- **Connected form.** The vacuum is normalized and translation invariant, the closed
span of `S` contains its orthogonal complement (for example `S` is total), and for each
`φ ∈ S` the connected function `⟨φ, e^{-tH} φ⟩ - |⟨Ω, φ⟩|²` decays at rate `Δ`. -/
theorem energyGap_of_connected_decay (w : T.W0) (hn : ‖T.fields.vacuum.1‖ = 1)
    (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1) {Δ : ℝ} {S : Set H.carrier}
    (hS : (ℂ ∙ T.fields.vacuum.1)ᗮ ≤ (Submodule.span ℂ S).topologicalClosure)
    (hdecay : ∀ φ ∈ S,
      DecaysAtRate (fun t => T.euclideanDecay φ t - ‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2) Δ) :
    T.EnergyGap Δ := by
  refine energyGap_of_vanishing_on_total w hS fun φ hφ => ?_
  obtain ⟨A, I, hI, hunb, hA⟩ := hdecay φ hφ
  have h1 := projection_energyWindow_eq_zero_of_decay w (φ := φ - ⟪T.fields.vacuum.1, φ⟫_ℂ • T.fields.vacuum.1) (Δ := Δ)
    ⟨A, I, hI, hunb, fun t ht => by
      have h2 := hA t ht
      simp only [euclideanDecay_eq_add_vacuum w hn hinv φ (le_of_lt (hI ht))] at h2
      linarith⟩
  rwa [map_sub, map_smul, projection_vacuum w hinv (measurableSet_energyWindow Δ)
    (fun h => lt_irrefl (0 : ℝ) (by simpa [time] using h.1)), smul_zero, sub_zero] at h1

/-- The connected form for a theory satisfying the Wightman axioms. -/
theorem Axioms.energyGap_of_connected_decay (ax : T.Axioms) {Δ : ℝ} {S : Set H.carrier}
    (hS : (ℂ ∙ T.fields.vacuum.1)ᗮ ≤ (Submodule.span ℂ S).topologicalClosure)
    (hdecay : ∀ φ ∈ S,
      DecaysAtRate (fun t => T.euclideanDecay φ t - ‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2) Δ) :
    T.EnergyGap Δ :=
  WightmanTheory.energyGap_of_connected_decay ax.w0 ax.w1.domain.normalizedVacuum
    ax.w2.translation_vacuum hS hdecay

/-! ## Converse -/

/-- A state orthogonal to the vacuum has no spectral mass at zero momentum (W0 only). -/
theorem projection_singleton_zero (w : T.W0) {φ : H.carrier} (hφ : ⟪T.fields.vacuum.1, φ⟫_ℂ = 0) :
    T.energyMomentum.projection {0} φ = 0 := by
  set E := T.energyMomentum with hE
  have h0 := measurableSet_singleton (0 : Spacetime)
  set ψ := E.projection {0} φ with hψ
  have hae : ∀ᵐ p ∂(E.diagonal ψ), p = 0 := by
    have : E.diagonal ψ {0}ᶜ = 0 := by
      rw [diagonal_eq_zero_iff _ h0.compl, hψ, ← ContinuousLinearMap.comp_apply,
        E.intersection h0.compl h0, compl_inter_self, E.empty]
      rfl
    exact this
  have hinv : ∀ x, T.translations.operator x ψ = ψ := fun x => by
    have h1 : ⟪ψ, T.translations.operator x ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      have h2 : charFun (E.diagonal ψ) x = charFun (E.diagonal ψ) 0 := by
        rw [charFun_apply, charFun_apply]
        exact integral_congr_ae (hae.mono fun p hp => by simp [hp])
      rw [← w.spectralRepresentation, ← hE, h2, hE, w.spectralRepresentation,
        T.translations.identity]
      rfl
    have h2 := @norm_sub_sq ℂ _ _ _ _ (T.translations.operator x ψ) ψ
    have h3 : RCLike.re ⟪T.translations.operator x ψ, ψ⟫_ℂ = ‖ψ‖ ^ 2 := by
      rw [inner_re_symm, h1]
      exact (norm_sq_eq_re_inner ψ).symm
    have h4 : ‖T.translations.operator x ψ - ψ‖ ^ 2 = 0 := by
      rw [h2, h3, T.translations.unitary]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  obtain ⟨c, hc⟩ := w.uniqueVacuum ψ hinv
  have h5 := inner_projection_self E h0 φ
  rw [← hψ, ← hc, inner_smul_right, inner_eq_zero_symm.1 hφ, mul_zero, hc] at h5
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by exact_mod_cast h5.symm))

/-- **Converse.** Under an energy gap `Δ`, every state orthogonal to the vacuum decays at
rate `Δ`, with constant `‖φ‖²`, at all nonnegative times. -/
theorem EnergyGap.decay (w : T.W0) {Δ : ℝ} (h : T.EnergyGap Δ) {φ : H.carrier}
    (hφ : ⟪T.fields.vacuum.1, φ⟫_ℂ = 0) {t : ℝ} (ht : 0 ≤ t) :
    T.euclideanDecay φ t ≤ ‖φ‖ ^ 2 * Real.exp (-(Δ * t)) := by
  have h0 : ∀ᵐ p ∂(T.energyMomentum.diagonal φ), p ≠ 0 := by
    have := (diagonal_eq_zero_iff T.energyMomentum (measurableSet_singleton 0) φ).2
      (projection_singleton_zero w hφ)
    simpa [ae_iff] using this
  have hW : ∀ᵐ p ∂(T.energyMomentum.diagonal φ), p ∉ energyWindow Δ := by
    have := T.energyMomentum.diagonal_eq_zero (measurableSet_energyWindow Δ) h φ
    simpa [ae_iff] using this
  have hmass : (T.energyMomentum.diagonal φ).real univ = ‖φ‖ ^ 2 := by
    rw [diagonal_real_eq _ MeasurableSet.univ, T.energyMomentum.univ]; rfl
  calc T.euclideanDecay φ t
      ≤ ∫ _, Real.exp (-(Δ * t)) ∂(T.energyMomentum.diagonal φ) := by
        refine integral_mono_ae (integrable_exp_neg_time (ae_time_nonneg w φ) ht)
          (integrable_const _) ?_
        filter_upwards [h0, hW, ae_mem_forwardCone w φ] with p hp0 hpW hpC
        have hpos : 0 < time p := by
          by_contra hn
          exact hp0 (eq_zero_of_mem_forwardCone hpC hn)
        have hle : Δ ≤ time p := not_lt.1 fun hlt => hpW ⟨hpos, hlt⟩
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = ‖φ‖ ^ 2 * Real.exp (-(Δ * t)) := by rw [integral_const, hmass, smul_eq_mul]

/-- Converse, connected form, for an arbitrary state. -/
theorem EnergyGap.connected_decay (w : T.W0) (hn : ‖T.fields.vacuum.1‖ = 1)
    (hinv : ∀ x, T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1) {Δ : ℝ} (h : T.EnergyGap Δ)
    (φ : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    T.euclideanDecay φ t - ‖⟪T.fields.vacuum.1, φ⟫_ℂ‖ ^ 2 ≤
      ‖φ - ⟪T.fields.vacuum.1, φ⟫_ℂ • T.fields.vacuum.1‖ ^ 2 * Real.exp (-(Δ * t)) := by
  rw [euclideanDecay_eq_add_vacuum w hn hinv φ ht, add_sub_cancel_left]
  refine h.decay w ?_ ht
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

theorem decaysAtRate_of_forall {f : ℝ → ℝ} {Δ A : ℝ}
    (h : ∀ t, 0 ≤ t → f t ≤ A * Real.exp (-(Δ * t))) : DecaysAtRate f Δ :=
  ⟨A, Ioi 0, Subset.rfl, not_bddAbove_Ioi 0, fun t ht => h t (le_of_lt ht)⟩

/-- The criterion is sharp: the gap is exactly decay on the complement of the vacuum. -/
theorem energyGap_iff_decay (w : T.W0) (Δ : ℝ) :
    T.EnergyGap Δ ↔ ∀ φ : H.carrier, ⟪T.fields.vacuum.1, φ⟫_ℂ = 0 → DecaysAtRate (T.euclideanDecay φ) Δ :=
  ⟨fun h _ hφ => decaysAtRate_of_forall fun _ ht => h.decay w hφ ht,
    fun h => energyGap_of_vanishing_on_orthogonal w fun φ hφ =>
      projection_energyWindow_eq_zero_of_decay w (h φ hφ)⟩

/-! ## The Lorentz-invariant gap -/

/-- An energy gap excludes all nonzero momenta of mass below `Δ`. The Poincaré action is
part of the data of `T`; W0 is the only axiom used. -/
theorem EnergyGap.lightMomenta (w : T.W0) {Δ : ℝ} (hΔ : 0 ≤ Δ) (h : T.EnergyGap Δ) :
    T.energyMomentum.projection (lightMomenta Δ) = 0 := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  refine (diagonal_eq_zero_iff _ (measurableSet_lightMomenta Δ) ψ).1 ?_
  refine measure_mono_null (fun p hp => ?_)
    (measure_union_null (ae_mem_forwardCone w ψ)
      (measure_compl_support (μ := T.energyMomentum.diagonal ψ)))
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  have hpc : p ∈ forwardCone := not_not.1 hcon.1
  have hps : p ∈ (T.energyMomentum.diagonal ψ).support := not_not.1 hcon.2
  have hpos : 0 < Δ := hΔ.lt_of_ne fun h0 => by
    have h1 := hp.2
    rw [← h0] at h1
    linarith [((mem_forwardCone_iff p).1 hpc).2]
  obtain ⟨e, he, t, hlow⟩ := exists_boost_time_lt hpos hpc hp.2
  obtain ⟨g, hg⟩ := exists_symmetry_boost (T := T) he t
  have hzero := T.energyMomentum.diagonal_eq_zero (measurableSet_energyWindow Δ) h
    (T.poincare.onStates g ψ)
  rw [diagonal_onStates w g ψ, hg,
    Measure.map_apply (boostL e t).continuous.measurable (measurableSet_energyWindow Δ)] at hzero
  have hmem : p ∈ boostL e t ⁻¹' energyWindow Δ := by
    refine ⟨?_, hlow⟩
    by_contra hn
    exact boost_ne_zero he t hp.1
      (eq_zero_of_mem_forwardCone (boost_mem_forwardCone he t hpc) hn)
  have hopen : IsOpen (energyWindow Δ) :=
    (isOpen_lt continuous_const continuous_time).inter
      (isOpen_lt continuous_time continuous_const)
  exact ((Measure.mem_support_iff_forall p).1 hps _
    ((hopen.preimage (boostL e t).continuous).mem_nhds hmem)).ne' hzero

/-- **Energy gap ⇔ mass gap.** `0 ≤ Δ` is needed because `lightMomenta Δ` depends only on
`Δ²`, while `EnergyGap Δ` is trivial for `Δ ≤ 0`. -/
theorem energyGap_iff_lightMomenta (w : T.W0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    T.EnergyGap Δ ↔ T.energyMomentum.projection (lightMomenta Δ) = 0 :=
  ⟨EnergyGap.lightMomenta w hΔ, energyGap_of_lightMomenta⟩

/-- The same for either sign of `m`. -/
theorem lightMomenta_iff_energyGap_abs (w : T.W0) (m : ℝ) :
    T.energyMomentum.projection (lightMomenta m) = 0 ↔ T.EnergyGap |m| := by
  rw [energyGap_iff_lightMomenta w (abs_nonneg m)]
  simp only [YangMills.lightMomenta, sq_abs]

end WightmanTheory
end YangMills

#print axioms YangMills.WightmanTheory.energyGap_of_decay
#print axioms YangMills.WightmanTheory.energyGap_of_connected_decay
#print axioms YangMills.WightmanTheory.Axioms.energyGap_of_connected_decay
#print axioms YangMills.WightmanTheory.EnergyGap.decay
#print axioms YangMills.WightmanTheory.EnergyGap.connected_decay
#print axioms YangMills.WightmanTheory.energyGap_iff_decay
#print axioms YangMills.WightmanTheory.energyGap_iff_lightMomenta
#print axioms YangMills.WightmanTheory.lightMomenta_iff_energyGap_abs
