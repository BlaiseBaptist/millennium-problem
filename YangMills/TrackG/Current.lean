import YangMillsMassGap.G5B_Wilson

/-!
# Track G, part 6: where the O(4) stiffness argument stops for a gauge theory

In the two-dimensional O(4) model the reference-box estimate comes from the variance of a colour
current: conditional on the spins around a cell, the current has a fluctuating mean, and that
variance lowers the stiffness by `(log ℓ)/π` when the side grows by a factor `ℓ`.

The literal gauge analogue of that current is `Re tr (X U_p)` with `X` a fixed traceless matrix.
Here its mean against ANY weight invariant under gauge rotations at the base point of `p` is zero:
in particular conditional on all links that do not touch that point (`current_cond_zero`), and the
covariance of two such currents based at different sites is zero (`current_cov_zero`). So the
variance that drives the O(4) recursion vanishes at every plaquette based inside the cell.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B Matrix

noncomputable section

namespace YangMills.TrackG

local notation "G2" => UGroup.su2.carrier

/-- `diag(i, −i)`. -/
def qi : G2 := ⟨!![Complex.I, 0; 0, -Complex.I], by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- `[[0, 1], [−1, 0]]`. -/
def qj : G2 := ⟨!![0, 1; -1, 0], by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- Colour average over `1, i, j, ij`: a traceless matrix averages to zero. -/
theorem colour_average {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) (A : G2) :
    (X * (A : Matrix (Fin 2) (Fin 2) ℂ)).trace +
      (X * ((qi * A * qi⁻¹ : G2) : Matrix (Fin 2) (Fin 2) ℂ)).trace +
      (X * ((qj * A * qj⁻¹ : G2) : Matrix (Fin 2) (Fin 2) ℂ)).trace +
      (X * ((qi * qj * A * (qi * qj)⁻¹ : G2) : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  have h2 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at hX; linear_combination hX
  simp only [Submonoid.coe_mul, UGroup.coe_inv, qi, qj, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.star_apply, h2]
  simp
  ring_nf
  simp [Complex.I_sq]

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

open scoped Classical in
/-- Gauge rotation by `g` at the single site `x`. -/
def rotAt (x : Site) (g : G2) : GaugeTransformation UGroup.su2 Site := fun y => if y = x then g else 1

/-- The current of the plaquette `p` in the fixed colour direction `X`. -/
def current (X : Matrix (Fin 2) (Fin 2) ℂ) (p : Plaquette Site)
    (U : GaugeConfig UGroup.su2 Site) : ℝ :=
  (X * ((plaquetteHolonomy U p : G2) : Matrix (Fin 2) (Fin 2) ℂ)).trace.re

omit [Fintype Site] in
theorem continuous_current (X : Matrix (Fin 2) (Fin 2) ℂ) (p : Plaquette Site) :
    Continuous (current X p) :=
  Complex.continuous_re.comp
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_holonomy p))).matrix_trace)

omit [Fintype Site] in
theorem current_rot_of_ne (X : Matrix (Fin 2) (Fin 2) ℂ) {p : Plaquette Site} {x : Site}
    (h : p.site ≠ x) (g : G2) (U : GaugeConfig UGroup.su2 Site) :
    current X p (gaugeAction (rotAt x g) U) = current X p U := by
  unfold current
  rw [plaquette_gauge_covariant]
  simp [rotAt, h]

omit [Fintype Site] in
theorem current_sum {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) (p : Plaquette Site)
    (U : GaugeConfig UGroup.su2 Site) :
    current X p U + current X p (gaugeAction (rotAt p.site qi) U) +
      current X p (gaugeAction (rotAt p.site qj) U) +
      current X p (gaugeAction (rotAt p.site (qi * qj)) U) = 0 := by
  have h := congrArg Complex.re (colour_average hX (plaquetteHolonomy U p))
  unfold current
  simp only [plaquette_gauge_covariant, rotAt, if_true]
  simpa only [Complex.add_re, Complex.zero_re] using h

/-- **The current in a fixed colour frame has zero mean** against every continuous weight that is
invariant under gauge rotations at the base point of the plaquette. -/
theorem current_mean_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) (p : Plaquette Site)
    {W : GaugeConfig UGroup.su2 Site → ℝ} (hW : Continuous W)
    (hinv : ∀ g U, W (gaugeAction (rotAt p.site g) U) = W U) :
    ∫ U, current X p U * W U ∂haarConfigG UGroup.su2 (Site := Site) = 0 := by
  have hc : Continuous fun U => current X p U * W U := (continuous_current X p).mul hW
  have hga : ∀ g : GaugeTransformation UGroup.su2 Site,
      Continuous (gaugeAction g : GaugeConfig UGroup.su2 Site → _) := fun g =>
    continuous_pi fun ℓ => (continuous_const.mul (continuous_apply ℓ)).mul continuous_const
  have hi : ∀ f : GaugeConfig UGroup.su2 Site → ℝ, Continuous f →
      Integrable f (haarConfigG UGroup.su2 (Site := Site)) := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have key : ∀ g, ∫ U, current X p (gaugeAction (rotAt p.site g) U) * W U
      ∂haarConfigG UGroup.su2 (Site := Site) =
      ∫ U, current X p U * W U ∂haarConfigG UGroup.su2 (Site := Site) := fun g => by
    rw [← integral_gaugeAction (rotAt p.site g) _ hc.aestronglyMeasurable]
    simp only [hinv]
  have hig : ∀ g, Integrable (fun U => current X p (gaugeAction (rotAt p.site g) U) * W U)
      (haarConfigG UGroup.su2 (Site := Site)) := fun g =>
    hi _ (((continuous_current X p).comp (hga _)).mul hW)
  have h4 : ∫ U, (current X p U * W U + current X p (gaugeAction (rotAt p.site qi) U) * W U +
      current X p (gaugeAction (rotAt p.site qj) U) * W U +
      current X p (gaugeAction (rotAt p.site (qi * qj)) U) * W U)
      ∂haarConfigG UGroup.su2 (Site := Site) = 0 := by
    rw [← integral_zero (GaugeConfig UGroup.su2 Site) ℝ]
    congr 1
    funext U
    linear_combination W U * current_sum hX p U
  have i1 := (hi _ hc).add (hig qi)
  have i2 := i1.add (hig qj)
  have e3 := integral_add i2 (hig (qi * qj))
  have e2 := integral_add i1 (hig qj)
  have e1 := integral_add (hi _ hc) (hig qi)
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e3, e2, e1, key, key, key] at h4
  linarith

/-- **Zero conditional mean.** `φ` may be any continuous function of the links that do not touch
the base point of `p`, such as the boundary links of a cell containing it in its interior. -/
theorem current_cond_zero (β : ℝ) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (p : Plaquette Site) {φ : GaugeConfig UGroup.su2 Site → ℝ} (hφ : Continuous φ)
    (hloc : ∀ U U' : GaugeConfig UGroup.su2 Site, (∀ ℓ : Link Site, ℓ.site ≠ p.site →
      Lattice4D.shift ℓ.site ℓ.dir ≠ p.site → U ℓ = U' ℓ) → φ U = φ U') :
    ∫ U, current X p U * (φ U * boltz β U) ∂haarConfigG UGroup.su2 (Site := Site) = 0 := by
  refine current_mean_zero hX p (hφ.mul (continuous_boltz β)) fun g U => ?_
  rw [boltz_gauge, hloc _ U fun ℓ h1 h2 => by simp [gaugeAction, rotAt, h1, h2]]

/-- **Zero covariance** of two currents based at different sites. -/
theorem current_cov_zero (β : ℝ) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) {p q : Plaquette Site} (h : q.site ≠ p.site) :
    ∫ U, current X p U * (current Y q U * boltz β U) ∂haarConfigG UGroup.su2 (Site := Site) = 0 := by
  refine current_mean_zero hX p ((continuous_current Y q).mul (continuous_boltz β)) fun g U => ?_
  rw [boltz_gauge, current_rot_of_ne Y h]

end YangMills.TrackG

#print axioms YangMills.TrackG.current_cond_zero
#print axioms YangMills.TrackG.current_cov_zero
