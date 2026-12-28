import YangMills.TrackG.Current

/-!
# Track RM, part 1: the contact term of a link shift in a fixed colour frame

Shift every link `ℓ` of an SU(2) lattice gauge field by `exp (t F ℓ a)`, with `a = diag(i, -i)` fixed
and `F` real. Let `X` be the derivative of the Wilson action. On every periodic box with side at
least 2, at every `β ≥ 0`,

`⟨X²⟩ = β ∑_p ⟨½ tr U_p⟩ ((F₁ - F₄)² + F₂² + F₃²)`   (`score_sq`),

where links 1 and 4 of `p` start at the base point of `p`. For spins the same computation gives the
square of the gradient of `F`, which is small for slow `F`. Here it is at least
`3 β u ∑ F²` if every `⟨½ tr U_p⟩ ≥ u ≥ 0` (`score_sq_ge`). So the gradient estimate of the O(n) proof
is false for every slow `F`, and not only unproved.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B Matrix
open YangMills.TrackG

noncomputable section

namespace YangMills.TrackRM

local notation "G2" => UGroup.su2.carrier

/-! ## Second-order Ward identity for an action that is a finite sum `∑ φ_n(t) T_n(x)` -/

section Ward

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]

theorem integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- If `∫ exp (-s_t)` does not depend on `t`, then `∫ (s')² e^{-s} = ∫ s'' e^{-s}` at `t = 0`. -/
theorem ward_second (φ φ' φ'' : ι → ℝ → ℝ) (T : ι → X → ℝ) (c : ℝ)
    (h1 : ∀ n t, HasDerivAt (φ n) (φ' n t) t) (h2 : ∀ n t, HasDerivAt (φ' n) (φ'' n t) t)
    (h3 : ∀ n, Continuous (φ'' n)) (hT : ∀ n, Continuous (T n)) (Z : ℝ)
    (hZ : ∀ t, ∫ x, Real.exp (-(c + ∑ n, φ n t * T n x)) ∂μ = Z) :
    ∫ x, (∑ n, φ' n 0 * T n x) ^ 2 * Real.exp (-(c + ∑ n, φ n 0 * T n x)) ∂μ =
      ∑ n, φ'' n 0 * ∫ x, T n x * Real.exp (-(c + ∑ n, φ n 0 * T n x)) ∂μ := by
  have c0 : ∀ n, Continuous (φ n) := fun n =>
    continuous_iff_continuousAt.2 fun t => (h1 n t).continuousAt
  have c1 : ∀ n, Continuous (φ' n) := fun n =>
    continuous_iff_continuousAt.2 fun t => (h2 n t).continuousAt
  set E : ℝ → X → ℝ := fun t x => Real.exp (-(c + ∑ n, φ n t * T n x)) with hE
  set A : ℝ → X → ℝ := fun t x => ∑ n, φ' n t * T n x with hA
  set B : ℝ → X → ℝ := fun t x => ∑ n, φ'' n t * T n x with hB
  have cE : Continuous fun q : ℝ × X => E q.1 q.2 := by
    simp only [hE]; fun_prop
  have cA : Continuous fun q : ℝ × X => A q.1 q.2 := by
    simp only [hA]; fun_prop
  have cB : Continuous fun q : ℝ × X => B q.1 q.2 := by
    simp only [hB]; fun_prop
  have dE : ∀ t x, HasDerivAt (fun s => E s x) (-(A t x) * E t x) t := fun t x => by
    have h := ((HasDerivAt.fun_sum (u := Finset.univ) fun n _ =>
      (h1 n t).mul_const (T n x)).const_add c).fun_neg.exp
    simp only [hE, hA]
    convert h using 1
    exact mul_comm _ _
  have dA : ∀ t x, HasDerivAt (fun s => A s x) (B t x) t := fun t x =>
    HasDerivAt.fun_sum (u := Finset.univ) fun n _ => (h2 n t).mul_const (T n x)
  have dF : ∀ t x, HasDerivAt (fun s => -(A s x) * E s x) ((A t x ^ 2 - B t x) * E t x) t :=
    fun t x => by
      refine ((dA t x).fun_neg.fun_mul (dE t x)).congr_deriv ?_
      ring
  -- differentiation under the integral, on `|t| ≤ 1`
  have under : ∀ (f g : ℝ → X → ℝ), (Continuous fun q : ℝ × X => f q.1 q.2) →
      (Continuous fun q : ℝ × X => g q.1 q.2) → (∀ t x, HasDerivAt (fun s => f s x) (g t x) t) →
      ∀ t, HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, g t x ∂μ) t := by
    intro f g cf cg hfg t
    obtain ⟨C, hC⟩ := (((isCompact_closedBall t 1).prod (isCompact_univ (X := X))).image
      cg.norm).bddAbove
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
      (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        (cf.comp (Continuous.prodMk_right s)).aestronglyMeasurable
    · exact integrable_cont (cf.comp (Continuous.prodMk_right t))
    · exact (cg.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x s hs =>
        hC ⟨(s, x), ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩, rfl⟩
    · exact Filter.Eventually.of_forall fun x s _ => hfg s x
  have u1 : ∀ t, ∫ x, -(A t x) * E t x ∂μ = 0 := fun t => by
    have h := under E (fun t x => -(A t x) * E t x) cE (cA.neg.mul cE) dE t
    have h' : (fun s => ∫ x, E s x ∂μ) = fun _ => Z := funext hZ
    rw [h'] at h
    exact h.unique (hasDerivAt_const t Z)
  have u2 : ∫ x, (A 0 x ^ 2 - B 0 x) * E 0 x ∂μ = 0 := by
    have h := under (fun t x => -(A t x) * E t x) (fun t x => (A t x ^ 2 - B t x) * E t x)
      (cA.neg.mul cE) (((cA.pow 2).sub cB).mul cE) dF 0
    rw [funext u1] at h
    exact h.unique (hasDerivAt_const 0 0)
  have cE0 : Continuous (E 0) := cE.comp (Continuous.prodMk_right 0)
  have cA0 : Continuous (A 0) := cA.comp (Continuous.prodMk_right 0)
  have cB0 : Continuous (B 0) := cB.comp (Continuous.prodMk_right 0)
  have e1 : ∫ x, (A 0 x ^ 2 - B 0 x) * E 0 x ∂μ =
      ∫ x, A 0 x ^ 2 * E 0 x ∂μ - ∫ x, B 0 x * E 0 x ∂μ := by
    rw [← integral_sub (f := fun x => A 0 x ^ 2 * E 0 x) (g := fun x => B 0 x * E 0 x)
      (integrable_cont ((cA0.pow 2).mul cE0)) (integrable_cont (cB0.mul cE0))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have e2 : ∫ x, B 0 x * E 0 x ∂μ = ∑ n, φ'' n 0 * ∫ x, T n x * E 0 x ∂μ := by
    simp only [hB, Finset.sum_mul]
    rw [integral_finsetSum (f := fun n x => φ'' n 0 * T n x * E 0 x) _ fun n _ =>
      integrable_cont ((continuous_const.mul (hT n)).mul cE0)]
    exact Finset.sum_congr rfl fun n _ => by rw [← integral_const_mul]; simp only [mul_assoc]
  rw [e1, sub_eq_zero] at u2
  rw [← e2]
  exact u2

end Ward

/-! ## Rotations about the fixed axis -/

/-- `exp (θ a)` with `a = diag(i, -i)`. -/
def rot (θ : ℝ) : G2 := ⟨!![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))], by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  have h : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [← Complex.exp_conj]; simp
  have h' : (starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_conj]; simp
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h, h', ← Complex.exp_add]
  · simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

theorem rot_coe (θ : ℝ) : ((rot θ : G2) : Matrix (Fin 2) (Fin 2) ℂ) =
    (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • ((qi : G2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e1 : Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, qi, e1, e2, sub_eq_add_neg]

theorem rot_add (θ η : ℝ) : rot (θ + η) = rot θ * rot η := by
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

theorem rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

theorem rot_neg (θ : ℝ) : rot (-θ) = (rot θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rot_add, neg_add_cancel, rot_zero]

/-- A half-turn about `j` reverses the rotation about `i`. -/
theorem qj_conj (θ : ℝ) : qj⁻¹ * rot θ * qj = rot (-θ) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, UGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, qj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-! ## Words in a group (kept abstract, so that `group` stays fast) -/

section Words

variable {H : Type*} [Group H]

theorem word_shift (r₁ r₂ r₃ r₄ A B C D : H) :
    r₁ * A * (r₂ * B) * (r₃ * C)⁻¹ * (r₄ * D)⁻¹ =
      r₁ * A * r₂ * (B * C⁻¹) * r₃⁻¹ * D⁻¹ * r₄⁻¹ := by group

theorem word_shift' (r₁ r₂ r₃ r₄ A B C D : H) :
    r₄⁻¹ * (r₁ * A * r₂ * (B * C⁻¹) * r₃⁻¹ * D⁻¹) =
      r₄⁻¹ * r₁ * A * r₂ * (B * C⁻¹) * r₃⁻¹ * D⁻¹ := by group

theorem word1 (x y z g h A B C D : H) :
    x * (g * A) * y * (B * h⁻¹ * (C * h⁻¹)⁻¹) * z * (g * D)⁻¹ =
      x * g * A * y * (B * C⁻¹) * z * D⁻¹ * g⁻¹ := by group

theorem word1' (x y z g A B C D : H) :
    g⁻¹ * (x * g * A * y * (B * C⁻¹) * z * D⁻¹) =
      g⁻¹ * x * g * A * y * (B * C⁻¹) * z * D⁻¹ := by group

theorem word2 (x y z g A B C D : H) :
    x * (A * g⁻¹) * y * (g * B * C⁻¹) * z * D⁻¹ =
      x * A * (g⁻¹ * y * g) * (B * C⁻¹) * z * D⁻¹ := by group

theorem word3 (x y z g A B C D : H) :
    x * A * y * (B * (g * C)⁻¹) * z * (D * g⁻¹)⁻¹ =
      x * A * y * (B * C⁻¹) * (g⁻¹ * z * g) * D⁻¹ := by group

end Words

/-! ## The shifted plaquette -/

variable {Site : Type*} [Lattice4D Site]

/-- Shift every link by `exp (t F ℓ a)` from the left. -/
def shiftCfg (F : Link Site → ℝ) (t : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    GaugeConfig UGroup.su2 Site := fun ℓ => rot (t * F ℓ) * U ℓ

/-- `½ Re tr` of a group element. -/
def htr (V : G2) : ℝ := (Matrix.trace ((V : G2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

theorem htr_cyc (A B : G2) : htr (A * B) = htr (B * A) := by
  unfold htr; rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm]

/-- The four links of a plaquette, in the order of the holonomy. -/
def l1 (p : Plaquette Site) : Link Site := ⟨p.site, p.dir1⟩
def l2 (p : Plaquette Site) : Link Site := ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
def l3 (p : Plaquette Site) : Link Site := ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
def l4 (p : Plaquette Site) : Link Site := ⟨p.site, p.dir2⟩

/-- `½ tr` of the plaquette with rotations by `x, y, -z` inserted at the base point and at the
starting points of links 2 and 3. -/
def ins (p : Plaquette Site) (x y z : ℝ) (U : GaugeConfig UGroup.su2 Site) : ℝ :=
  htr (rot x * U (l1 p) * rot y * (U (l2 p) * (U (l3 p))⁻¹) * rot (-z) * (U (l4 p))⁻¹)

theorem hol_eq (U : GaugeConfig UGroup.su2 Site) (p : Plaquette Site) :
    plaquetteHolonomy U p = U (l1 p) * U (l2 p) * (U (l3 p))⁻¹ * (U (l4 p))⁻¹ := rfl

theorem htr_shift (F : Link Site → ℝ) (t : ℝ) (U : GaugeConfig UGroup.su2 Site)
    (p : Plaquette Site) : htr (plaquetteHolonomy (shiftCfg F t U) p) =
      ins p (t * (F (l1 p) - F (l4 p))) (t * F (l2 p)) (t * F (l3 p)) U := by
  have e : rot (t * (F (l1 p) - F (l4 p))) = (rot (t * F (l4 p)))⁻¹ * rot (t * F (l1 p)) := by
    rw [← rot_neg, ← rot_add]; congr 1; ring
  rw [hol_eq, ins, e, rot_neg]
  simp only [shiftCfg]
  rw [word_shift, htr_cyc, word_shift']

theorem continuous_htr : Continuous htr :=
  (Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const 2

theorem continuous_ins (p : Plaquette Site) (x y z : ℝ) : Continuous (ins p x y z) := by
  unfold ins
  exact continuous_htr.comp (by fun_prop)

/-! ### Averages over a half-turn at one site -/

open scoped Classical in
omit [Lattice4D Site] in
theorem rotAt_self (x : Site) (g : G2) : rotAt x g x = g := by simp [rotAt]

open scoped Classical in
omit [Lattice4D Site] in
theorem rotAt_ne {x y : Site} (h : y ≠ x) (g : G2) : rotAt x g y = 1 := by simp [rotAt, h]

theorem act_eq (g : GaugeTransformation UGroup.su2 Site) (U : GaugeConfig UGroup.su2 Site)
    (x : Site) (μ : Fin 4) :
    gaugeAction g U ⟨x, μ⟩ = g x * U ⟨x, μ⟩ * (g (Lattice4D.shift x μ))⁻¹ := rfl

/-- Shifts move sites, and different directions move them to different sites. -/
def Moves (Site : Type*) [Lattice4D Site] : Prop :=
  (∀ (x : Site) μ, Lattice4D.shift x μ ≠ x) ∧
    ∀ (x : Site) μ ν, μ ≠ ν → Lattice4D.shift x μ ≠ Lattice4D.shift x ν

theorem ins_rot2 (hm : Moves Site) (p : Plaquette Site) (x y z : ℝ)
    (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z (gaugeAction (rotAt (Lattice4D.shift p.site p.dir1) qj) U) = ins p x (-y) z U := by
  have a1 := (hm.1 p.site p.dir1).symm
  have a2 := (hm.2 p.site p.dir1 p.dir2 p.h_lt.ne).symm
  have a3 := hm.1 (Lattice4D.shift p.site p.dir1) p.dir2
  have a4 : Lattice4D.shift (Lattice4D.shift p.site p.dir2) p.dir1 ≠
      Lattice4D.shift p.site p.dir1 := by rwa [Lattice4D.shift_comm]
  simp only [ins, l1, l2, l3, l4, act_eq, rotAt_self, rotAt_ne a1, rotAt_ne a2, rotAt_ne a3,
    rotAt_ne a4, inv_one, mul_one, one_mul]
  rw [word2, qj_conj]

theorem ins_rot3 (hm : Moves Site) (p : Plaquette Site) (x y z : ℝ)
    (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z (gaugeAction (rotAt (Lattice4D.shift p.site p.dir2) qj) U) = ins p x y (-z) U := by
  have a1 := (hm.1 p.site p.dir2).symm
  have a2 := hm.2 p.site p.dir1 p.dir2 p.h_lt.ne
  have a3 := hm.1 (Lattice4D.shift p.site p.dir2) p.dir1
  have a4 : Lattice4D.shift (Lattice4D.shift p.site p.dir1) p.dir2 ≠
      Lattice4D.shift p.site p.dir2 := by rwa [← Lattice4D.shift_comm]
  simp only [ins, l1, l2, l3, l4, act_eq, rotAt_self, rotAt_ne a1, rotAt_ne a2, rotAt_ne a3,
    rotAt_ne a4, inv_one, mul_one, one_mul]
  rw [word3, qj_conj]

theorem ins_rot1 (hm : Moves Site) (p : Plaquette Site) (x y z : ℝ)
    (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z (gaugeAction (rotAt p.site qj) U) = ins p (-x) y z U := by
  have a1 := hm.1 p.site p.dir1
  have a2 := hm.1 p.site p.dir2
  simp only [ins, l1, l2, l3, l4, act_eq, rotAt_self, rotAt_ne a1, rotAt_ne a2, inv_one, mul_one,
    one_mul]
  rw [Lattice4D.shift_comm p.site p.dir2 p.dir1, word1, htr_cyc, word1', qj_conj]

theorem rot_add_neg (θ : ℝ) : ((rot θ : G2) : Matrix (Fin 2) (Fin 2) ℂ) +
    ((rot (-θ) : G2) : Matrix (Fin 2) (Fin 2) ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) • 1 := by
  rw [rot_coe, rot_coe, Real.cos_neg, Real.sin_neg]
  push_cast
  module

theorem htr_mid (θ : ℝ) (A B : G2) :
    htr (A * rot θ * B) + htr (A * rot (-θ) * B) = 2 * Real.cos θ * htr (A * B) := by
  have h : ((A * rot θ * B : G2) : Matrix (Fin 2) (Fin 2) ℂ) +
      ((A * rot (-θ) * B : G2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((2 * Real.cos θ : ℝ) : ℂ) • ((A * B : G2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [Submonoid.coe_mul]
    rw [← Matrix.add_mul, ← Matrix.mul_add, rot_add_neg]
    simp
  have h2 := congrArg (fun M => (Matrix.trace M).re) h
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h2
  unfold htr
  linarith

theorem ins_even1 (p : Plaquette Site) (x y z : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z U + ins p (-x) y z U = 2 * Real.cos x * ins p 0 y z U := by
  have h := htr_mid x 1 (U (l1 p) * rot y * (U (l2 p) * (U (l3 p))⁻¹) * rot (-z) * (U (l4 p))⁻¹)
  simpa only [ins, rot_zero, one_mul, mul_assoc] using h

theorem ins_even2 (p : Plaquette Site) (x y z : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z U + ins p x (-y) z U = 2 * Real.cos y * ins p x 0 z U := by
  have h := htr_mid y (rot x * U (l1 p)) (U (l2 p) * (U (l3 p))⁻¹ * rot (-z) * (U (l4 p))⁻¹)
  simpa only [ins, rot_zero, mul_one, mul_assoc] using h

theorem ins_even3 (p : Plaquette Site) (x y z : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z U + ins p x y (-z) U = 2 * Real.cos z * ins p x y 0 U := by
  have h := htr_mid (-z) (rot x * U (l1 p) * rot y * (U (l2 p) * (U (l3 p))⁻¹)) (U (l4 p))⁻¹
  simpa only [ins, neg_zero, rot_zero, mul_one, Real.cos_neg] using h

theorem ins_zero (p : Plaquette Site) (U : GaugeConfig UGroup.su2 Site) :
    ins p 0 0 0 U = htr (plaquetteHolonomy U p) := by
  simp only [ins, hol_eq, rot_zero, neg_zero, one_mul, mul_one, mul_assoc]

variable [Fintype Site]

local notation "Haar" => haarConfigG UGroup.su2 (Site := Site)

theorem ins_mean (hm : Moves Site) (β : ℝ) (p : Plaquette Site) (x y z : ℝ) :
    ∫ U, ins p x y z U * boltz β U ∂Haar =
      Real.cos x * Real.cos y * Real.cos z * ∫ U, htr (plaquetteHolonomy U p) * boltz β U ∂Haar := by
  have hi : ∀ x y z, Integrable (fun U => ins p x y z U * boltz β U) Haar := fun x y z =>
    integrable_cont ((continuous_ins p x y z).mul (continuous_boltz β))
  have flip : ∀ (g : GaugeTransformation UGroup.su2 Site) (x y z x' y' z' : ℝ),
      (∀ U, ins p x y z (gaugeAction g U) = ins p x' y' z' U) →
      ∫ U, ins p x' y' z' U * boltz β U ∂Haar = ∫ U, ins p x y z U * boltz β U ∂Haar := by
    intro g x y z x' y' z' h
    rw [← integral_gaugeAction g _ (hi x y z).aestronglyMeasurable]
    simp only [boltz_gauge, h]
  have comb : ∀ (x y z x' y' z' x0 y0 z0 c : ℝ),
      ∫ U, ins p x' y' z' U * boltz β U ∂Haar = ∫ U, ins p x y z U * boltz β U ∂Haar →
      (∀ U, ins p x y z U + ins p x' y' z' U = 2 * c * ins p x0 y0 z0 U) →
      ∫ U, ins p x y z U * boltz β U ∂Haar = c * ∫ U, ins p x0 y0 z0 U * boltz β U ∂Haar := by
    intro x y z x' y' z' x0 y0 z0 c h1 h2
    have h3 : ∫ U, (ins p x y z U * boltz β U + ins p x' y' z' U * boltz β U) ∂Haar =
        ∫ U, 2 * c * (ins p x0 y0 z0 U * boltz β U) ∂Haar :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by
        show _ + _ = _
        rw [← add_mul, h2]; ring)
    rw [integral_add (hi _ _ _) (hi _ _ _), integral_const_mul, h1] at h3
    linarith
  rw [comb x y z (-x) y z 0 y z _ (flip _ _ _ _ _ _ _ (ins_rot1 hm p x y z)) (ins_even1 p x y z),
    comb 0 y z 0 (-y) z 0 0 z _ (flip _ _ _ _ _ _ _ (ins_rot2 hm p 0 y z)) (ins_even2 p 0 y z),
    comb 0 0 z 0 0 (-z) 0 0 0 _ (flip _ _ _ _ _ _ _ (ins_rot3 hm p 0 0 z)) (ins_even3 p 0 0 z)]
  simp only [ins_zero]
  ring

/-! ### The shifted action as a finite trigonometric sum -/

def cs : Bool → ℝ → ℝ
  | false => Real.cos
  | true => Real.sin

def em : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => 1
  | true => ((qi : G2) : Matrix (Fin 2) (Fin 2) ℂ)

theorem contDiff_cs (i : Bool) : ContDiff ℝ 2 (cs i) := by
  cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

theorem rot_sum (θ : ℝ) : ((rot θ : G2) : Matrix (Fin 2) (Fin 2) ℂ) =
    ∑ i : Bool, (cs i θ : ℂ) • em i := by
  rw [rot_coe, Fintype.sum_bool]
  simp [cs, em, add_comm]

abbrev Idx (Site : Type*) := Plaquette Site × Bool × Bool × Bool

omit [Fintype Site] in
/-- The spin-dependent coefficient. -/
def coef (n : Idx Site) (U : GaugeConfig UGroup.su2 Site) : ℝ :=
  (Matrix.trace (em n.2.1 * ((U (l1 n.1) : G2) : Matrix (Fin 2) (Fin 2) ℂ) * em n.2.2.1 *
    ((U (l2 n.1) * (U (l3 n.1))⁻¹ : G2) : Matrix (Fin 2) (Fin 2) ℂ) * em n.2.2.2 *
    (((U (l4 n.1))⁻¹ : G2) : Matrix (Fin 2) (Fin 2) ℂ))).re / 2

omit [Fintype Site] in
theorem continuous_coef (n : Idx Site) : Continuous (coef n) := by
  unfold coef
  have h : ∀ f : GaugeConfig UGroup.su2 Site → G2, Continuous f →
      Continuous fun U => ((f U : G2) : Matrix (Fin 2) (Fin 2) ℂ) := fun f hf =>
    continuous_subtype_val.comp hf
  have h1 := h (fun U => U (l1 n.1)) (continuous_apply _)
  have h2 := h (fun U => U (l2 n.1) * (U (l3 n.1))⁻¹) (by fun_prop)
  have h3 := h (fun U => (U (l4 n.1))⁻¹) (by fun_prop)
  exact (Complex.continuous_re.comp ((((((continuous_const.mul h1).mul continuous_const).mul
    h2).mul continuous_const).mul h3).matrix_trace)).div_const 2

/-- The three angles at a plaquette. -/
def ang (F : Link Site → ℝ) (p : Plaquette Site) : Fin 3 → ℝ :=
  ![F (l1 p) - F (l4 p), F (l2 p), F (l3 p)]

/-- The time-dependent coefficient. -/
def wave (β : ℝ) (F : Link Site → ℝ) (n : Idx Site) (t : ℝ) : ℝ :=
  -β * (cs n.2.1 (t * ang F n.1 0) * cs n.2.2.1 (t * ang F n.1 1) * cs n.2.2.2 (-(t * ang F n.1 2)))

omit [Fintype Site] in
theorem contDiff_wave (β : ℝ) (F : Link Site → ℝ) (n : Idx Site) : ContDiff ℝ 2 (wave β F n) := by
  unfold wave
  exact contDiff_const.mul ((((contDiff_cs _).comp (contDiff_id.mul contDiff_const)).mul
    ((contDiff_cs _).comp (contDiff_id.mul contDiff_const))).mul
    ((contDiff_cs _).comp (contDiff_id.mul contDiff_const).neg))

omit [Fintype Site] in
theorem ins_sum (p : Plaquette Site) (x y z : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    ins p x y z U = ∑ b : Bool × Bool × Bool,
      cs b.1 x * cs b.2.1 y * cs b.2.2 (-z) * coef (p, b) U := by
  unfold ins htr coef
  simp only [Submonoid.coe_mul, rot_sum, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem action_shift (β : ℝ) (F : Link Site → ℝ) (t : ℝ) (U : GaugeConfig UGroup.su2 Site) :
    wilsonAction β (shiftCfg F t U) =
      β * Fintype.card (Plaquette Site) + ∑ n : Idx Site, wave β F n t * coef n U := by
  have h : ∀ p : Plaquette Site, plaqTerm (shiftCfg F t U) p =
      1 - htr (plaquetteHolonomy (shiftCfg F t U) p) := fun p => by
    simp [plaqTerm, htr]
  unfold wilsonAction
  rw [Fintype.sum_prod_type]
  simp only [h, htr_shift, ins_sum, Finset.sum_sub_distrib, wave, ang]
  rw [mul_sub, sub_eq_add_neg]
  congr 1
  · simp
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
    ring

/-- The score of the link shift `F a`: the derivative of the Wilson action along it. -/
def score (β : ℝ) (F : Link Site → ℝ) (U : GaugeConfig UGroup.su2 Site) : ℝ :=
  deriv (fun t => wilsonAction β (shiftCfg F t U)) 0

theorem integral_boltz_shift (β : ℝ) (F : Link Site → ℝ) (t : ℝ) :
    ∫ U, boltz β (shiftCfg F t U) ∂Haar = ∫ U, boltz β U ∂Haar := by
  have hmeas : Measurable (shiftCfg F t : GaugeConfig UGroup.su2 Site → _) :=
    (continuous_pi fun ℓ => continuous_const.mul (continuous_apply ℓ)).measurable
  have hmap : Measure.map (shiftCfg F t : GaugeConfig UGroup.su2 Site → _) Haar = Haar := by
    unfold haarConfigG
    have hf : ∀ ℓ : Link Site, AEMeasurable (fun u : G2 => rot (t * F ℓ) * u)
        (haarG UGroup.su2) := fun ℓ => (continuous_const.mul continuous_id).measurable.aemeasurable
    rw [show (shiftCfg F t : GaugeConfig UGroup.su2 Site → _) =
      fun U ℓ => (fun u : G2 => rot (t * F ℓ) * u) (U ℓ) from rfl, Measure.pi_map_pi hf]
    congr 1
    funext ℓ
    exact haarSU2_map_mul_left _
  conv_rhs => rw [← hmap]
  rw [integral_map hmeas.aemeasurable (continuous_boltz β).aestronglyMeasurable]

/-- `d²/dt² (cos (at) cos (bt) cos (ct)) = -(a² + b² + c²)` at `0`. -/
theorem deriv2_cos (a b c : ℝ) :
    deriv (deriv fun t : ℝ => Real.cos (t * a) * Real.cos (t * b) * Real.cos (t * c)) 0 =
      -(a ^ 2 + b ^ 2 + c ^ 2) := by
  have hc : ∀ r t : ℝ, HasDerivAt (fun t => Real.cos (t * r)) (-Real.sin (t * r) * r) t :=
    fun r t => by simpa using ((hasDerivAt_id t).mul_const r).cos
  have hs : ∀ r t : ℝ, HasDerivAt (fun t => -Real.sin (t * r) * r) (-Real.cos (t * r) * r * r) t :=
    fun r t => by
      refine ((((hasDerivAt_id t).mul_const r).sin.fun_neg).mul_const r).congr_deriv ?_
      simp
  have h1 : (deriv fun t : ℝ => Real.cos (t * a) * Real.cos (t * b) * Real.cos (t * c)) =
      fun t => (-Real.sin (t * a) * a * Real.cos (t * b) +
        Real.cos (t * a) * (-Real.sin (t * b) * b)) * Real.cos (t * c) +
        Real.cos (t * a) * Real.cos (t * b) * (-Real.sin (t * c) * c) := by
    funext t
    exact (((hc a t).fun_mul (hc b t)).fun_mul (hc c t)).deriv
  rw [h1, ((((hs a 0).fun_mul (hc b 0)).fun_add ((hc a 0).fun_mul (hs b 0))).fun_mul (hc c 0)
    |>.fun_add (((hc a 0).fun_mul (hc b 0)).fun_mul (hs c 0))).deriv]
  simp
  ring

/-- **The contact term**, before normalization: for a fixed colour axis,
`∫ X² e^{-S} = β ∑_p ((F₁ - F₄)² + F₂² + F₃²) ∫ ½ tr U_p e^{-S}`. -/
theorem score_sq_haar (hm : Moves Site) (β : ℝ) (F : Link Site → ℝ) :
    ∫ U, score β F U ^ 2 * boltz β U ∂Haar = β * ∑ p : Plaquette Site,
      ((F (l1 p) - F (l4 p)) ^ 2 + F (l2 p) ^ 2 + F (l3 p) ^ 2) *
        ∫ U, htr (plaquetteHolonomy U p) * boltz β U ∂Haar := by
  set c : ℝ := β * Fintype.card (Plaquette Site) with hc
  have cd := contDiff_wave (Site := Site) β F
  have d1 : ∀ n t, HasDerivAt (wave β F n) (deriv (wave β F n) t) t := fun n t =>
    ((cd n).differentiable (by norm_num) t).hasDerivAt
  have cd' : ∀ n, ContDiff ℝ 1 (deriv (wave β F n)) := fun n =>
    ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using cd n)).2.2
  have d2 : ∀ n t, HasDerivAt (deriv (wave β F n)) (deriv (deriv (wave β F n)) t) t := fun n t =>
    ((cd' n).differentiable (by norm_num) t).hasDerivAt
  have c3 : ∀ n, Continuous (deriv (deriv (wave β F n))) := fun n =>
    (cd' n).continuous_deriv (by norm_num)
  have s0 : ∀ U : GaugeConfig UGroup.su2 Site, shiftCfg F 0 U = U := fun U => by
    funext ℓ; simp [shiftCfg, rot_zero]
  have e0 : ∀ U : GaugeConfig UGroup.su2 Site,
      Real.exp (-(c + ∑ n, wave β F n 0 * coef n U)) = boltz β U := fun U => by
    rw [hc, ← action_shift, s0, boltz]
  have key := ward_second (μ := Haar) (wave β F) (fun n => deriv (wave β F n))
    (fun n => deriv (deriv (wave β F n))) coef c d1 d2 c3 continuous_coef
    (∫ U, boltz β U ∂Haar) (fun t => by
      rw [← integral_boltz_shift β F t]
      simp only [boltz, action_shift, hc])
  simp only [e0] at key
  have hX : ∀ U : GaugeConfig UGroup.su2 Site,
      score β F U = ∑ n, deriv (wave β F n) 0 * coef n U := fun U => by
    unfold score
    simp only [action_shift]
    exact ((HasDerivAt.fun_sum fun n _ => (d1 n 0).mul_const (coef n U)).const_add _).deriv
  simp only [hX]
  rw [key]
  -- the same sum of second derivatives, read off the averaged action
  set I : Plaquette Site → ℝ := fun p => ∫ U, htr (plaquetteHolonomy U p) * boltz β U ∂Haar with hI
  set a : Idx Site → ℝ := fun n => ∫ U, coef n U * boltz β U ∂Haar with ha
  have hsum : (fun t => ∑ n, wave β F n t * a n) = fun t => ∑ p : Plaquette Site,
      -β * I p * (Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2)) := by
    funext t
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := ins_mean hm β p (t * ang F p 0) (t * ang F p 1) (t * ang F p 2)
    simp only [ins_sum, Finset.sum_mul] at h
    rw [integral_finsetSum (f := fun (b : Bool × Bool × Bool) U =>
      cs b.1 (t * ang F p 0) * cs b.2.1 (t * ang F p 1) * cs b.2.2 (-(t * ang F p 2)) *
        coef (p, b) U * boltz β U) _ fun b _ => integrable_cont
        ((continuous_const.mul (continuous_coef (p, b))).mul (continuous_boltz β))] at h
    have h' : ∀ b : Bool × Bool × Bool, wave β F (p, b) t * a (p, b) =
        -β * ∫ U, cs b.1 (t * ang F p 0) * cs b.2.1 (t * ang F p 1) *
          cs b.2.2 (-(t * ang F p 2)) * coef (p, b) U * boltz β U ∂Haar := fun b => by
      simp only [ha, wave, mul_assoc, integral_const_mul]
    simp only [h', ← Finset.mul_sum]
    rw [h, hI]
    ring
  have hl : deriv (deriv fun t => ∑ n, wave β F n t * a n) 0 =
      ∑ n, deriv (deriv (wave β F n)) 0 * a n := by
    have h1 : (deriv fun t => ∑ n, wave β F n t * a n) =
        fun t => ∑ n, deriv (wave β F n) t * a n := by
      funext t; exact (HasDerivAt.fun_sum fun n _ => (d1 n t).mul_const (a n)).deriv
    rw [h1]
    exact (HasDerivAt.fun_sum fun n _ => (d2 n 0).mul_const (a n)).deriv
  rw [← hl, hsum]
  have cg : ∀ p : Plaquette Site, ContDiff ℝ 2 fun t : ℝ =>
      Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2) := fun p => by
    fun_prop
  have g1 : ∀ p t, HasDerivAt (fun t : ℝ =>
      Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2))
      (deriv (fun t : ℝ => Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) *
        Real.cos (t * ang F p 2)) t) t := fun p t =>
    ((cg p).differentiable (by norm_num) t).hasDerivAt
  have g2 : ∀ p t, HasDerivAt (deriv fun t : ℝ =>
      Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2))
      (deriv (deriv fun t : ℝ => Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) *
        Real.cos (t * ang F p 2)) t) t := fun p t =>
    ((((contDiff_succ_iff_deriv (n := 1)).1
      (by simpa [one_add_one_eq_two] using cg p)).2.2).differentiable (by norm_num) t).hasDerivAt
  have h1 : (deriv fun t => ∑ p : Plaquette Site, -β * I p *
      (Real.cos (t * ang F p 0) * Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2))) =
      fun t => ∑ p : Plaquette Site, -β * I p * deriv (fun t : ℝ => Real.cos (t * ang F p 0) *
        Real.cos (t * ang F p 1) * Real.cos (t * ang F p 2)) t := by
    funext t; exact (HasDerivAt.fun_sum fun p _ => (g1 p t).const_mul (-β * I p)).deriv
  rw [h1, (HasDerivAt.fun_sum fun p _ => (g2 p 0).const_mul (-β * I p)).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [deriv2_cos]
  simp only [ang, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### Normalized form and lower bound -/

theorem integral_ym {β : ℝ} (hβ : 0 ≤ β) (f : GaugeConfig UGroup.su2 Site → ℝ) :
    ∫ U, f U ∂ymMeasureG UGroup.su2 (Site := Site) β =
      (partitionG UGroup.su2 (Site := Site) β)⁻¹ * ∫ U, f U * boltz β U ∂Haar := by
  have hZ := partition_pos (G := UGroup.su2) (Site := Site) hβ
  rw [ymMeasureG, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun U => ENNReal.ofReal (boltz β U))
    (ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show (ENNReal.ofReal (boltz β U)).toReal • f U = f U * boltz β U
  rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β U from (Real.exp_pos _).le), smul_eq_mul, mul_comm]

/-- **The contact term.** For a link shift along a fixed colour axis,
`⟨X²⟩ = β ∑_p ⟨½ tr U_p⟩ ((F₁ - F₄)² + F₂² + F₃²)`. -/
theorem score_sq (hm : Moves Site) {β : ℝ} (hβ : 0 ≤ β) (F : Link Site → ℝ) :
    ∫ U, score β F U ^ 2 ∂ymMeasureG UGroup.su2 (Site := Site) β = β * ∑ p : Plaquette Site,
      ((F (l1 p) - F (l4 p)) ^ 2 + F (l2 p) ^ 2 + F (l3 p) ^ 2) *
        ∫ U, htr (plaquetteHolonomy U p) ∂ymMeasureG UGroup.su2 (Site := Site) β := by
  rw [integral_ym hβ, score_sq_haar hm]
  simp only [integral_ym hβ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

end YangMills.TrackRM

namespace YangMills.TrackRM

/-- Every link is link 2 or link 3 of exactly three plaquettes. -/
theorem far_links {Site : Type*} [Lattice4DInv Site] [Fintype Site] (f : Link Site → ℝ) :
    ∑ p : Plaquette Site, (f (l2 p) + f (l3 p)) = 3 * ∑ ℓ : Link Site, f ℓ := by
  have hs : ∀ (μ ν : Fin 4), ∑ x : Site, f ⟨Lattice4D.shift x μ, ν⟩ = ∑ x : Site, f ⟨x, ν⟩ :=
    fun μ ν => Equiv.sum_comp (shiftEquiv μ) fun x => f ⟨x, ν⟩
  have hp : ∑ p : Plaquette Site, (f (l2 p) + f (l3 p)) =
      ∑ q : {d : Fin 4 × Fin 4 // d.1 < d.2}, ∑ x : Site, (f ⟨x, q.1.2⟩ + f ⟨x, q.1.1⟩) := by
    rw [← Equiv.sum_comp (plaqEquiv Site).symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hs q.1.1 q.1.2, ← hs q.1.2 q.1.1]
    rfl
  have hl : ∑ ℓ : Link Site, f ℓ = ∑ μ : Fin 4, ∑ x : Site, f ⟨x, μ⟩ := by
    rw [← Equiv.sum_comp (linkEquiv Site).symm, Fintype.sum_prod_type_right]
    rfl
  rw [hp, hl]
  have hq : ∀ g : Fin 4 × Fin 4 → ℝ, ∑ q : {d : Fin 4 × Fin 4 // d.1 < d.2}, g q.1 =
      g (0, 1) + g (0, 2) + g (0, 3) + g (1, 2) + g (1, 3) + g (2, 3) := fun g => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun d : Fin 4 × Fin 4 => d.1 < d.2)
      (by simp) g]
    rw [show (Finset.univ.filter fun d : Fin 4 × Fin 4 => d.1 < d.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} by decide]
    simp
    ring
  rw [hq fun d => ∑ x : Site, (f ⟨x, d.2⟩ + f ⟨x, d.1⟩)]
  simp only [Finset.sum_add_distrib, Fin.sum_univ_four]
  ring

/-- **No gradient estimate.** If every plaquette has mean at least `u ≥ 0`, the score of the shift
`F a` has variance at least `3 β u ∑ F²`, however slowly `F` varies. -/
theorem score_sq_ge {Site : Type*} [Lattice4DInv Site] [Fintype Site] (hm : Moves Site) {β u : ℝ}
    (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (hp : ∀ p, u ≤ ∫ U, htr (plaquetteHolonomy U p) ∂ymMeasureG UGroup.su2 (Site := Site) β)
    (F : Link Site → ℝ) :
    3 * β * u * ∑ ℓ, F ℓ ^ 2 ≤
      ∫ U, score β F U ^ 2 ∂ymMeasureG UGroup.su2 (Site := Site) β := by
  rw [score_sq hm hβ]
  calc 3 * β * u * ∑ ℓ, F ℓ ^ 2
      = β * ∑ p : Plaquette Site, (F (l2 p) ^ 2 + F (l3 p) ^ 2) * u := by
        rw [← Finset.sum_mul, far_links fun ℓ => F ℓ ^ 2]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hβ
        exact mul_le_mul (by nlinarith [sq_nonneg (F (l1 p) - F (l4 p))]) (hp p) hu (by positivity)

/-- The periodic box with side at least 2 satisfies `Moves`. -/
theorem moves_torus (L : ℕ) [NeZero L] (hL : 2 ≤ L) : Moves (Torus4D L) := by
  haveI : Fact (1 < L) := ⟨hL⟩
  refine ⟨fun x μ => torusShift_ne_self x μ, fun x μ ν h e => ?_⟩
  have h1 := congrFun (show torusShift x μ = torusShift x ν from e) μ
  simp only [torusShift, if_true, if_neg h, add_zero] at h1
  exact one_ne_zero (add_eq_left.1 h1)

/-- `score_sq` on the box `L⁴`. -/
theorem score_sq_torus (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (F : Link (Torus4D L) → ℝ) :
    ∫ U, score β F U ^ 2 ∂ymMeasureG UGroup.su2 (Site := Torus4D L) β =
      β * ∑ p : Plaquette (Torus4D L),
      ((F (l1 p) - F (l4 p)) ^ 2 + F (l2 p) ^ 2 + F (l3 p) ^ 2) *
        ∫ U, htr (plaquetteHolonomy U p) ∂ymMeasureG UGroup.su2 (Site := Torus4D L) β :=
  score_sq (moves_torus L hL) hβ F

end YangMills.TrackRM

#print axioms YangMills.TrackRM.score_sq_torus
#print axioms YangMills.TrackRM.score_sq_ge
