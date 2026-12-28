import YangMillsMassGap.G5B_SU2Haar

/-!
# Track D (i): SU(2) as the unit quaternions

`qt : SU(2) → ℍ` is multiplicative, continuous, norm one, onto the unit quaternions, and
`Re tr U / 2 = Re (qt U)`. `dq` is the chordal distance on S³. Haar averages of functions of
`qt U` are invariant under left multiplication by unit quaternions.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackD

/-- SU(2), as the carrier used by the target. -/
abbrev S2 := (UGroup.su2).carrier

/-- Normalized Haar measure on SU(2). -/
abbrev sig : Measure S2 := haarG UGroup.su2

/-- The imaginary units. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
@[inherit_doc qi] def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
@[inherit_doc qi] def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The quaternion of a `2 × 2` matrix, read off the first row. -/
def qt (U : S2) : ℍ[ℝ] :=
  ⟨((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re, ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
    ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re, ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im⟩

/-- The second row of an SU(2) matrix is determined by the first. -/
theorem su2_rows (U : S2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      + (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have h := U.2
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 h
  have h1 := Matrix.mem_unitaryGroup_iff.1 hu
  have h2 := Matrix.mem_unitaryGroup_iff'.1 hu
  rw [Matrix.det_fin_two] at hd
  have a00 := congrFun (congrFun h1 0) 0
  have b00 := congrFun (congrFun h2 0) 0
  have b01 := congrFun (congrFun h2 0) 1
  have b10 := congrFun (congrFun h2 1) 0
  have b11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at a00 b00 b01 b10 b11
  set A := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set B := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set C := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set D := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  refine ⟨?_, ?_, a00⟩
  · linear_combination (-star B) * hd + D * b10 - C * b11
  · linear_combination (star A) * hd - D * b00 + C * b01

theorem qt_mul (U V : S2) : qt (U * V) = qt U * qt V := by
  obtain ⟨h1, h2, -⟩ := su2_rows V
  have e : ∀ j, ((U * V : S2) : Matrix (Fin 2) (Fin 2) ℂ) 0 j
      = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (V : Matrix (Fin 2) (Fin 2) ℂ) 0 j
        + (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 j := by
    intro j; simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp [qt, e, h1, h2] <;> ring

theorem qt_one : qt 1 = 1 := by ext <;> simp [qt]

theorem normSq_qt (U : S2) : normSq (qt U) = 1 := by
  obtain ⟨-, -, h⟩ := su2_rows U
  have := congrArg Complex.re h
  simp at this
  rw [Quaternion.normSq_def']
  simp only [qt]
  nlinarith

theorem norm_qt (U : S2) : ‖qt U‖ = 1 := by
  have h := normSq_qt U
  rw [normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (qt U)]

theorem qt_inv (U : S2) : qt U⁻¹ = star (qt U) := by
  have h : qt U * qt U⁻¹ = 1 := by rw [← qt_mul, mul_inv_cancel, qt_one]
  have h2 : star (qt U) * qt U = 1 := by
    rw [Quaternion.star_mul_self, normSq_qt]; simp
  calc qt U⁻¹ = (star (qt U) * qt U) * qt U⁻¹ := by rw [h2, one_mul]
    _ = star (qt U) := by rw [mul_assoc, h, mul_one]

theorem trace_eq (U : S2) :
    (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * (qt U).re := by
  obtain ⟨-, h, -⟩ := su2_rows U
  rw [Matrix.trace_fin_two, h]
  simp [qt]; ring

theorem continuous_qt : Continuous qt := by
  have h : ∀ i j, Continuous fun U : S2 => (U : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtype_val
  have e : qt = fun U : S2 => (((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re : ℝ) • (1 : ℍ[ℝ])
      + (((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im : ℝ) • qi
      + (((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re : ℝ) • qj
      + (((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im : ℝ) • qk := by
    funext U; ext <;> simp [qt, qi, qj, qk]
  rw [e]
  have c1 := Complex.continuous_re.comp (h 0 0)
  have c2 := Complex.continuous_im.comp (h 0 0)
  have c3 := Complex.continuous_re.comp (h 0 1)
  have c4 := Complex.continuous_im.comp (h 0 1)
  exact (((c1.smul continuous_const).add (c2.smul continuous_const)).add
    (c3.smul continuous_const)).add (c4.smul continuous_const)

/-- Every unit quaternion comes from SU(2). -/
theorem exists_qt {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ∃ U : S2, qt U = q := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', normSq_eq_norm_mul_self, hq, one_mul]
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  have hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
        (constructor <;> nlinarith)
    · rw [Matrix.det_fin_two]
      simp [A, Complex.ext_iff]
      constructor <;> nlinarith
  exact ⟨⟨A, hA⟩, by ext <;> simp [qt, A]⟩

theorem qt_injective : Function.Injective qt := by
  intro U V h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [qt] at h0 h1 h2 h3
  obtain ⟨a1, a2, -⟩ := su2_rows U
  obtain ⟨b1, b2, -⟩ := su2_rows V
  have e0 := Complex.ext h0 h1
  have e1 := Complex.ext h2 h3
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact e0
  · exact e1
  · show (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [a1, b1, e1]
  · show (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (V : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [a2, b2, e0]

/-- Chordal distance on `S³ = SU(2)`. -/
def dq (s t : S2) : ℝ := ‖qt s - qt t‖

theorem dq_nonneg (s t : S2) : 0 ≤ dq s t := norm_nonneg _

theorem dq_le_two (s t : S2) : dq s t ≤ 2 := by
  have := norm_sub_le (qt s) (qt t)
  rw [norm_qt, norm_qt] at this
  unfold dq; linarith

theorem re_mul_star (a b : ℍ[ℝ]) : (a * star b).re = ⟪a, b⟫_ℝ := rfl

theorem abs_inner_qt_le (a : ℍ[ℝ]) (s : S2) : |⟪a, qt s⟫_ℝ| ≤ ‖a‖ := by
  have := abs_real_inner_le_norm a (qt s)
  rwa [norm_qt, mul_one] at this

/-- Integrals against Haar are invariant under left multiplication by a unit quaternion. -/
theorem integral_left (H : ℍ[ℝ] → ℝ) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ∫ U, H (q * qt U) ∂sig = ∫ U, H (qt U) ∂sig := by
  obtain ⟨V, rfl⟩ := exists_qt hq
  simp only [← qt_mul]
  exact integral_mul_left_eq_self (μ := sig) (fun U => H (qt U)) V

/-- Continuous functions on SU(2) are integrable. -/
theorem intg {f : S2 → ℝ} (hf : Continuous f) : Integrable f sig := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

end YangMills.TrackD
