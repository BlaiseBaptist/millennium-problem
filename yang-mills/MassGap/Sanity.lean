import MassGap.Reduction

/-! # Sanity checks on the statements

Everything here is proved. Unproved mathematics occurs only as the named hypotheses
`ZeroTagsVanish`, `GaplessCompanion`, `PassingSchedule` and `TraceBoundaryUnique`.

* `IsSimple` is inhabited (`SU2_isSimple`) and excludes finite groups
  (`not_isSimple_of_finite`). It sees only the Lie algebra, so it admits disconnected groups
  such as `SU(2) × {1, -1}` (`SU2xZ2_isSimple`).
* `BoxTest` holds at `β = 0` (`boxTest_zero`) and fails for `Z₂`, `n = 1`, `β ≥ 32`
  (`not_boxTest_Z2`).
* `BoxPasses` depends only on `beta` and `denominator` (`boxPasses_iff_of_eq`), and
  `running` allows any drift of the unit with `log k = o(log den)` (`running_drift`).
* Zero insertions are excluded (`not_properties_of_zero_insertions`), but constant
  insertions are not: `decoupling` gives *the same Wightman theory* all `Properties` on a
  family with any running couplings. The lattice clause constrains only the average over
  characters, and nothing ties the selected character to that average.
* Hence the target needs no lattice input (`existenceAndMassGap_of_latticeFree`), INPUT 1 is
  two unrelated statements (`constructionPassingBox_of_unrelated`), INPUT 2 forces a gap in
  every theory of the class (`BoxTransfer.universal`), and one gapless companion theory makes
  INPUTS 1 and 2 contradictory (`inputs_inconsistent`).
* `HasMassGap.finite` says exactly that there is a state outside the vacuum line
  (`bddAbove_energyGap_iff`), and INPUT 3 follows from uniqueness of boundary values
  (`excited_of_boundaryUnique`).

Argument not formalised here: INPUT 1 should be false for `SU2xZ2`. The trace splits, so
`Z(β) = Z_SU2(2β/3) · Z_Z2(β/3)` and the tested quantity is the sum of the two parts. The
`SU(2)` part is nonnegative (positive transfer matrix). Running sends `β` to infinity, where
`Z₂` gauge theory has eight ground states, split only by flux sheets of area at least
`(2n)²`, so its part tends to `log 8 > 0.058`. -/

noncomputable section
namespace YangMills
namespace Sanity
open MeasureTheory Filter Set Function
open scoped Topology BigOperators InnerProductSpace ContDiff

section PartA
open scoped Matrix.Norms.Frobenius

/-! ## Gauge groups -/

theorem hasDerivAt_exp_smul {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- The unitary elements of a star-closed real matrix
algebra form a gauge group, whose Lie algebra is the skew-adjoint part of the algebra. -/
def ofAlgebra (n : ℕ) (A : Subalgebra ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hstar : ∀ X ∈ A, star X ∈ A) : GaugeGroup where
  n := n
  image :=
    { carrier := {u | (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∈ A}
      mul_mem' := fun ha hb => A.mul_mem ha hb
      one_mem' := A.one_mem
      inv_mem' := fun {u} hu => hstar _ hu }
  imageClosed := by
    have h : IsClosed (A : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
      (Subalgebra.toSubmodule A).closed_of_finiteDimensional
    exact h.preimage continuous_subtype_val
  lieAlgebra :=
    { carrier := {X | X ∈ A ∧ star X = -X}
      add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1, by rw [star_add, ha.2, hb.2]; abel⟩
      zero_mem' := ⟨A.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨A.smul_mem hX.1 c, by
        rw [star_smul, hX.2, star_trivial, smul_neg]⟩ }
  generates := fun X => by
    have hcl : IsClosed (A : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
      (Subalgebra.toSubmodule A).closed_of_finiteDimensional
    constructor
    · rintro ⟨hA, hs⟩ t
      have hskew : star (t • X) = -(t • X) := by
        rw [star_smul, hs, star_trivial, smul_neg]
      have hU : NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
        NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
          rw [skewAdjoint.mem_iff]; exact hskew)
      have hmem : NormedSpace.exp (t • X) ∈ A := by
        have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)
        refine hcl.mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
        exact A.sum_mem fun k _ => A.smul_mem (A.pow_mem (A.smul_mem hA t) k) _
      exact ⟨⟨⟨_, hU⟩, hmem⟩, rfl⟩
    · intro h
      have hA : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ A := fun t => by
        obtain ⟨u, hu⟩ := h t; rw [← hu]; exact u.2
      have hU : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1 :=
        fun t => by obtain ⟨u, hu⟩ := h t; rw [← hu]; exact Matrix.mem_unitaryGroup_iff'.mp u.1.2
      have hd := hasDerivAt_exp_smul X
      refine ⟨?_, ?_⟩
      · have hlim := hd.tendsto_slope_zero
        refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun t => ?_)
        exact A.smul_mem (A.sub_mem (hA _) (hA _)) _
      · have h2 := hd.star.mul hd
        have h3 : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (star X * NormedSpace.exp ((0:ℝ) • X) + star (NormedSpace.exp ((0:ℝ) • X)) * X) 0 := by
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          exact (hU t).symm
        have h4 := h3.unique (hasDerivAt_const _ _)
        simp only [zero_smul, NormedSpace.exp_zero, mul_one, star_one, one_mul] at h4
        exact eq_neg_of_add_eq_zero_left h4

/-- The matrix commutator. -/
def br {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := X * Y - Y * X

section
variable {n : ℕ} (X Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
theorem br_skew : br X Y = -br Y X := by unfold br; abel
theorem br_add : br X (Y + Z) = br X Y + br X Z := by unfold br; noncomm_ring
theorem br_neg : br X (-Y) = -br X Y := by unfold br; noncomm_ring
theorem br_smul (r : ℝ) : br X (r • Y) = r • br X Y := by
  unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
theorem br_self : br X X = 0 := by unfold br; abel
end

/-- An `su(2)` triple spanning the Lie algebra makes it simple. -/
theorem isSimple_of_triple (g : GaugeGroup) (e₁ e₂ e₃ : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (hspan : ∀ X, X ∈ g.lieAlgebra ↔ ∃ a b c : ℝ, X = a • e₁ + b • e₂ + c • e₃)
    (h12 : br e₁ e₂ = (2:ℝ) • e₃) (h23 : br e₂ e₃ = (2:ℝ) • e₁) (h31 : br e₃ e₁ = (2:ℝ) • e₂)
    (hne : e₃ ≠ 0) : g.IsSimple := by
  have m1 : e₁ ∈ g.lieAlgebra := (hspan _).2 ⟨1, 0, 0, by simp⟩
  have m2 : e₂ ∈ g.lieAlgebra := (hspan _).2 ⟨0, 1, 0, by simp⟩
  have m3 : e₃ ∈ g.lieAlgebra := (hspan _).2 ⟨0, 0, 1, by simp⟩
  have h21 : br e₂ e₁ = -((2:ℝ) • e₃) := by rw [br_skew, h12]
  have h32 : br e₃ e₂ = -((2:ℝ) • e₁) := by rw [br_skew, h23]
  have h13 : br e₁ e₃ = -((2:ℝ) • e₂) := by rw [br_skew, h31]
  refine ⟨⟨e₁, m1, e₂, m2, ?_⟩, fun I hI hid => ?_⟩
  · change br e₁ e₂ ≠ 0; rw [h12]; simpa using hne
  have hb : ∀ X ∈ g.lieAlgebra, ∀ Y ∈ I, br X Y ∈ I := fun X hX Y hY => by
    exact hid X hX Y hY
  have unsc : ∀ (r : ℝ) (Y : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ), r ≠ 0 → r • Y ∈ I → Y ∈ I :=
    fun r Y hr h => by simpa [smul_smul, inv_mul_cancel₀ hr] using I.smul_mem r⁻¹ h
  have full : e₁ ∈ I → e₂ ∈ I → e₃ ∈ I → I = g.lieAlgebra := fun a b c => by
    refine le_antisymm hI fun X hX => ?_
    obtain ⟨x, y, z, rfl⟩ := (hspan X).1 hX
    exact I.add_mem (I.add_mem (I.smul_mem _ a) (I.smul_mem _ b)) (I.smul_mem _ c)
  -- one basis vector generates the others
  have g1 : e₁ ∈ I → I = g.lieAlgebra := fun h => by
    have k3 : e₃ ∈ I := unsc (-2) _ (by norm_num) (by have := hb _ m2 _ h; rwa [h21, ← neg_smul] at this)
    have k2 : e₂ ∈ I := unsc 2 _ (by norm_num) (by have := hb _ m3 _ h; rwa [h31] at this)
    exact full h k2 k3
  have g2 : e₂ ∈ I → I = g.lieAlgebra := fun h => g1 <|
    unsc (-2) _ (by norm_num) (by have := hb _ m3 _ h; rwa [h32, ← neg_smul] at this)
  have g3 : e₃ ∈ I → I = g.lieAlgebra := fun h => g1 <|
    unsc 2 _ (by norm_num) (by have := hb _ m2 _ h; rwa [h23] at this)
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨a, b, c, rfl⟩ := (hspan v).1 (hI hv)
  by_cases ha : a = 0
  · by_cases hb0 : b = 0
    · have hc : c ≠ 0 := fun hc => hv0 (by simp [ha, hb0, hc])
      exact g3 (unsc c _ hc (by simpa [ha, hb0] using hv))
    · -- [e₂, [e₃, v]] = 4 b e₃
      refine g3 (unsc (4 * b) _ (by positivity) ?_)
      have := hb _ m2 _ (hb _ m3 _ hv)
      simp only [br_add, br_smul, h31, h32, h21, br_self, smul_zero, add_zero, br_neg,
        smul_neg, neg_neg, zero_add] at this
      convert this using 1
      module
  · refine g2 (unsc (4 * a) _ (by positivity) ?_)
    have := hb _ m1 _ (hb _ m2 _ hv)
    simp only [br_add, br_smul, h13, h21, h23, br_self, smul_zero, add_zero, br_neg,
      smul_neg, neg_neg] at this
    convert this using 1
    module

/-- Quaternions as 2 by 2 matrices. -/
def quaternions : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1)}
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, star_add, star_mul', star_neg,
        star_star] <;> ring
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;> simp only [Matrix.add_apply, h1, h2, h3, h4, star_add]
    ring
  algebraMap_mem' := fun r => by
    constructor <;> simp [Matrix.algebraMap_matrix_apply]

/-- `SU(2)` in its fundamental representation. -/
def SU2 : GaugeGroup := ofAlgebra 1 quaternions (by
  rintro X ⟨h1, h2⟩
  constructor <;> simp [Matrix.star_apply, h1, h2])

/-- The group just defined really is `SU(2)`. -/
theorem mem_SU2_iff (u : UnitaryRepresentation 1) :
    u ∈ SU2.image ↔ (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  change (u.val 1 1 = star (u.val 0 0) ∧ u.val 1 0 = -star (u.val 0 1)) ↔ _
  have hu := Matrix.mem_unitaryGroup_iff.mp u.2
  have hu' := Matrix.mem_unitaryGroup_iff'.mp u.2
  constructor
  · rintro ⟨h1, h2⟩
    have := congrFun (congrFun hu 0) 0
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    rw [Matrix.det_fin_two, h1, h2, ← this]
    exact (by ring : _ = u.val 0 0 * star (u.val 0 0) + u.val 0 1 * star (u.val 0 1)).trans
      (Fin.sum_univ_two (fun x => u.val 0 x * star (u.val 0 x))).symm
  · intro hd
    have h : star u.val = u.val.adjugate := by
      calc star u.val = star u.val * (u.val * u.val.adjugate) := by
            rw [Matrix.mul_adjugate, hd]; simp
        _ = u.val.adjugate := by rw [← mul_assoc, hu', one_mul]
    rw [Matrix.adjugate_fin_two] at h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 0
    simp [Matrix.star_apply] at h0 h1
    exact ⟨by simp [h0], by simp [h1]⟩

theorem su2_span (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1)) ∧ star X = -X) ↔
      ∃ a b c : ℝ, X = a • !![Complex.I, 0; 0, -Complex.I] + b • !![0, 1; -1, 0] +
        c • !![0, Complex.I; Complex.I, 0] := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : (X 0 0).re = 0 := by
      have := congrArg Complex.re (congrFun (congrFun h3 0) 0)
      simp [Matrix.star_apply] at this; linarith
    refine ⟨(X 0 0).im, (X 0 1).re, (X 0 1).im, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h1, h2, h4]
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨⟨by simp, by simp; ring⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.star_apply]

theorem comm2_0 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] - !![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I] =
    (2:ℝ) • !![0, Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem comm2_1 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, Complex.I; Complex.I, 0] - !![0, Complex.I; Complex.I, 0] * !![0, 1; -1, 0] =
    (2:ℝ) • !![Complex.I, 0; 0, -Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem comm2_2 : (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![Complex.I, 0; 0, -Complex.I] - !![Complex.I, 0; 0, -Complex.I] * !![0, Complex.I; Complex.I, 0] =
    (2:ℝ) • !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem ne2 : (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h => by
  simpa using congrFun (congrFun h 0) 1

/-- `IsSimple` is inhabited: the quantifier in the target is not vacuous. -/
theorem SU2_isSimple : SU2.IsSimple := by
  refine isSimple_of_triple SU2 (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ?_ ?_ ?_ ?_ ?_
  · intro X
    change ((X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1)) ∧ star X = -X) ↔ _
    exact su2_span X
  exacts [comm2_0, comm2_1, comm2_2, ne2]

/-- Block matrices `diag(q, r)` with `q` a quaternion and `r` real. -/
def quaternionsReal : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1) ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧
    X 2 0 = 0 ∧ X 2 1 = 0 ∧ (X 2 2).im = 0}
  mul_mem' := by
    rintro a b ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨k1, k2, k3, k4, k5, k6, k7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, h7,
        k1, k2, k3, k4, k5, k6, k7] <;> ring
  add_mem' := by
    rintro a b ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨k1, k2, k3, k4, k5, k6, k7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [h1, h2, h3, h4, h5, h6, h7, k1, k2, k3, k4, k5, k6, k7]
    ring
  algebraMap_mem' := fun r => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.algebraMap_matrix_apply]

/-- `SU(2) × {1, -1}`, embedded as `diag(h, ε)` in `U(3)`. -/
def SU2xZ2 : GaugeGroup := ofAlgebra 2 quaternionsReal (by
  rintro X ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.star_apply, h1, h2, h3, h4, h5, h6, h7])

theorem su2xz2_span (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ((X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1) ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧
      X 2 0 = 0 ∧ X 2 1 = 0 ∧ (X 2 2).im = 0) ∧ star X = -X) ↔
      ∃ a b c : ℝ, X = a • !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] +
        b • !![0, 1, 0; -1, 0, 0; 0, 0, 0] + c • !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
    have h9 : (X 0 0).re = 0 := by
      have := congrArg Complex.re (congrFun (congrFun h8 0) 0)
      simp [Matrix.star_apply] at this; linarith
    have h10 : (X 2 2).re = 0 := by
      have := congrArg Complex.re (congrFun (congrFun h8 2) 2)
      simp [Matrix.star_apply] at this; linarith
    refine ⟨(X 0 0).im, (X 0 1).re, (X 0 1).im, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h9, h10]
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨⟨by simp, by simp; ring, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.star_apply]

theorem comm3_0 : (!![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) * !![0, 1, 0; -1, 0, 0; 0, 0, 0] - !![0, 1, 0; -1, 0, 0; 0, 0, 0] * !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] =
    (2:ℝ) • !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem comm3_1 : (!![0, 1, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) * !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] - !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] * !![0, 1, 0; -1, 0, 0; 0, 0, 0] =
    (2:ℝ) • !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem comm3_2 : (!![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) * !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] - !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] * !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] =
    (2:ℝ) • !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

theorem ne3 : (!![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ≠ 0 := fun h => by
  simpa using congrFun (congrFun h 0) 1

/-- `IsSimple` sees only the Lie algebra, so it admits disconnected groups with a finite
gauge factor. -/
theorem SU2xZ2_isSimple : SU2xZ2.IsSimple := by
  refine isSimple_of_triple SU2xZ2
    (!![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)
    (!![0, 1, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)
    (!![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ?_ ?_ ?_ ?_ ?_
  · intro X
    change ((X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1) ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧
      X 2 0 = 0 ∧ X 2 1 = 0 ∧ (X 2 2).im = 0) ∧ star X = -X) ↔ _
    exact su2xz2_span X
  exacts [comm3_0, comm3_1, comm3_2, ne3]

/-- A finite group (in particular the trivial one) has zero Lie algebra. -/
theorem lieAlgebra_eq_bot_of_finite (g : GaugeGroup) [Finite g.image] : g.lieAlgebra = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  have h := (g.generates X).1 hX
  set S := Set.range (fun u : g.image ↦ (u.1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))
  have hc : Continuous fun t : ℝ => NormedSpace.exp (t • X) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
  have hsub : (Set.range fun t : ℝ => NormedSpace.exp (t • X)).Subsingleton :=
    ((Set.finite_range _).subset (by rintro _ ⟨t, rfl⟩; exact h t)).countable.isTotallyDisconnected
      _ subset_rfl (isPreconnected_range hc)
  have hconst : ∀ t : ℝ, NormedSpace.exp (t • X) = 1 := fun t => by
    have := hsub ⟨t, rfl⟩ ⟨0, rfl⟩
    simpa using this
  have hd := hasDerivAt_exp_smul X
  exact hd.unique ((hasDerivAt_const (0:ℝ) 1).congr_of_eventuallyEq (Eventually.of_forall hconst))

/-- Finite and trivial groups are excluded by `IsSimple`. -/
theorem not_isSimple_of_finite (g : GaugeGroup) [Finite g.image] : ¬ g.IsSimple := by
  rintro ⟨⟨X, hX, Y, _, hXY⟩, _⟩
  rw [lieAlgebra_eq_bot_of_finite g, Submodule.mem_bot] at hX
  exact hXY (by simp [hX])

end PartA

section PartB

/-! ## Wilson weights -/
instance (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

instance (n : ℕ) : SecondCountableTopology (UnitaryRepresentation n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance (g : GaugeGroup) : SecondCountableTopology g.image :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance (n : ℕ) : CompactSpace (UnitaryRepresentation n) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hc : IsCompact (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1 :
      Set (Fin (n + 1) → Fin (n + 1) → ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hc.of_isClosed_subset ?_ fun U hU i _ j _ => ?_
  · have h : IsClosed {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ | U * star U = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have he : (Matrix.unitaryGroup (Fin (n + 1)) ℂ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) =
        {U | U * star U = 1} := Set.ext fun U => Matrix.mem_unitaryGroup_iff
    exact he ▸ h
  · simpa using entry_norm_bound_of_unitary hU i j

instance (g : GaugeGroup) : CompactSpace g.image :=
  isCompact_iff_compactSpace.1 g.imageClosed.isCompact

theorem continuous_boxEnergy {g : GaugeGroup} (L : Axis → ℕ+) :
    Continuous (boxEnergy : BoxConfiguration g L → ℝ) := by
  unfold boxEnergy boxPlaquette
  refine continuous_finsetSum _ fun p _ => continuous_const.sub (Continuous.div_const ?_ _)
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  exact continuous_subtype_val.comp (continuous_subtype_val.comp (by fun_prop))

theorem integrable_boxWeight {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (L : Axis → ℕ+) :
    Integrable (fun U : BoxConfiguration g L => Real.exp (-β * boxEnergy U))
      (Measure.pi fun _ => haar) := by
  haveI : BorelSpace (BoxConfiguration g L) := Pi.borelSpace
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_boxEnergy L))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem partitionFunction_pos {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (L : Axis → ℕ+) : 0 < partitionFunction g haar β L :=
  integral_exp_pos (integrable_boxWeight haar β L)

/-- The lattice law is a probability measure. -/
theorem wilsonLaw_isProbability {g : GaugeGroup} (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : IsProbabilityMeasure (wilsonLaw g l β haar) := by
  have hi := integrable_boxWeight haar β (fun _ => l)
  have hp := partitionFunction_pos haar β (fun _ => l)
  refine ⟨?_⟩
  change (Measure.withDensity (Measure.pi fun _ => haar) fun U : BoxConfiguration g (fun _ => l) =>
    ENNReal.ofReal (Real.exp (-β * boxEnergy U) / partitionFunction g haar β fun _ => l)) _ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun U => div_nonneg (Real.exp_nonneg _) hp.le), integral_div]
  rw [ENNReal.ofReal_eq_one]
  exact div_self hp.ne'

/-! ## The box test -/
theorem partitionFunction_zero {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (L : Axis → ℕ+) : partitionFunction g haar 0 L = 1 := by
  simp [partitionFunction]

/-- At `β = 0` the test holds on every box, for every group. -/
theorem boxTest_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (n : ℕ+) : BoxTest g haar 0 n := by
  simp only [BoxTest, partitionFunction_zero]
  norm_num

/-- `BoxPasses` sees only `beta` and `denominator`: Haar probability measure is unique. -/
theorem boxPasses_iff_of_eq {g : GaugeGroup} (C D : WilsonFamily g) (hb : C.beta = D.beta)
    (hd : C.denominator = D.denominator) : C.BoxPasses ↔ D.BoxPasses := by
  haveI := C.probability; haveI := D.probability
  haveI := C.invariantHaar; haveI := D.invariantHaar
  have hh : C.haar = D.haar := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  simp only [WilsonFamily.BoxPasses, hb, hd, hh]

/-- `running` for a bare schedule. -/
def Running (den : ℕ → ℕ+) (beta : ℕ → ℕ → ℝ) (slope : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
    |beta N p / Real.log (((den N).val : ℝ)⁻¹)⁻¹ - slope| < ε

/-- `running` cannot see any change `den → k · den` of the physical unit with
`log k = o(log den)`: the same couplings run with the same slope. -/
theorem running_drift {den : ℕ → ℕ+} {beta : ℕ → ℕ → ℝ} {slope : ℝ} (k : ℕ → ℕ+)
    (h : Running den beta slope) (hden : StrictMono fun N => (den N).val)
    (hk : Tendsto (fun N => Real.log (k N).val / Real.log (den N).val) atTop (𝓝 0)) :
    Running (fun N => k N * den N) beta slope := by
  intro ε hε
  have hinv : Tendsto (fun N => (1 + Real.log (k N).val / Real.log (den N).val)⁻¹) atTop (𝓝 1) := by
    simpa using (hk.const_add 1).inv₀ (by norm_num)
  have h1 : ∀ᶠ N in atTop, |(1 + Real.log (k N).val / Real.log (den N).val)⁻¹ - 1| <
      min 1 (ε / (4 * (|slope| + 1))) := by
    have := (Metric.tendsto_nhds.1 hinv) (min 1 (ε / (4 * (|slope| + 1)))) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [h (ε / 4) (by positivity), h1, eventually_gt_atTop 1] with N hN hq hN1 p
  have hd : 1 < (den N).val := lt_of_lt_of_le hN1 (hden.id_le N)
  have hlog : 0 < Real.log (den N).val := Real.log_pos (by exact_mod_cast hd)
  have hkpos : (0:ℝ) < (k N).val := by exact_mod_cast (k N).pos
  have hdpos : (0:ℝ) < (den N).val := by exact_mod_cast (den N).pos
  have hN' := hN p
  rw [inv_inv] at hN' ⊢
  set q := (1 + Real.log (k N).val / Real.log (den N).val)⁻¹ with hqdef
  have e : beta N p / Real.log ((k N * den N : ℕ+) : ℕ) = beta N p / Real.log (den N).val * q := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul hkpos.ne' hdpos.ne', hqdef]
    have hk0 : 0 ≤ Real.log (k N).val := Real.log_natCast_nonneg _
    have : Real.log (k N).val + Real.log (den N).val ≠ 0 := by positivity
    have : 1 + Real.log (k N).val / Real.log (den N).val ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  set b := beta N p / Real.log (den N).val
  have hq1 := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 := lt_of_lt_of_le hq (min_le_right _ _)
  have hs : |slope| * |q - 1| ≤ ε / 4 := by
    have h5 : 0 < |slope| + 1 := by positivity
    calc |slope| * |q - 1| ≤ (|slope| + 1) * (ε / (4 * (|slope| + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  calc |b * q - slope| = |(b - slope) * (q - 1) + (b - slope) + slope * (q - 1)| := by ring_nf
    _ ≤ |b - slope| * |q - 1| + |b - slope| + |slope| * |q - 1| := by
        rw [← abs_mul, ← abs_mul]; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε := by nlinarith [abs_nonneg (b - slope), abs_nonneg (q - 1)]

/-- Same couplings, physical unit changed by a constant integer factor. -/
def rescale {g : GaugeGroup} (C : WilsonFamily g) (k : ℕ+) : WilsonFamily g :=
  { C with
    denominator := fun N => k * C.denominator N
    denominatorStrict := fun a b h => by
      simpa [PNat.mul_coe] using Nat.mul_lt_mul_of_pos_left (C.denominatorStrict h) k.pos
    insertion := fun _ _ _ _ _ => 0 }

/-- Passing after the unit change is passing before it, at another box size. -/
theorem boxPasses_of_rescale {g : GaugeGroup} (C : WilsonFamily g) (k : ℕ+)
    (h : (rescale C k).BoxPasses) : C.BoxPasses := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R * k, hR.mono fun p hp => hp.mono fun N hN => ?_⟩
  rw [mul_assoc]; exact hN

end PartB

section PartC
open scoped Pointwise

/-! ## Riemann sums -/
/-- Flatten `n` spacetime points to `4 n` real coordinates. -/
def flat (n : ℕ) : EuclideanSpace ℝ (Σ _ : Fin n, Axis) ≃ₗᵢ[ℝ] Points n :=
  LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)

theorem flat_apply (n : ℕ) (x : (Σ _ : Fin n, Axis) → ℝ) (i : Fin n) (a : Axis) :
    flat n (WithLp.toLp 2 x) i a = x ⟨i, a⟩ := rfl

theorem integral_flat (n : ℕ) (F : Points n → ℂ) :
    ∫ x : (Σ _ : Fin n, Axis) → ℝ, F (flat n (WithLp.toLp 2 x)) = ∫ x, F x := by
  have h1 := (PiLp.volume_preserving_toLp (Σ _ : Fin n, Axis)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun y => F (flat n y))
  have h2 := (flat n).measurePreserving.integral_comp
    (flat n).toHomeomorph.measurableEmbedding F
  exact h1.trans h2

variable {g : GaugeGroup} (C : WilsonFamily g)

theorem mem_lattice_iff {ι : Type} [Fintype ι] (d : ℕ) (hd : 0 < d) (x : ι → ℝ) :
    x ∈ (d : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) ↔
      ∃ z : ι → ℤ, x = fun i => (d : ℝ)⁻¹ * (z i : ℝ) := by
  have hd' : (d:ℝ)⁻¹ ≠ 0 := by positivity
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ y).1 hy
    choose z hz using this
    refine ⟨z, funext fun i => ?_⟩
    have := hz i
    simp only [Pi.basisFun_repr] at this
    simp [← this]
  · rintro ⟨z, rfl⟩
    refine ⟨fun i => (z i : ℝ), ?_, by ext; simp⟩
    refine ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨z i, by simp⟩

/-- The physical position of a lattice configuration, in flat coordinates. -/
def embed (N p n : ℕ) (x : Fin n → Site (C.period p * C.denominator N)) :
    (Σ _ : Fin n, Axis) → ℝ :=
  fun ia => ((C.denominator N).val : ℝ)⁻¹ * (ZMod.valMinAbs (x ia.1 ia.2) : ℝ)

theorem embed_injective (N p n : ℕ) : Injective (embed C N p n) := fun x y h => by
  have hd1 : (0:ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  funext i a
  have h2 : (ZMod.valMinAbs (x i a) : ℝ) = ZMod.valMinAbs (y i a) :=
    mul_left_cancel₀ (inv_ne_zero hd1.ne') (congrFun h ⟨i, a⟩)
  exact ZMod.injective_valMinAbs (by exact_mod_cast h2)

/-- The open box of side `period p`. -/
def box (p n : ℕ) : Set ((Σ _ : Fin n, Axis) → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (-(((C.period p).val : ℝ) / 2)) (((C.period p).val : ℝ) / 2)

/-- The lattice of spacing `mesh N`. -/
def lattice (N n : ℕ) : Set ((Σ _ : Fin n, Axis) → ℝ) :=
  ((C.denominator N).val : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Σ _ : Fin n, Axis))) : Set _)

theorem embed_mem (N p n : ℕ) (x) : embed C N p n x ∈ lattice C N n :=
  (mem_lattice_iff _ (C.denominator N).pos _).2 ⟨fun ia => ZMod.valMinAbs (x ia.1 ia.2), rfl⟩

theorem box_lattice_subset (N p n : ℕ) : box C p n ∩ lattice C N n ⊆ Set.range (embed C N p n) := by
  rintro x ⟨hx, hl⟩
  have hd0 := (C.denominator N).pos
  have hd1 : (0:ℝ) < (C.denominator N).val := by exact_mod_cast hd0
  obtain ⟨z, rfl⟩ := (mem_lattice_iff _ hd0 x).1 hl
  refine ⟨fun i a => (Int.cast (z ⟨i, a⟩) : ZMod _), funext fun ia => ?_⟩
  have hz := hx ia trivial
  have hc : (C.period p * C.denominator N).val = (C.period p).val * (C.denominator N).val :=
    PNat.mul_coe _ _
  have : ZMod.valMinAbs (Int.cast (z ia) : ZMod (C.period p * C.denominator N).val) = z ia := by
    haveI : NeZero (C.period p * C.denominator N).val := ⟨PNat.ne_zero _⟩
    have h1 := mul_lt_mul_of_pos_left hz.1 hd1
    have h2 := mul_lt_mul_of_pos_left hz.2 hd1
    rw [← mul_assoc, mul_inv_cancel₀ hd1.ne'] at h1 h2
    have h1' : -(((C.period p).val * (C.denominator N).val : ℕ) : ℤ) < z ia * 2 := by
      rify; linarith
    have h2' : z ia * 2 ≤ (((C.period p).val * (C.denominator N).val : ℕ) : ℤ) := by
      rify; linarith
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    rw [hc]
    exact ⟨h1', h2'⟩
  change _ * (ZMod.valMinAbs (Int.cast (z ia) : ZMod _) : ℝ) = _
  rw [this]

theorem lattice_sum (N p n : ℕ) (G : ((Σ _ : Fin n, Axis) → ℝ) → ℂ)
    (hG : ∀ x, x ∉ box C p n → G x = 0) :
    (Summable fun x : ↑(box C p n ∩ lattice C N n) => G x) ∧
      ∑' x : ↑(box C p n ∩ lattice C N n), G x = ∑ x, G (embed C N p n x) := by
  have hind : (box C p n ∩ lattice C N n).indicator G =
      (Set.range (embed C N p n)).indicator G := by
    funext x
    by_cases hx : x ∈ box C p n
    · refine Set.indicator_eq_indicator ⟨fun h => box_lattice_subset C N p n h, ?_⟩ rfl
      rintro ⟨y, rfl⟩
      exact ⟨hx, embed_mem C N p n y⟩
    · classical
      rw [Set.indicator_apply, Set.indicator_apply, hG x hx, ite_self, ite_self]
  constructor
  · refine summable_subtype_iff_indicator.2 ?_
    rw [hind]
    exact summable_of_hasFiniteSupport ((Set.finite_range _).subset Set.support_indicator_subset)
  · rw [tsum_subtype, hind, ← tsum_subtype, tsum_range _ (embed_injective C N p n), tsum_fintype]

/-- Lattice sums of a test function supported inside the box converge to its integral. -/
theorem riemann (p : ℕ) {n : ℕ} (t : WilsonFamily.SeparatedTest n) (ht : C.suitable p t) :
    Tendsto (fun N => (C.mesh N : ℂ) ^ (4 * n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i))) atTop (𝓝 (∫ x, t x)) := by
  set s := box C p n with hs
  let G : ((Σ _ : Fin n, Axis) → ℝ) → ℂ := fun x => t (flat n (WithLp.toLp 2 x))
  have hG : Continuous G := t.continuous.comp ((flat n).continuous.comp (PiLp.continuous_toLp 2 _))
  have hGs : ∀ x, x ∉ s → G x = 0 := fun x hx => by
    by_contra h
    have := ht (subset_tsupport _ h)
    exact hx fun ia _ => this ia.1 ia.2
  have hbd : Bornology.IsBounded s :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  have hms : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hfr : volume (frontier s) = 0 :=
    Convex.addHaar_frontier _ (convex_pi fun _ _ => convex_Ioo _ _)
  have hsumm := fun N => (lattice_sum C N p n G hGs).1
  have hsum : ∀ N, (C.mesh N : ℂ) ^ (4 * n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) =
      (∑' x : ↑(s ∩ lattice C N n), G x) /
        ((C.denominator N).val : ℂ) ^ Fintype.card (Σ _ : Fin n, Axis) := fun N => by
    have hcard : Fintype.card (Σ _ : Fin n, Axis) = 4 * n := by simp [mul_comm]
    rw [(lattice_sum C N p n G hGs).2, hcard, div_eq_inv_mul, ← inv_pow]
    have : (C.mesh N : ℂ) = ((C.denominator N).val : ℂ)⁻¹ := by simp [WilsonFamily.mesh]
    rw [this]
    rfl
  have hden : Tendsto (fun N => (C.denominator N).val) atTop atTop :=
    C.denominatorStrict.tendsto_atTop
  have hsupp : HasCompactSupport G :=
    t.hasCompactSupport.comp_homeomorph
      ((PiLp.homeomorph 2 (fun _ : (Σ _ : Fin n, Axis) => ℝ)).symm.trans (flat n).toHomeomorph)
  have hint : Integrable G := hG.integrable_of_hasCompactSupport hsupp
  have hre := (tendsto_tsum_div_pow_atTop_integral s (fun x => (G x).re)
    (Complex.continuous_re.comp hG) hbd hms hfr).comp hden
  have him := (tendsto_tsum_div_pow_atTop_integral s (fun x => (G x).im)
    (Complex.continuous_im.comp hG) hbd hms hfr).comp hden
  have hvre : ∫ x in s, (G x).re = (∫ x, t x).re := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hGs x hx]; rfl),
      ← integral_flat]
    exact integral_re hint
  have hvim : ∫ x in s, (G x).im = (∫ x, t x).im := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hGs x hx]; rfl),
      ← integral_flat]
    exact integral_im hint
  rw [hvre] at hre
  rw [hvim] at him
  have := (((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I))
  rw [Complex.re_add_im] at this
  refine this.congr fun N => ?_
  rw [hsum N]
  have hs' := hsumm N
  apply Complex.ext
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_tsum hs']
    simp only [lattice, Function.comp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
    rfl
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_im, Complex.im_tsum hs']
    simp only [lattice, Function.comp, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add]
    rfl

end PartC

section PartD
open scoped Classical

theorem slots_separated {J : Type} [Fintype J] (o : Spacetime) (y : J → Spacetime) {c : ℝ}
    (hc : 0 < c) (hy : Hierarchy.Clear o y c) :
    (WithLp.toLp 2 ((Sum.elim (fun _ : Unit => o) y) ∘ (Fintype.equivFin (Unit ⊕ J)).symm) :
      Points (Fintype.card (Unit ⊕ J))) ∈ WilsonFamily.separated (Fintype.card (Unit ⊕ J)) := by
  change Injective ((Sum.elim (fun _ : Unit => o) y) ∘ (Fintype.equivFin (Unit ⊕ J)).symm)
  refine Injective.comp ?_ (Equiv.injective _)
  refine Injective.sumElim (fun _ _ _ => rfl) (fun i j hij => ?_) (fun _ j h => ?_)
  · by_contra hne
    have := hy.2 i j hne
    rw [hij, sub_self, norm_zero] at this
    linarith
  · have := hy.1 j
    rw [h, sub_self, norm_zero] at this
    linarith

/-! ## The lattice side does not constrain the Wightman theory -/

/-- Named hypothesis, true of every hierarchy whose correlations are multilinear: on
separated points a selected correlation with a zero field in it vanishes. The published
specification does not state it. -/
def ZeroTagsVanish {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
    (∃ i, (a i).2 = 0) → T.correlation (some T.selected) a x = 0

section decouple
variable {g : GaugeGroup} {C₀ : WilsonFamily g} (T : Hierarchy C₀) (C₁ : WilsonFamily g)

/-- One on the zero field of dimension zero, zero on every other tag. -/
def marker (a : T.Tag) : ℂ := if a.1 = 0 ∧ a.2 = 0 then 1 else 0

/-- Periods, spacings, couplings and Haar measure of `C₁`, with insertions that are
constants and do not look at the gauge field. -/
def decoupledFamily : WilsonFamily g :=
  { C₁ with
    Token := T.Tag
    insertion := fun _ _ v _ _ => marker T v }

theorem decoupledFamily_regular {slope : ℝ} (hs : 0 < slope)
    (h : Running C₁.denominator C₁.beta slope) :
    WilsonRegularity (decoupledFamily T C₁) where
  running := ⟨slope, hs, h⟩
  continuous _ _ _ _ := continuous_const
  invariant _ _ _ _ _ _ := rfl
  localSupport _ := ⟨∅, fun _ _ _ _ _ _ => rfl⟩

/-- Two characters. -/
abbrev TwoPoint := ↥({0, 1} : Set ℝ)
def z0 : TwoPoint := ⟨0, by simp⟩
def z1 : TwoPoint := ⟨1, by simp⟩
theorem z1_ne : z1 ≠ z0 := fun h => by simpa [z0, z1] using congrArg Subtype.val h
theorem twoPoint_cases (s : TwoPoint) : s = z0 ∨ s = z1 := by
  obtain ⟨x, hx⟩ := s
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext hx)

def halfMeasure : Measure TwoPoint :=
  (1/2 : ENNReal) • Measure.dirac z0 + (1/2 : ENNReal) • Measure.dirac z1

/-- The selected character carries the correlations of `T`; the average over characters
carries the constants seen by the lattice. -/
def decoupledCorrelation {n : ℕ} (s : Option TwoPoint) (a : Fin n → T.Tag) (x : Points n) : ℂ :=
  match s with
  | none => ∏ i, marker T (a i)
  | some c => if c = z0 then T.correlation (some T.selected) a x
      else 2 * ∏ i, marker T (a i) - T.correlation (some T.selected) a x

def decoupled : Hierarchy (decoupledFamily T C₁) where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  toLabel := T.toLabel
  project := id
  Character := TwoPoint
  phaseMeasure := halfMeasure
  selected := z0
  correlation := decoupledCorrelation T
  continuation := T.continuation
  Channel d := T.Channel d ⊕ PLift (d = 0)
  actor d := Sum.elim (T.actor d) (fun _ => 0)
  coefficient a j := Sum.elim
    (fun i x o => if j = 0 ∧ T.actor j i = 0 then 0 else T.coefficient a j i x o)
    (fun _ _ _ => ∏ i, marker T (a i))
  centeredTrace := T.centeredTrace

theorem integral_half (f : TwoPoint → ℂ) :
    ∫ s, f s ∂halfMeasure = (1/2) * (f z0 + f z1) := by
  unfold halfMeasure
  have hi : ∀ z : TwoPoint, Integrable f ((1/2 : ENNReal) • Measure.dirac z) := fun z =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac]
  simp
  ring

theorem halfMeasure_open : halfMeasure.IsOpenPosMeasure := ⟨fun U _ hne h0 => by
  obtain ⟨s, hs⟩ := hne
  simp only [halfMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero,
    mul_eq_zero] at h0
  rcases twoPoint_cases s with rfl | rfl
  · have h1 : z0 ∉ U := by simpa using h0.1
    exact h1 hs
  · have h1 : z1 ∉ U := by simpa using h0.2
    exact h1 hs⟩

theorem decoupled_reconstructed (h : T.Reconstructed) : (decoupled T C₁).Reconstructed where
  axioms := h.axioms
  faithful := h.faithful
  injective := h.injective
  acts := h.acts
  covers := h.covers
  represents := surjective_id
  normalized := ⟨by
    change halfMeasure univ = 1
    simp [halfMeasure, ENNReal.inv_two_add_inv_two]⟩
  fullSupport := halfMeasure_open
  permutation s n a x hx π := by
    have hp : ∏ i, marker T ((a ∘ π) i) = ∏ i, marker T (a i) :=
      Equiv.prod_comp π fun i => marker T (a i)
    have hT := h.permutation (some T.selected) a x hx π
    match s with
    | none => exact hp
    | some c =>
      by_cases hc : c = z0
      · exact ((if_pos hc).trans hT).trans (if_pos hc).symm
      · exact ((if_neg hc).trans (congrArg₂ (fun u v : ℂ => 2 * u - v) hp hT)).trans
          (if_neg hc).symm
  smooth s n a := by
    have hT := h.smooth (some T.selected) a
    match s with
    | none => exact contDiffOn_const
    | some c =>
      by_cases hc : c = z0
      · exact hT.congr fun x _ => if_pos hc
      · exact (contDiffOn_const.sub hT).congr fun x _ => if_neg hc
  characterContinuity _ _ _ := continuous_of_discreteTopology (α := TwoPoint)
  mixture a x _ := by
    refine (integral_half _).trans ?_
    simp only [decoupled, decoupledCorrelation, if_true, if_neg z1_ne]
    ring
  analytic := h.analytic
  root v x hx := (h.root v x hx).trans (if_pos rfl).symm
  boundary := h.boundary

theorem decoupled_traceTest (h : T.TraceTest) : (decoupled T C₁).TraceTest := by
  have e : (decoupled T C₁).traceTwo = T.traceTwo := funext fun r => if_pos rfl
  exact ⟨h.centered, h.amplitudePositive, by rw [e]; exact h.shortDistance,
    by rw [e]; exact h.excludes⟩

theorem decoupled_none {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (x : I → Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) :
    (decoupled T C₁).grouped none a x b y = (∏ i, marker T (a i)) * ∏ j, marker T (b j) := by
  change ∏ i, marker T ((Sum.elim a b) ((Fintype.equivFin (I ⊕ J)).symm i)) = _
  rw [Equiv.prod_comp (Fintype.equivFin (I ⊕ J)).symm fun s => marker T (Sum.elim a b s),
    Fintype.prod_sum_type]
  rfl

theorem decoupled_z0 {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (x : I → Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) :
    (decoupled T C₁).grouped (some z0) a x b y = T.grouped (some T.selected) a x b y :=
  if_pos rfl

theorem decoupled_z1 {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (x : I → Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) :
    (decoupled T C₁).grouped (some z1) a x b y =
      2 * (decoupled T C₁).grouped none a x b y - T.grouped (some T.selected) a x b y :=
  if_neg z1_ne

theorem sum_plift (D : ℕ) (c : ℂ) :
    ∑ j : Fin (D + 1), ∑ _i : PLift (j.val = 0), c = c := by
  rw [Fin.sum_univ_succ]
  simp

theorem grouped_zero (hz : ZeroTagsVanish T) {J : Type} [Fintype J] (d : ℕ) (b : J → T.Tag)
    (o : Spacetime) (y : J → Spacetime) {c : ℝ} (hc : 0 < c) (hy : Hierarchy.Clear o y c) :
    T.grouped (some T.selected) (fun _ : Unit => ⟨d, 0⟩) (fun _ => o) b y = 0 := by
  refine hz _ _ _ (slots_separated o y hc hy) ⟨Fintype.equivFin (Unit ⊕ J) (Sum.inl ()), ?_⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]; rfl

theorem decoupled_ope (hz : ZeroTagsVanish T) (h : T.OperatorProductExpansion) :
    (decoupled T C₁).OperatorProductExpansion where
  coefficients {I} _ a M η ε hM hη hε j i := by
    match i with
    | Sum.inl i =>
      filter_upwards [h.coefficients a M η ε hM hη hε j i, self_mem_nhdsWithin] with r hr h0 x o hx
      change ‖if j = 0 ∧ T.actor j i = 0 then (0:ℂ) else T.coefficient a j i x o‖ ≤ _
      split_ifs
      · rw [norm_zero]; exact Real.rpow_nonneg (le_of_lt h0) _
      · exact hr x o hx
    | Sum.inr ⟨hj⟩ =>
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr x o _
      change ‖∏ i, marker T (a i)‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)
      by_cases hall : ∀ i, (a i).1 = 0 ∧ (a i).2 = 0
      · have hw : T.weight a = 0 := Finset.sum_eq_zero fun i _ => by simp [(hall i).1]
        have h1 : ∏ i, marker T (a i) = 1 := Finset.prod_eq_one fun i _ => if_pos (hall i)
        rw [h1, norm_one, hw, hj]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by simp; linarith)
      · obtain ⟨i, hi⟩ := not_forall.1 hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), norm_zero]
        exact Real.rpow_nonneg hr.1.le _
  remainder {I J} _ _ a b M η c ε hM hη hc hε D := by
    filter_upwards [h.remainder a b M η c ε hM hη hc hε D, self_mem_nhdsWithin]
      with r hr h0 x o y hx hy s
    have hrn : 0 ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε) := Real.rpow_nonneg (le_of_lt h0) _
    have key := hr x o y hx hy (some T.selected)
    let G : Option TwoPoint → T.Tag → ℂ := fun s q =>
      (decoupled T C₁).grouped s (fun _ : Unit => q) (fun _ => o) b y
    let S : Option TwoPoint → ℂ := fun s => ∑ j : Fin (D+1),
      (∑ i : T.Channel j.val,
        (if j.val = 0 ∧ T.actor j.val i = 0 then 0 else T.coefficient a j.val i x o) *
          G s ⟨j.val, T.actor j.val i⟩ +
      ∑ _i : PLift (j.val = 0), (∏ i, marker T (a i)) * G s ⟨j.val, 0⟩)
    have hS : ∀ s, ∑ j : Fin (D+1), ∑ i : (decoupled T C₁).Channel j.val,
        (decoupled T C₁).coefficient a j.val i x o * (decoupled T C₁).grouped s
          (fun _ : Unit => ⟨j.val, (decoupled T C₁).actor j.val i⟩) (fun _ => o) b y = S s :=
      fun s => Finset.sum_congr rfl fun j _ => Fintype.sum_sum_type _
    rw [hS]
    change _ ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)
    have hG : ∀ q, G none q = marker T q * ∏ k, marker T (b k) := fun q => by
      exact (decoupled_none T C₁ (fun _ : Unit => q) (fun _ => o) b y).trans (by simp)
    have hG0 : ∀ d, G (some z0) ⟨d, 0⟩ = 0 := fun d =>
      (decoupled_z0 T C₁ _ _ _ _).trans (grouped_zero T hz d b o y hc hy)
    have hnone : S none = (decoupled T C₁).grouped none a x b y := by
      refine Eq.trans ?_ (decoupled_none T C₁ a x b y).symm
      refine Eq.trans ?_ (sum_plift D ((∏ i, marker T (a i)) * ∏ j, marker T (b j)))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_zero fun i _ => ?_, zero_add]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hG, marker, if_pos ⟨i.down, rfl⟩, one_mul]
      · rw [hG, marker]
        split_ifs <;> simp
    have hsel : S (some z0) = ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
          T.grouped (some T.selected) (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (PLift (j.val = 0))))
        (fun i _ => by rw [hG0, mul_zero]), add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hh
      · rw [hh.2, grouped_zero T hz j.val b o y hc hy, mul_zero, zero_mul]
      · exact congrArg _ (decoupled_z0 T C₁ _ _ _ _)
    have hz1 : S (some z1) = 2 * S none - S (some z0) := by
      have hq : ∀ q, G (some z1) q = 2 * G none q - G (some z0) q := fun q =>
        (decoupled_z1 T C₁ _ _ _ _).trans
          (congrArg (fun u : ℂ => 2 * G none q - u) (decoupled_z0 T C₁ _ _ _ _).symm)
      simp only [S, hq, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
    match s with
    | none =>
      exact (congrArg norm (sub_eq_zero.2 hnone.symm)).trans_le (norm_zero.trans_le hrn)
    | some s =>
      rcases twoPoint_cases s with rfl | rfl
      · exact (congrArg norm (congrArg₂ (fun u v : ℂ => u - v)
          (decoupled_z0 T C₁ a x b y) hsel)).trans_le key
      · have h1 := decoupled_z1 T C₁ a x b y
        have e : (decoupled T C₁).grouped (some z1) a x b y - S (some z1) =
            -(T.grouped (some T.selected) a x b y - ∑ j : Fin (D+1), ∑ i : T.Channel j.val,
              T.coefficient a j.val i x o * T.grouped (some T.selected)
                (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y) := by
          linear_combination h1 - hz1 - 2 * hnone + hsel
        exact (congrArg norm e).trans_le ((norm_neg _).trans_le key)

theorem eventually_suitable (order : ℕ → ℕ) (ho : StrictMono order) {n : ℕ}
    (t : WilsonFamily.SeparatedTest n) : ∀ᶠ k : ℕ in atTop, C₁.suitable (order k) t := by
  have hb : Bornology.IsBounded (tsupport t) := t.hasCompactSupport.isCompact.isBounded
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M)
  filter_upwards [eventually_ge_atTop K] with k hk x hx i a
  have h1 : |x i a| ≤ M := (PiLp.norm_apply_le (x i) a).trans
    ((PiLp.norm_apply_le x i).trans (hM x hx))
  have h2 : (k : ℝ) ≤ (C₁.period (order k)).val := by
    exact_mod_cast (ho.id_le k).trans (C₁.periodStrict.id_le _)
  have h3 : (K : ℝ) ≤ k := by exact_mod_cast hk
  have := abs_le.1 h1
  constructor <;> linarith

theorem decoupled_converges (order : ℕ → ℕ) (ho : StrictMono order) :
    (decoupledFamily T C₁).Converges order
      (fun v => (decoupled T C₁).correlation none ((decoupled T C₁).project ∘ v)) := by
  intro n v t
  refine ⟨eventually_suitable (decoupledFamily T C₁) order ho t,
    fun _ => ∫ x, t x * ∏ i, marker T (v i), fun p hp => ?_, tendsto_const_nhds⟩
  have hm : ∀ N x, (decoupledFamily T C₁).finiteMoment N p v x = ∏ i, marker T (v i) := by
    intro N x
    haveI := C₁.probability
    haveI := wilsonLaw_isProbability (g := g) (C₁.period p * C₁.denominator N) (C₁.beta N p) C₁.haar
    change ∫ _U, ∏ i, marker T (v i)
      ∂wilsonLaw g (C₁.period p * C₁.denominator N) (C₁.beta N p) C₁.haar = _
    simp
  have hl := (riemann (decoupledFamily T C₁) p t hp).mul_const (∏ i, marker T (v i))
  rw [← integral_mul_const] at hl
  refine hl.congr fun N => ?_
  simp only [WilsonFamily.smear, hm, ← Finset.sum_mul, mul_assoc]

/-- **Decoupling.** From any hierarchy with the reconstruction, OPE and trace clauses, on any
family, and any other family `C₁` of the same group, one gets a family with the couplings
of `C₁` and constant insertions, on which the *same Wightman theory* has all `Properties`. -/
theorem decoupling (hz : ZeroTagsVanish T) (hr : T.Reconstructed)
    (ho : T.OperatorProductExpansion) (ht : T.TraceTest) (order : ℕ → ℕ) (hord : StrictMono order) :
    (decoupled T C₁).Properties order :=
  ⟨decoupled_converges T C₁ order hord, decoupled_reconstructed T C₁ hr,
    decoupled_ope T C₁ hz ho, decoupled_traceTest T C₁ ht⟩

end decouple

end PartD

section PartE

/-! ## Consequences of decoupling -/

/-- A hierarchy, on *some* family, with everything in `Properties` except the lattice clause. -/
structure LatticeFree {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : Prop where
  zeroTags : ZeroTagsVanish T
  reconstruction : T.Reconstructed
  ope : T.OperatorProductExpansion
  nonfree : T.TraceTest

/-- Some schedule of couplings runs with positive slope and passes the box test. The
continuum theory does not occur in this statement. -/
def PassingSchedule (g : GaugeGroup) : Prop := ∃ C : WilsonFamily g,
  (∃ slope, 0 < slope ∧ Running C.denominator C.beta slope) ∧ C.BoxPasses

/-- INPUT 1 splits into two unrelated halves: any theory and any passing schedule. -/
theorem constructionPassingBox_of_unrelated
    (h : ∀ g : GaugeGroup, g.IsSimple → PassingSchedule g ∧
      ∃ (C : WilsonFamily g) (T : Hierarchy C), LatticeFree T) : ConstructionPassingBox := by
  intro g hg
  obtain ⟨⟨C₁, ⟨s, hs, hrun⟩, hpass⟩, C, T, hT⟩ := h g hg
  exact ⟨decoupledFamily T C₁, decoupledFamily_regular T C₁ hs hrun, hpass, fun p hp =>
    ⟨id, strictMono_id, decoupled T C₁, decoupling T C₁ hT.zeroTags hT.reconstruction hT.ope
      hT.nonfree _ hp⟩⟩

/-- INPUT 2 forces a gap in every theory of the class, on families that never pass. -/
theorem BoxTransfer.universal (bt : BoxTransfer) {g : GaugeGroup} (hg : g.IsSimple)
    (hs : PassingSchedule g) {C : WilsonFamily g} (T : Hierarchy C) (hT : LatticeFree T) :
    ∃ Δ : ℝ, 0 < Δ ∧ T.theory.EnergyGap Δ := by
  obtain ⟨C₁, ⟨s, hs, hrun⟩, hpass⟩ := hs
  exact bt g (decoupledFamily T C₁) hg (decoupledFamily_regular T C₁ hs hrun) hpass id
    (decoupled T C₁) strictMono_id
    (decoupling T C₁ hT.zeroTags hT.reconstruction hT.ope hT.nonfree _ strictMono_id)

/-- Named hypothesis: a gapless theory of the class exists. Expected example: a
Yang–Mills theory tensored with a free massless scalar, keeping the same trace field. -/
def GaplessCompanion (g : GaugeGroup) : Prop := ∃ (C : WilsonFamily g) (T : Hierarchy C),
  LatticeFree T ∧ ¬ ∃ Δ : ℝ, 0 < Δ ∧ T.theory.EnergyGap Δ

theorem not_boxTransfer {g : GaugeGroup} (hg : g.IsSimple) (hs : PassingSchedule g)
    (hc : GaplessCompanion g) : ¬ BoxTransfer := by
  rintro bt
  obtain ⟨C, T, hT, hno⟩ := hc
  exact hno (BoxTransfer.universal bt hg hs T hT)

/-- Given one gapless companion, INPUTS 1 and 2 contradict each other. -/
theorem inputs_inconsistent {g : GaugeGroup} (hg : g.IsSimple) (hc : GaplessCompanion g)
    (box : ConstructionPassingBox) (transfer : BoxTransfer) : False := by
  obtain ⟨C, reg, pass, _⟩ := box g hg
  exact not_boxTransfer hg ⟨C, reg.running, pass⟩ hc transfer

/-- A family with couplings `log (1 / mesh)`, for every group. -/
def plainFamily (g : GaugeGroup) : WilsonFamily g where
  period p := p.succPNat
  denominator N := N.succPNat
  periodStrict _ _ h := Nat.succ_lt_succ h
  denominatorStrict _ _ h := Nat.succ_lt_succ h
  beta N _ := Real.log (N.succPNat.val : ℝ)
  haar := Measure.haarMeasure ⊤
  probability := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts g.image))⟩
  invariantHaar := inferInstance
  Token := Empty
  insertion _ _ v := v.elim

theorem plainFamily_running (g : GaugeGroup) :
    Running (plainFamily g).denominator (plainFamily g).beta 1 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with N hN p
  have : Real.log (N.succPNat.val : ℝ) ≠ 0 := (Real.log_pos (by
    have : 1 < N.succPNat.val := Nat.succ_lt_succ hN
    exact_mod_cast this)).ne'
  change |Real.log (N.succPNat.val : ℝ) / Real.log ((N.succPNat.val : ℝ)⁻¹)⁻¹ - 1| < ε
  rw [inv_inv, div_self this]; simpa using hε

/-- The target needs no lattice input: any gapped theory of the class will do, whatever
lattice (if any) it came from. -/
theorem existenceAndMassGap_of_latticeFree
    (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (C : WilsonFamily g) (T : Hierarchy C),
      LatticeFree T ∧ T.theory.HasMassGap) : ExistenceAndMassGap := by
  intro g hg
  obtain ⟨C, T, hT, hgap⟩ := h g hg
  exact ⟨decoupledFamily T (plainFamily g),
    decoupledFamily_regular T _ one_pos (plainFamily_running g), fun p hp =>
    ⟨id, strictMono_id, decoupled T (plainFamily g), decoupling T _ hT.zeroTags
      hT.reconstruction hT.ope hT.nonfree _ hp, hgap⟩⟩

/-! ## The mass-gap clause -/

/-- Given the axioms, `finite` says exactly that the Hilbert space is larger than the
vacuum line. -/
theorem bddAbove_energyGap_iff {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (h : T.Axioms) : BddAbove {Δ : ℝ | T.EnergyGap Δ} ↔
      ∃ ψ : H.carrier, ∀ c : ℂ, c • T.fields.vacuum.1 ≠ ψ := by
  refine ⟨fun hb => ?_, fun ⟨ψ, hψ⟩ => WightmanTheory.bddAbove_energyGap h.w0 hψ⟩
  by_contra hno
  push Not at hno
  refine not_bddAbove_univ (α := ℝ) (hb.mono fun Δ _ => ?_)
  have hinv : ∀ x (ψ : H.carrier), T.translations.operator x ψ = ψ := fun x ψ => by
    obtain ⟨c, rfl⟩ := hno ψ
    rw [map_smul, ← T.translationCompatibility, h.w2.vacuumInvariant]
  have hwin := measurableSet_energyWindow Δ
  ext ψ
  have hd : T.energyMomentum.diagonal ψ =
      (T.energyMomentum.diagonal ψ univ) • Measure.dirac (0 : Spacetime) := by
    haveI := T.energyMomentum.finite ψ
    haveI : IsFiniteMeasure ((T.energyMomentum.diagonal ψ univ) • Measure.dirac (0 : Spacetime)) :=
      ⟨by simp [measure_lt_top]⟩
    refine Measure.ext_of_charFun (funext fun x => ?_)
    have h0 := h.w0.spectralRepresentation ψ 0
    rw [h.w0.spectralRepresentation, hinv, charFun_apply, integral_smul_measure, integral_dirac]
    rw [hinv, charFun_zero] at h0
    rw [← h0]
    simp [Measure.real]
  have h0 : (T.energyMomentum.diagonal ψ) (energyWindow Δ) = 0 := by
    rw [hd]
    have : (0 : Spacetime) ∉ energyWindow Δ := fun h => lt_irrefl (0:ℝ) (by simpa [time] using h.1)
    simp [hwin, this]
  have h1 := T.energyMomentum.diagonalIdentity hwin ψ
  rw [Measure.real, h0] at h1
  set P := T.energyMomentum.projection (energyWindow Δ) with hP
  have hidem : P (P ψ) = P ψ := by
    have := T.energyMomentum.intersection hwin hwin
    rw [inter_self] at this
    exact DFunLike.congr_fun this ψ
  have hsa : P.adjoint = P := T.energyMomentum.selfAdjoint hwin
  have h2 : ⟪P ψ, P ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa, hidem, ← h1]; simp
  simpa using h2

/-- Named hypothesis: boundary values determine the trace two-point function. -/
def TraceBoundaryUnique {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  (∀ tests : Fin 2 → TestFunction,
    T.theory.fields.vacuumExpectation (fun _ => T.toLabel 4 T.centeredTrace) tests = 0) →
  ∀ᶠ r : ℝ in 𝓝[>] 0, T.traceTwo r = 0

/-- INPUT 3 reduces to that uniqueness statement: the trace test forbids a Hilbert space
equal to the vacuum line. -/
theorem excited_of_boundaryUnique {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hr : T.Reconstructed) (ht : T.TraceTest) (hu : TraceBoundaryUnique T) :
    ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ := by
  by_contra hno
  push Not at hno
  have hz : ∀ f, T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum = 0 := by
    intro f
    obtain ⟨c, hc⟩ := hno (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f
      T.theory.fields.vacuum).1
    have h1 := ht.centered f
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hr.axioms.w1.domain.normalizedVacuum] at h1
    have : c = 0 := by simpa using h1
    exact Subtype.ext (by rw [← hc, this, zero_smul]; rfl)
  have h2 := hu fun tests => by
    simp [FieldSystem.vacuumExpectation, FieldSystem.vector, List.ofFn_succ, hz]
  have h3 := ht.shortDistance.congr' (h2.mono fun r hr => by rw [hr, smul_zero])
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h5 := ht.amplitudePositive
  exact h5.ne' (by exact_mod_cast h4)

/-! ## Zero insertions are excluded -/

theorem none_eq_zero {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hins : ∀ N p v x U, C.insertion N p v x U = 0) {order : ℕ → ℕ} (h : T.Properties order)
    {n : ℕ} (hn : n ≠ 0) (a : Fin n → T.Tag) (x : Points n)
    (hx : x ∈ WilsonFamily.separated n) : T.correlation none a x = 0 := by
  choose v hv using fun i => h.reconstruction.represents (a i)
  obtain rfl : T.project ∘ v = a := funext hv
  have hc := (h.reconstruction.smooth none (T.project ∘ v)).continuousOn
  have hU : IsOpen (WilsonFamily.separated n : Set (Points n)) := (WilsonFamily.separated n).2
  have hm : ∀ N p y, C.finiteMoment N p v y = 0 := fun N p y => by
    unfold WilsonFamily.finiteMoment
    simp [hins, hn]
  have hint : ∀ t : WilsonFamily.SeparatedTest n,
      ∫ y, t y * T.correlation none (T.project ∘ v) y = 0 := fun t => by
    obtain ⟨hs, row, h1, h2⟩ := h.wilson n v t
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hs.mono fun k hk => ?_))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun N => ?_) (h1 _ hk)
    simp [WilsonFamily.smear, hm]
  have hae : ∀ᵐ y : Points n, y ∈ (WilsonFamily.separated n : Set (Points n)) →
      T.correlation none (T.project ∘ v) y = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn hU.measurableSet) fun f hf hfc hfs => ?_
    let t : WilsonFamily.SeparatedTest n :=
      ⟨fun y => (f y : ℂ), Complex.ofRealCLM.contDiff.comp hf,
        hfc.comp_left (g := Complex.ofReal) rfl,
        (closure_mono (support_comp_subset (g := Complex.ofReal) rfl f)).trans hfs⟩
    simpa [t] using hint t
  have he := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Points n)))
    (g := fun _ => (0:ℂ)) ((ae_restrict_iff' hU.measurableSet).2 hae) hU hc continuousOn_const
  exact he hx

theorem none_eq_one {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    {order : ℕ → ℕ} (h : T.Properties order) (a : Fin 0 → T.Tag) (x : Points 0) :
    T.correlation none a x = 1 := by
  haveI := C.probability
  let t : WilsonFamily.SeparatedTest 0 :=
    ⟨fun _ => 1, contDiff_const, HasCompactSupport.of_compactSpace _,
      fun y _ => fun i => i.elim0⟩
  obtain ⟨hs, row, h1, h2⟩ := h.wilson 0 Fin.elim0 t
  have hcor : ∀ y, T.correlation none (T.project ∘ Fin.elim0) y = T.correlation none a x :=
    fun y => by congr 1 <;> exact Subsingleton.elim _ _
  have hm : ∀ N p y, C.finiteMoment N p (Fin.elim0 : Fin 0 → C.Token) y = 1 := fun N p y => by
    haveI := wilsonLaw_isProbability (g := g) (C.period p * C.denominator N) (C.beta N p) C.haar
    simp [WilsonFamily.finiteMoment]
  have h3 : ∫ y : Points 0, t y * T.correlation none (T.project ∘ Fin.elim0) y =
      ∫ y : Points 0, t y := by
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hs.mono fun k hk => ?_))
    refine tendsto_nhds_unique (riemann C _ t hk) ((h1 _ hk).congr fun N => ?_)
    simp [WilsonFamily.smear, hm]
  simp only [hcor] at h3
  have hv : (volume : Measure (Points 0)).real univ ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨isOpen_univ.measure_ne_zero _ ⟨0, trivial⟩, isCompact_univ.measure_ne_top⟩
  have h4 : ((volume : Measure (Points 0)).real univ : ℂ) * T.correlation none a x =
      (volume : Measure (Points 0)).real univ := by
    simpa [t] using h3
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hv) (h4.trans (mul_one _).symm)

/-- Zero insertions cannot satisfy `Properties`: the OPE with no operators at all needs a
nonzero one-point function (the identity). Constants, by `decoupling`, do. -/
theorem not_properties_of_zero_insertions {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hins : ∀ N p v x U, C.insertion N p v x U = 0) (order : ℕ → ℕ) :
    ¬ T.Properties order := by
  intro h
  have hrem := h.ope.remainder (I := Empty) (J := Empty) Empty.elim Empty.elim 1 1 1 (1/2)
    zero_le_one one_pos one_pos (by norm_num) 0
  obtain ⟨r, hr, hr0⟩ := (hrem.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hy : Hierarchy.Clear (0 : Spacetime) (Empty.elim : Empty → Spacetime) 1 :=
    ⟨fun i => i.elim, fun i => i.elim⟩
  have key := hr Empty.elim 0 Empty.elim ⟨fun i => i.elim, fun i => i.elim⟩ hy none
  have h1 : ∀ q : T.Tag, T.grouped none (fun _ : Unit => q) (fun _ => 0) Empty.elim Empty.elim = 0 :=
    fun q => none_eq_zero T hins h (by simp) _ _ (slots_separated 0 _ one_pos hy)
  have h2 : ∀ m (hm : m = 0) (a : Fin m → T.Tag) x, T.correlation none a x = 1 := by
    rintro m rfl a x; exact none_eq_one T h a x
  have h3 : T.grouped none (Empty.elim : Empty → T.Tag) Empty.elim Empty.elim Empty.elim = 1 :=
    h2 _ (by simp) _ _
  simp only [h1, mul_zero, Finset.sum_const_zero, sub_zero, h3, norm_one] at key
  have hw : T.weight (Empty.elim : Empty → T.Tag) = 0 := by simp [Hierarchy.weight]
  rw [hw] at key
  exact absurd key (not_le.2 (Real.rpow_lt_one hr0.1.le hr0.2 (by norm_num)))

end PartE

section PartF

/-! ## An explicit failure of the box test -/

/-- `Z₂ = {1, -1}` as a subgroup of `U(1)`. -/
def Z2 : GaugeGroup := ofAlgebra 0
  { carrier := {X : Matrix (Fin 1) (Fin 1) ℂ | (X 0 0).im = 0}
    mul_mem' := fun {a b} ha hb => by
      have ha' : (a 0 0).im = 0 := ha
      have hb' : (b 0 0).im = 0 := hb
      simp [Matrix.mul_apply, ha', hb']
    add_mem' := fun {a b} ha hb => by
      have ha' : (a 0 0).im = 0 := ha
      have hb' : (b 0 0).im = 0 := hb
      simp [ha', hb']
    algebraMap_mem' := fun r => by simp [Matrix.algebraMap_matrix_apply] }
  (fun X hX => by
    have hX' : (X 0 0).im = 0 := hX
    simp [Matrix.star_apply, hX'])

/-- The sign of an element of `Z₂`. -/
def sgn (u : Z2.image) : ℂ := (u.1.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0

theorem sgn_cases (u : Z2.image) : sgn u = 1 ∨ sgn u = -1 := by
  have h1 : (sgn u).im = 0 := u.2
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp u.1.2) 0) 0
  have h3 : sgn u * star (sgn u) = 1 := by
    refine Eq.trans ?_ (h2.trans (Matrix.one_apply_eq _))
    exact (Fin.sum_univ_one fun x : Fin 1 => u.1.1 0 x * star (u.1.1 0 x)).symm
  have h4 : (sgn u).re * (sgn u).re = 1 := by
    have := congrArg Complex.re h3
    simpa [h1] using this
  rcases mul_self_eq_one_iff.1 h4 with h | h
  · exact Or.inl (Complex.ext h h1)
  · exact Or.inr (Complex.ext h (by simpa using h1))

theorem sgn_injective : Injective sgn := fun u v h => by
  refine Subtype.ext (Subtype.ext ?_)
  ext i j
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  exact h

theorem sgn_mul (u v : Z2.image) : sgn (u * v) = sgn u * sgn v :=
  Fin.sum_univ_one fun x : Fin 1 => u.1.1 0 x * v.1.1 x 0

theorem sgn_one : sgn 1 = 1 := Matrix.one_apply_eq _

/-- Additive coordinate. -/
def bit (u : Z2.image) : ZMod 2 := if sgn u = 1 then 0 else 1

theorem bit_mul (u v : Z2.image) : bit (u * v) = bit u + bit v := by
  have h : ¬((-1 : ℂ) = 1) := by norm_num
  unfold bit
  rw [sgn_mul]
  rcases sgn_cases u with hu | hu <;> rcases sgn_cases v with hv | hv <;>
    simp only [hu, hv, h, if_true, if_false, mul_one, one_mul, neg_mul_neg] <;> decide

theorem bit_injective : Injective bit := fun u v h => sgn_injective <| by
  have h' : ¬((-1 : ℂ) = 1) := by norm_num
  unfold bit at h
  rcases sgn_cases u with hu | hu <;> rcases sgn_cases v with hv | hv <;>
    simp [hu, hv, h'] at h ⊢

theorem minus_mem : (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ :=
  Matrix.mem_unitaryGroup_iff.2 (by simp)

/-- The element `-1`. -/
def minus : Z2.image :=
  ⟨⟨(-1 : Matrix (Fin 1) (Fin 1) ℂ), minus_mem⟩,
    show ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 by simp⟩

theorem bit_one : bit 1 = 0 := if_pos sgn_one
theorem bit_minus : bit minus = 1 := by
  have h : sgn minus = -1 := by
    change (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = -1
    simp
  unfold bit; rw [h, if_neg (by norm_num)]

theorem bit_bijective : Bijective bit := by
  refine ⟨bit_injective, fun z => ?_⟩
  fin_cases z
  · exact ⟨1, bit_one⟩
  · exact ⟨minus, bit_minus⟩

theorem bit_inv (u : Z2.image) : bit u⁻¹ = bit u := by
  have h := bit_mul u u⁻¹
  rw [mul_inv_cancel, bit_one] at h
  have : ∀ a b : ZMod 2, 0 = a + b → b = a := by decide
  exact this _ _ h

def bitEquiv : Z2.image ≃ ZMod 2 := Equiv.ofBijective bit bit_bijective
instance : Fintype Z2.image := Fintype.ofEquiv _ bitEquiv.symm
theorem card_Z2 : Fintype.card Z2.image = 2 := (Fintype.card_congr bitEquiv).trans (ZMod.card 2)

theorem haar_singleton (haar : Measure Z2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (u : Z2.image) : haar.real {u} = 1 / 2 := by
  have h1 : ∀ v : Z2.image, haar.real {v} = haar.real {1} := fun v => by
    rw [Measure.real, Measure.real, Measure.haar_singleton]
  have h2 : ∑ v : Z2.image, haar.real {v} = 1 := by
    rw [sum_measureReal_singleton]; simp
  simp only [h1, Finset.sum_const, Finset.card_univ, card_Z2] at h2
  rw [h1]; simp at h2; linarith

abbrev Links (L : Axis → ℕ+) := BoxSite L × Axis

theorem Z2_partition (haar : Measure Z2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (β : ℝ) (L : Axis → ℕ+) : partitionFunction Z2 haar β L =
      (1/2) ^ Fintype.card (Links L) * ∑ U : BoxConfiguration Z2 L, Real.exp (-β * boxEnergy U) := by
  unfold partitionFunction
  rw [integral_fintype (integrable_boxWeight haar β L), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have : (Measure.pi fun _ : Links L => haar).real {U} = (1/2) ^ Fintype.card (Links L) := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    change ∏ i, haar.real {U i} = _
    simp only [haar_singleton, Finset.prod_const, Finset.card_univ]
  rw [this, smul_eq_mul]

/-- Every plaquette is trivial. -/
def Flat {L : Axis → ℕ+} (U : BoxConfiguration Z2 L) : Prop :=
  ∀ (x : BoxSite L) (i j : Axis), i < j → boxPlaquette U x i j = 1

theorem Z2_energy {L : Axis → ℕ+} (U : BoxConfiguration Z2 L) :
    boxEnergy U = ∑ p : BoxSite L × Directions,
      (1 - (sgn (boxPlaquette U p.1 p.2.val.1 p.2.val.2)).re) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ∀ u : Z2.image, (u.val.val.trace).re / ((Z2.n + 1 : ℕ) : ℝ) = (sgn u).re := fun u => by
    have h1 : u.val.val.trace = sgn u := Fin.sum_univ_one fun x : Fin 1 => u.val.val x x
    have h2 : ((Z2.n + 1 : ℕ) : ℝ) = 1 := by simp [Z2, ofAlgebra]
    rw [h1, h2, div_one]
  rw [h]

theorem Z2_energy_flat {L : Axis → ℕ+} {U : BoxConfiguration Z2 L} (h : Flat U) :
    boxEnergy U = 0 := by
  rw [Z2_energy]
  exact Finset.sum_eq_zero fun p _ => by rw [h _ _ _ p.2.2, sgn_one]; simp

theorem Z2_energy_not_flat {L : Axis → ℕ+} {U : BoxConfiguration Z2 L} (h : ¬ Flat U) :
    2 ≤ boxEnergy U := by
  unfold Flat at h
  push Not at h
  obtain ⟨x, i, j, hij, hne⟩ := h
  rw [Z2_energy]
  have h2 : ∀ u : Z2.image, 0 ≤ 1 - (sgn u).re := fun u => by
    rcases sgn_cases u with h | h <;> simp [h]
  refine le_trans ?_ (Finset.single_le_sum (fun p _ => h2 _)
    (Finset.mem_univ ((x, ⟨(i, j), hij⟩) : BoxSite L × Directions)))
  rcases sgn_cases (boxPlaquette U x i j) with h | h
  · exact absurd (sgn_injective (h.trans sgn_one.symm)) hne
  · simp only [h]; norm_num

/-- Flatness in additive coordinates. -/
def FlatBits {L : Axis → ℕ+} (u : Links L → ZMod 2) : Prop :=
  ∀ (x : BoxSite L) (i j : Axis), i < j →
    u (x, i) + (u (x + Pi.single i 1, j) + (u (x + Pi.single j 1, i) + u (x, j))) = 0

theorem flat_iff {L : Axis → ℕ+} (U : BoxConfiguration Z2 L) :
    Flat U ↔ FlatBits fun e => bit (U e) := by
  refine forall_congr' fun x => forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← bit_injective.eq_iff, bit_one]
  simp only [boxPlaquette, bit_mul, bit_inv]

/-- Number of flat configurations. -/
def flatCount (L : Axis → ℕ+) : ℕ := Nat.card {u : Links L → ZMod 2 // FlatBits u}

open Classical in
theorem card_flat (L : Axis → ℕ+) :
    (Finset.univ.filter fun U : BoxConfiguration Z2 L => Flat U).card = flatCount L := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.arrowCongr (Equiv.refl _) bitEquiv).subtypeEquiv flat_iff)

theorem flatCount_pos (L : Axis → ℕ+) : 0 < flatCount L := by
  haveI : Nonempty {u : Links L → ZMod 2 // FlatBits u} := ⟨⟨0, fun _ _ _ _ => by simp⟩⟩
  exact Nat.card_pos

abbrev S1 := BoxSite (slab 1 (2 * 1))
abbrev S2 := BoxSite (slab (2 * 1) (2 * 1))
def site1 (a b c : ZMod 2) : S1 := fun i => match i with
  | 0 => a | 1 => b | 2 => c | 3 => (0 : ZMod 1)
def site2 (a b c t : ZMod 2) : S2 := fun i => match i with
  | 0 => a | 1 => b | 2 => c | 3 => t
theorem site1_surj (x : S1) : ∃ a b c, x = site1 a b c :=
  ⟨x 0, x 1, x 2, funext fun i => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => exact Subsingleton.elim (α := ZMod 1) _ _⟩
theorem site2_surj (x : S2) : ∃ a b c t, x = site2 a b c t :=
  ⟨x 0, x 1, x 2, x 3, funext fun i => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl⟩
theorem s10 : ∀ a b c, site1 a b c + Pi.single 0 1 = site1 (a+1) b c := by decide
theorem s11 : ∀ a b c, site1 a b c + Pi.single 1 1 = site1 a (b+1) c := by decide
theorem s12 : ∀ a b c, site1 a b c + Pi.single 2 1 = site1 a b (c+1) := by decide
theorem s13 : ∀ a b c, site1 a b c + Pi.single 3 1 = site1 a b c := by decide
theorem s20 : ∀ a b c t, site2 a b c t + Pi.single 0 1 = site2 (a+1) b c t := by decide
theorem s21 : ∀ a b c t, site2 a b c t + Pi.single 1 1 = site2 a (b+1) c t := by decide
theorem s22 : ∀ a b c t, site2 a b c t + Pi.single 2 1 = site2 a b (c+1) t := by decide
theorem s23 : ∀ a b c t, site2 a b c t + Pi.single 3 1 = site2 a b c (t+1) := by decide

/-- First time slice, with the time links composed. -/
def fold (u : Links (slab (2 * 1) (2 * 1)) → ZMod 2) : Links (slab 1 (2 * 1)) → ZMod 2 :=
  fun e => if e.2 = 3 then
      u (site2 (e.1 0) (e.1 1) (e.1 2) 0, 3) + u (site2 (e.1 0) (e.1 1) (e.1 2) 1, 3)
    else u (site2 (e.1 0) (e.1 1) (e.1 2) 0, e.2)

/-- Second time slice, twisted by `c` across `x₀ = 0`. -/
def twist (c : ZMod 2) (u : Links (slab (2 * 1) (2 * 1)) → ZMod 2) :
    Links (slab 1 (2 * 1)) → ZMod 2 :=
  fun e => if e.2 = 3 then u (site2 0 0 0 0, 3)
    else (if e.2 = 0 ∧ (e.1 0 : ZMod 2) = 0 then c else 0) +
      u (site2 (e.1 0) (e.1 1) (e.1 2) 1, e.2)

section
variable (u : Links (slab (2 * 1) (2 * 1)) → ZMod 2) (c a₀ a₁ a₂ : ZMod 2)
theorem fold_3 : fold u (site1 a₀ a₁ a₂, 3) = u (site2 a₀ a₁ a₂ 0, 3) + u (site2 a₀ a₁ a₂ 1, 3) := rfl
theorem fold_0 : fold u (site1 a₀ a₁ a₂, 0) = u (site2 a₀ a₁ a₂ 0, 0) := rfl
theorem fold_1 : fold u (site1 a₀ a₁ a₂, 1) = u (site2 a₀ a₁ a₂ 0, 1) := rfl
theorem fold_2 : fold u (site1 a₀ a₁ a₂, 2) = u (site2 a₀ a₁ a₂ 0, 2) := rfl
theorem twist_3 : twist c u (site1 a₀ a₁ a₂, 3) = u (site2 0 0 0 0, 3) := rfl
theorem twist_0 : twist c u (site1 a₀ a₁ a₂, 0) =
    (if a₀ = 0 then c else 0) + u (site2 a₀ a₁ a₂ 1, 0) := by
  change (if (0 : Axis) = 0 ∧ a₀ = 0 then c else 0) + _ = _
  simp only [true_and]; rfl
theorem twist_1 : twist c u (site1 a₀ a₁ a₂, 1) = u (site2 a₀ a₁ a₂ 1, 1) := by
  change (if (1 : Axis) = 0 ∧ a₀ = 0 then c else 0) + _ = _
  rw [if_neg (by simp), zero_add]; rfl
theorem twist_2 : twist c u (site1 a₀ a₁ a₂, 2) = u (site2 a₀ a₁ a₂ 1, 2) := by
  change (if (2 : Axis) = 0 ∧ a₀ = 0 then c else 0) + _ = _
  rw [if_neg (by simp), zero_add]; rfl
end

theorem two_zmod : (2 : ZMod 2) = 0 := rfl

theorem flat_of_pairs {L : Axis → ℕ+} {u : Links L → ZMod 2}
    (h : ∀ x : BoxSite L, ∀ q ∈ ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Axis × Axis)),
      u (x, q.1) + (u (x + Pi.single q.1 1, q.2) + (u (x + Pi.single q.2 1, q.1) + u (x, q.2))) = 0) :
    FlatBits u := fun x i j hij => h x (i, j) (by revert i j; decide)

theorem fold_flat {u} (h : FlatBits u) : FlatBits (fold u) := by
  refine flat_of_pairs fun x q hq => ?_
  obtain ⟨a, b, c, rfl⟩ := site1_surj x
  have p01 := h (site2 a b c 0) 0 1 (by decide)
  have p02 := h (site2 a b c 0) 0 2 (by decide)
  have p12 := h (site2 a b c 0) 1 2 (by decide)
  have p03 := h (site2 a b c 0) 0 3 (by decide)
  have p13 := h (site2 a b c 0) 1 3 (by decide)
  have p23 := h (site2 a b c 0) 2 3 (by decide)
  have q03 := h (site2 a b c 1) 0 3 (by decide)
  have q13 := h (site2 a b c 1) 1 3 (by decide)
  have q23 := h (site2 a b c 1) 2 3 (by decide)
  have e1 : (1 : ZMod 2) + 1 = 0 := rfl
  simp only [s20, s21, s22, s23, zero_add, e1] at p01 p02 p12 p03 p13 p23 q03 q13 q23
  fin_cases hq
  · simp only [s10, s11, fold_0, fold_1]; exact p01
  · simp only [s10, s12, fold_0, fold_2]; exact p02
  · simp only [s10, s13, fold_0, fold_3]
    linear_combination p03 + q03 - u (site2 a b c 1, 0) * two_zmod
  · simp only [s11, s12, fold_1, fold_2]; exact p12
  · simp only [s11, s13, fold_1, fold_3]
    linear_combination p13 + q13 - u (site2 a b c 1, 1) * two_zmod
  · simp only [s12, s13, fold_2, fold_3]
    linear_combination p23 + q23 - u (site2 a b c 1, 2) * two_zmod

theorem twist_flat {u} (h : FlatBits u) (d : ZMod 2) : FlatBits (twist d u) := by
  refine flat_of_pairs fun x q hq => ?_
  obtain ⟨a, b, c, rfl⟩ := site1_surj x
  have p01 := h (site2 a b c 1) 0 1 (by decide)
  have p02 := h (site2 a b c 1) 0 2 (by decide)
  have p12 := h (site2 a b c 1) 1 2 (by decide)
  simp only [s20, s21, s22] at p01 p02 p12
  fin_cases hq
  · simp only [s10, s11, twist_0, twist_1]
    linear_combination p01 + (if a = 0 then d else 0) * two_zmod
  · simp only [s10, s12, twist_0, twist_2]
    linear_combination p02 + (if a = 0 then d else 0) * two_zmod
  · simp only [s10, s13, twist_0, twist_3]
    linear_combination ((if a = 0 then d else 0) + u (site2 a b c 1, 0) + u (site2 0 0 0 0, 3)) * two_zmod
  · simp only [s11, s12, twist_1, twist_2]; exact p12
  · simp only [s11, s13, twist_1, twist_3]
    linear_combination (u (site2 a b c 1, 1) + u (site2 0 0 0 0, 3)) * two_zmod
  · simp only [s12, s13, twist_2, twist_3]
    linear_combination (u (site2 a b c 1, 2) + u (site2 0 0 0 0, 3)) * two_zmod

theorem pair_injective {u v} (hu : FlatBits u) (hv : FlatBits v) {d e : ZMod 2}
    (h1 : fold u = fold v) (h2 : twist d u = twist e v) : u = v ∧ d = e := by
  have g : ∀ {w} (_ : FlatBits w) (a b c : ZMod 2),
      (w (site2 (a+1) b c 0, 3) = w (site2 a b c 0, 3) + w (site2 a b c 0, 0) + w (site2 a b c 1, 0)) ∧
      (w (site2 a (b+1) c 0, 3) = w (site2 a b c 0, 3) + w (site2 a b c 0, 1) + w (site2 a b c 1, 1)) ∧
      (w (site2 a b (c+1) 0, 3) = w (site2 a b c 0, 3) + w (site2 a b c 0, 2) + w (site2 a b c 1, 2)) := by
    intro w hw a b c
    have p03 := hw (site2 a b c 0) 0 3 (by decide)
    have p13 := hw (site2 a b c 0) 1 3 (by decide)
    have p23 := hw (site2 a b c 0) 2 3 (by decide)
    simp only [s20, s21, s22, s23, zero_add] at p03 p13 p23
    refine ⟨?_, ?_, ?_⟩
    · linear_combination p03 - (w (site2 a b c 0, 0) + w (site2 a b c 1, 0) + w (site2 a b c 0, 3)) * two_zmod
    · linear_combination p13 - (w (site2 a b c 0, 1) + w (site2 a b c 1, 1) + w (site2 a b c 0, 3)) * two_zmod
    · linear_combination p23 - (w (site2 a b c 0, 2) + w (site2 a b c 1, 2) + w (site2 a b c 0, 3)) * two_zmod
  have f0 := fun a b c => congrFun h1 (site1 a b c, 0)
  have f1 := fun a b c => congrFun h1 (site1 a b c, 1)
  have f2 := fun a b c => congrFun h1 (site1 a b c, 2)
  have f3 := fun a b c => congrFun h1 (site1 a b c, 3)
  have t0 := fun a b c => congrFun h2 (site1 a b c, 0)
  have t1 := fun a b c => congrFun h2 (site1 a b c, 1)
  have t2 := fun a b c => congrFun h2 (site1 a b c, 2)
  have t3 := congrFun h2 (site1 0 0 0, 3)
  simp only [fold_0, fold_1, fold_2, fold_3, twist_0, twist_1, twist_2, twist_3] at f0 f1 f2 f3 t0 t1 t2 t3
  have e1 : (1 : ZMod 2) + 1 = 0 := rfl
  have hde : d = e := by
    have a1 := (g hu 0 0 0).1
    have a2 := (g hu 1 0 0).1
    have b1 := (g hv 0 0 0).1
    have b2 := (g hv 1 0 0).1
    rw [zero_add] at a1 b1
    rw [e1] at a2 b2
    have c1 := t0 0 0 0
    have c2 := t0 1 0 0
    rw [if_pos rfl, if_pos rfl] at c1
    rw [if_neg (by decide), if_neg (by decide)] at c2
    linear_combination c1 + c2 + f0 0 0 0 + f0 1 0 0 + a1 + a2 - b1 - b2
  subst hde
  have t0' : ∀ a b c, u (site2 a b c 1, 0) = v (site2 a b c 1, 0) := fun a b c =>
    add_left_cancel (t0 a b c)
  have k0 : ∀ a b c, u (site2 a b c 0, 3) = v (site2 a b c 0, 3) →
      u (site2 (a+1) b c 0, 3) = v (site2 (a+1) b c 0, 3) := fun a b c h => by
    rw [(g hu a b c).1, (g hv a b c).1, h, f0, t0']
  have k1 : ∀ a b c, u (site2 a b c 0, 3) = v (site2 a b c 0, 3) →
      u (site2 a (b+1) c 0, 3) = v (site2 a (b+1) c 0, 3) := fun a b c h => by
    rw [(g hu a b c).2.1, (g hv a b c).2.1, h, f1, t1]
  have k2 : ∀ a b c, u (site2 a b c 0, 3) = v (site2 a b c 0, 3) →
      u (site2 a b (c+1) 0, 3) = v (site2 a b (c+1) 0, 3) := fun a b c h => by
    rw [(g hu a b c).2.2, (g hv a b c).2.2, h, f2, t2]
  have z01 : ∀ z : ZMod 2, z = 0 ∨ z = 0 + 1 := by decide
  have w0 : ∀ a b c, u (site2 a b c 0, 3) = v (site2 a b c 0, 3) := fun a b c => by
    have ha : u (site2 a 0 0 0, 3) = v (site2 a 0 0 0, 3) := by
      rcases z01 a with rfl | rfl
      · exact t3
      · exact k0 _ _ _ t3
    have hb : u (site2 a b 0 0, 3) = v (site2 a b 0 0, 3) := by
      rcases z01 b with rfl | rfl
      · exact ha
      · exact k1 _ _ _ ha
    rcases z01 c with rfl | rfl
    · exact hb
    · exact k2 _ _ _ hb
  have w1 : ∀ a b c, u (site2 a b c 1, 3) = v (site2 a b c 1, 3) := fun a b c => by
    have := f3 a b c
    rw [w0] at this
    exact add_left_cancel this
  refine ⟨funext fun ⟨x, i⟩ => ?_, rfl⟩
  obtain ⟨a, b, c, t, rfl⟩ := site2_surj x
  rcases z01 t with rfl | rfl
  · match i with
    | 0 => exact f0 a b c
    | 1 => exact f1 a b c
    | 2 => exact f2 a b c
    | 3 => exact w0 a b c
  · match i with
    | 0 => exact t0' a b c
    | 1 => exact t1 a b c
    | 2 => exact t2 a b c
    | 3 => exact w1 a b c

/-- Topological degeneracy, in the weak form needed. -/
theorem flatCount_le : 2 * flatCount (slab (2 * 1) (2 * 1)) ≤ flatCount (slab 1 (2 * 1)) ^ 2 := by
  have h := Nat.card_le_card_of_injective
    (fun p : ZMod 2 × {u : Links (slab (2 * 1) (2 * 1)) → ZMod 2 // FlatBits u} =>
      ((⟨fold p.2.1, fold_flat p.2.2⟩, ⟨twist p.1 p.2.1, twist_flat p.2.2 _⟩) :
        {u : Links (slab 1 (2 * 1)) → ZMod 2 // FlatBits u} ×
          {u : Links (slab 1 (2 * 1)) → ZMod 2 // FlatBits u})) (by
      rintro ⟨d, u, hu⟩ ⟨e, v, hv⟩ h
      have h1 := congrArg Subtype.val (congrArg Prod.fst h)
      have h2 := congrArg Subtype.val (congrArg Prod.snd h)
      obtain ⟨rfl, rfl⟩ := pair_injective hu hv h1 h2
      rfl)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h
  rw [sq]; exact h

theorem card_links (L : Axis → ℕ+) :
    Fintype.card (Links L) = (L 0).val * (L 1).val * (L 2).val * (L 3).val * 4 := by
  rw [Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card, Fintype.card_fin]

theorem Z2_partition_ge (haar : Measure Z2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (β : ℝ) (L : Axis → ℕ+) :
    (1/2) ^ Fintype.card (Links L) * (flatCount L : ℝ) ≤ partitionFunction Z2 haar β L := by
  classical
  rw [Z2_partition]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← card_flat]
  calc ((Finset.univ.filter fun U : BoxConfiguration Z2 L => Flat U).card : ℝ)
      = ∑ U ∈ Finset.univ.filter fun U : BoxConfiguration Z2 L => Flat U,
          Real.exp (-β * boxEnergy U) := by
        rw [Finset.sum_congr rfl fun U hU => by
          rw [Z2_energy_flat (Finset.mem_filter.1 hU).2, mul_zero, Real.exp_zero]]
        simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (Real.exp_pos _).le

theorem Z2_partition_le (haar : Measure Z2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {β : ℝ} (hβ : 0 ≤ β) (L : Axis → ℕ+) : partitionFunction Z2 haar β L ≤
      (1/2) ^ Fintype.card (Links L) *
        ((flatCount L : ℝ) + 2 ^ Fintype.card (Links L) * Real.exp (-β * 2)) := by
  classical
  rw [Z2_partition]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun U => Flat U]
  refine add_le_add ?_ ?_
  · rw [← card_flat]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun U hU => ?_).trans (by simp)
    rw [Z2_energy_flat (Finset.mem_filter.1 hU).2]; simp
  · refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-β * 2)) fun U hU => ?_).trans ?_
    · have := Z2_energy_not_flat (Finset.mem_filter.1 hU).2
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 := Finset.card_filter_le (Finset.univ : Finset (BoxConfiguration Z2 L))
        fun U => ¬ Flat U
      rw [Finset.card_univ, Fintype.card_fun, card_Z2] at h1
      exact_mod_cast h1

theorem log_bound {F1 F2 z1 z2 e : ℝ} (hF2 : 1 ≤ F2) (hF1 : 0 ≤ F1) (hc : 2 * F2 ≤ F1 ^ 2)
    (he : 2 ^ 64 * e ≤ 1/2) (p2 : 0 < z2) (h1 : (1/2) ^ 32 * F1 ≤ z1)
    (h2 : z2 ≤ (1/2) ^ 64 * (F2 + 2 ^ 64 * e)) :
    0.058 < 2 * Real.log z1 - Real.log z2 := by
  have hratio : (4/3) * z2 ≤ z1 ^ 2 := by
    calc (4/3) * z2 ≤ (4/3) * ((1/2)^64 * (F2 + 1/2)) := by
          have : (1/2:ℝ)^64 * (F2 + 2^64 * e) ≤ (1/2)^64 * (F2 + 1/2) := by gcongr
          linarith
      _ ≤ ((1/2)^32 * F1)^2 := by rw [mul_pow, ← pow_mul]; norm_num; linarith
      _ ≤ _ := by gcongr
  have hl := Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by norm_num) p2.ne', Real.log_pow] at hl
  have h43 : (0.058:ℝ) < Real.log (4/3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
    norm_num at this ⊢; linarith
  push_cast at hl
  linarith

theorem small_exp {β : ℝ} (hβ : 32 ≤ β) : (2:ℝ)^64 * Real.exp (-β * 2) ≤ 1/2 := by
  have h1 : Real.exp (-β * 2) ≤ (Real.exp 1)⁻¹ ^ 64 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : (Real.exp 1)⁻¹ ≤ (2.7)⁻¹ :=
    inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
  calc (2:ℝ)^64 * Real.exp (-β * 2) ≤ 2^64 * ((2.7)⁻¹)^64 := by gcongr; exact h1.trans (by gcongr)
    _ ≤ 1/2 := by norm_num

/-- The box test is not a tautology: for `Z₂` it fails on the box with `n = 1` at every
`β ≥ 32`. The deconfined phase has several degenerate ground states. -/
theorem not_boxTest_Z2 (haar : Measure Z2.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {β : ℝ} (hβ : 32 ≤ β) : ¬ BoxTest Z2 haar β 1 := by
  have c1 : Fintype.card (Links (slab 1 (2 * 1))) = 32 := card_links _
  have c2 : Fintype.card (Links (slab (2 * 1) (2 * 1))) = 64 := card_links _
  have h1 := Z2_partition_ge haar β (slab 1 (2 * 1))
  have h2 := Z2_partition_le haar (by linarith : (0:ℝ) ≤ β) (slab (2 * 1) (2 * 1))
  rw [c1] at h1
  rw [c2] at h2
  exact not_le.2 (log_bound (Nat.one_le_cast.2 (flatCount_pos _)) (Nat.cast_nonneg _)
    (by have := (Nat.cast_le (α := ℝ)).2 flatCount_le; rwa [Nat.cast_mul, Nat.cast_pow] at this)
    (small_exp hβ) (partitionFunction_pos haar β _) h1 h2)

end PartF

end Sanity
end YangMills

#print axioms YangMills.Sanity.SU2_isSimple
#print axioms YangMills.Sanity.mem_SU2_iff
#print axioms YangMills.Sanity.SU2xZ2_isSimple
#print axioms YangMills.Sanity.not_isSimple_of_finite
#print axioms YangMills.Sanity.boxTest_zero
#print axioms YangMills.Sanity.not_boxTest_Z2
#print axioms YangMills.Sanity.boxPasses_iff_of_eq
#print axioms YangMills.Sanity.running_drift
#print axioms YangMills.Sanity.boxPasses_of_rescale
#print axioms YangMills.Sanity.decoupling
#print axioms YangMills.Sanity.constructionPassingBox_of_unrelated
#print axioms YangMills.Sanity.BoxTransfer.universal
#print axioms YangMills.Sanity.not_boxTransfer
#print axioms YangMills.Sanity.inputs_inconsistent
#print axioms YangMills.Sanity.existenceAndMassGap_of_latticeFree
#print axioms YangMills.Sanity.bddAbove_energyGap_iff
#print axioms YangMills.Sanity.excited_of_boundaryUnique
#print axioms YangMills.Sanity.not_properties_of_zero_insertions
