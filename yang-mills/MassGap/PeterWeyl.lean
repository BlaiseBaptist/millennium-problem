import Mathlib

/-! # Unitary matrices separate the points of a compact group

`exists_unitary_ne_one`: for a compact Hausdorff group `H` and `h ≠ 1` there is a continuous homomorphism `ρ` from `H` to a group of
unitary matrices with `ρ h ≠ 1`. This is the weak form of the theorem of Peter and Weyl. Nothing is assumed.

Proof. `H` acts on `L²(H)` by translations `U c`, and this action is continuous. Take `F` in `L²(H)` with `U h F ≠ F`. The operator
`(B u)(x) = ⟪U x F, u⟫` commutes with translations, and it is compact by Arzelà-Ascoli. So `B† B` is compact, self-adjoint and commutes with
translations. Its eigenspaces for nonzero eigenvalues are finite dimensional and invariant. If `h` acted trivially on all of them, then
`B (U h u) = B u` for every `u`, so `U h F = F`. Hence `h` acts nontrivially on one of them, and this space gives the matrices. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
noncomputable section
namespace YangMills.PeterWeyl
open MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

theorem act_inv {H E : Type*} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : H →* (E ≃ₗᵢ[ℂ] E)) (c : H) (x : E) :
    U c (U c⁻¹ x) = x := by
  show (U c * U c⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

/-! ## Matrices of a unitary action on a finite dimensional space -/

section Matrix
variable {H E : Type*} [Group H] [TopologicalSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A finite dimensional invariant subspace of a continuous unitary action gives a continuous homomorphism to unitary matrices. -/
theorem exists_matrix (U : H →* (E ≃ₗᵢ[ℂ] E)) (hU : ∀ u, Continuous fun c => U c u) (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (hV : ∀ c, ∀ v ∈ V, U c v ∈ V) {h : H} {v : E} (hv : v ∈ V) (hne : U h v ≠ v) :
    ∃ (n : ℕ) (ρ : H →* Matrix.unitaryGroup (Fin n) ℂ), Continuous ρ ∧ ρ h ≠ 1 := by
  let b := stdOrthonormalBasis ℂ V
  let T : H → V → V := fun c v => ⟨U c v, hV c v v.2⟩
  let M : H → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ := fun c i j => ⟪b i, T c (b j)⟫_ℂ
  have hT : ∀ c x y, ⟪T c x, T c y⟫_ℂ = ⟪x, y⟫_ℂ := fun c x y => (U c).inner_map_map (x : E) (y : E)
  have hinv : ∀ c x y, ⟪x, T c y⟫_ℂ = ⟪T c⁻¹ x, y⟫_ℂ := fun c x y => by
    rw [← hT c (T c⁻¹ x) y]
    congr 1
    apply Subtype.ext
    exact (act_inv U c x).symm
  have hmul : ∀ c d, M (c * d) = M c * M d := fun c d => by
    ext i j
    rw [Matrix.mul_apply]
    have h1 : T (c * d) (b j) = T c (T d (b j)) := Subtype.ext (by show U (c * d) _ = U c (U d _); rw [map_mul]; rfl)
    show ⟪b i, T (c * d) (b j)⟫_ℂ = ∑ k, ⟪b i, T c (b k)⟫_ℂ * ⟪b k, T d (b j)⟫_ℂ
    rw [h1, hinv, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [hinv c]
  have hone : M 1 = 1 := by
    ext i j
    have h1 : T 1 (b j) = b j := Subtype.ext (by show U 1 _ = _; rw [map_one]; rfl)
    show ⟪b i, T 1 (b j)⟫_ℂ = _
    rw [h1, b.inner_eq_ite, Matrix.one_apply]
  have hstar : ∀ c, M c ∈ Matrix.unitaryGroup (Fin (Module.finrank ℂ V)) ℂ := fun c => by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← b.inner_eq_ite, ← hT c, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.star_apply]
    show star ⟪b k, T c (b i)⟫_ℂ * _ = _
    rw [← starRingEnd_apply, inner_conj_symm]
  let ρ : H →* Matrix.unitaryGroup (Fin (Module.finrank ℂ V)) ℂ :=
    { toFun := fun c => ⟨M c, hstar c⟩
      map_one' := Subtype.ext hone
      map_mul' := fun c d => Subtype.ext (hmul c d) }
  refine ⟨_, ρ, ?_, fun h1 => hne ?_⟩
  · refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    exact continuous_const.inner (Continuous.subtype_mk (hU (b j : E)) _)
  · have h2 : ∀ i j, ⟪b i, T h (b j)⟫_ℂ = ⟪b i, b j⟫_ℂ := fun i j => by
      have := congrFun (congrFun (congrArg Subtype.val h1) i) j
      rw [b.inner_eq_ite]
      exact this.trans (Matrix.one_apply)
    have h3 : ∀ j, U h (b j : E) = b j := fun j =>
      congrArg Subtype.val (b.repr.injective (a₁ := T h (b j)) (a₂ := b j) (by ext i; rw [b.repr_apply_apply, b.repr_apply_apply]; exact h2 i j))
    have h4 : ((U h).toLinearEquiv.toLinearMap ∘ₗ V.subtype) = V.subtype := b.toBasis.ext fun j => by simpa using h3 j
    exact LinearMap.congr_fun h4 ⟨v, hv⟩

end Matrix

/-! ## An invariant subspace from a compact operator -/

section Hilbert
variable {H E K : Type*} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a compact self-adjoint operator `S` that commutes with the action. -/
theorem exists_subspace_aux (U : H →* (E ≃ₗᵢ[ℂ] E)) (S : E →L[ℂ] E) (hSc : IsCompactOperator S)
    (hSs : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ) (hSU : ∀ c x, S (U c x) = U c (S x)) {h : H} {u : E} (hu : S (U h u) ≠ S u) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ (∀ c, ∀ v ∈ V, U c v ∈ V) ∧ ∃ v ∈ V, U h v ≠ v := by
  by_contra! hcon
  let W : Submodule ℂ E :=
    { carrier := {x | S (U h x) = S x}
      add_mem' := fun {x y} hx hy => by
        show S (U h (x + y)) = S (x + y)
        rw [map_add, map_add, map_add]; exact congrArg₂ _ hx hy
      zero_mem' := by show S (U h 0) = S 0; rw [map_zero]
      smul_mem' := fun a x hx => by
        show S (U h (a • x)) = S (a • x)
        rw [map_smul, map_smul, map_smul]; exact congrArg _ hx }
  have hWc : IsClosed (W : Set E) := isClosed_eq (S.continuous.comp (U h).continuous) S.continuous
  have h1 : (⨆ μ, Module.End.eigenspace (S : Module.End ℂ E) μ) ≤ W := iSup_le fun μ x hx => by
    have hx' : S x = μ • x := Module.End.mem_eigenspace_iff.1 hx
    show S (U h x) = S x
    by_cases hμ : μ = 0
    · rw [hSU, hx', hμ, zero_smul, map_zero]
    · refine congrArg S (hcon (Module.End.eigenspace (S : Module.End ℂ E) μ)
        (ContinuousLinearMap.finite_dimensional_eigenspace hSc μ hμ) (fun c v hv => Module.End.mem_eigenspace_iff.2 ?_) x hx)
      have hv' : S v = μ • v := Module.End.mem_eigenspace_iff.1 hv
      show S (U c v) = _
      rw [hSU, hv', map_smul]
  have h2 := (Submodule.topologicalClosure_eq_top_iff).2 (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hSc hSs)
  have h3 : u ∈ W := by
    have := Submodule.topologicalClosure_minimal _ h1 hWc
    rw [h2] at this
    exact this trivial
  exact hu h3

/-- Let `B` be compact and compatible with two unitary actions. If `B (U h u) ≠ B u` for one `u`, then `h` acts nontrivially on a finite
dimensional invariant subspace. -/
theorem exists_subspace (U : H →* (E ≃ₗᵢ[ℂ] E)) (U' : H →* (K ≃ₗᵢ[ℂ] K)) (B : E →L[ℂ] K) (hB : IsCompactOperator B)
    (hBU : ∀ c u, B (U c u) = U' c (B u)) {h : H} {u : E} (hu : B (U h u) ≠ B u) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ (∀ c, ∀ v ∈ V, U c v ∈ V) ∧ ∃ v ∈ V, U h v ≠ v := by
  have hSi : ∀ x y, ⟪(B.adjoint ∘L B) x, y⟫_ℂ = ⟪B x, B y⟫_ℂ := fun x y => ContinuousLinearMap.adjoint_inner_left B y (B x)
  have hS0 : ∀ x, (B.adjoint ∘L B) x = 0 → B x = 0 := fun x hx => by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hSi, hx, inner_zero_left]
  refine exists_subspace_aux U (B.adjoint ∘L B) (hB.clm_comp B.adjoint) (fun x y => ?_) (fun c x => ext_inner_right ℂ fun y => ?_)
    (h := h) (u := u) fun e => hu ?_
  · exact (hSi x y).trans (ContinuousLinearMap.adjoint_inner_right B x (B y)).symm
  · obtain ⟨z, rfl⟩ := (U c).surjective y
    rw [hSi, hBU, hBU, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, hSi]
  · refine sub_eq_zero.1 ((map_sub B _ _).symm.trans (hS0 _ ?_))
    rw [map_sub, e, sub_self]

end Hilbert

/-! ## The operator on `L²(H)` -/

section Compact
variable {H : Type*} [TopologicalSpace H] [CompactSpace H] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped BoundedContinuousFunction

/-- The function `x ↦ ⟪k x, u⟫`. -/
def coeff (k : C(H, E)) : E →L[ℂ] (H →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => BoundedContinuousFunction.mkOfCompact ⟨fun x => ⟪k x, u⟫_ℂ, k.continuous.inner continuous_const⟩
      map_add' := fun u v => by ext x; exact inner_add_right _ _ _
      map_smul' := fun a u => by ext x; exact inner_smul_right _ _ _ } ‖k‖ fun u =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun x =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg _))

theorem coeff_apply (k : C(H, E)) (u : E) (x : H) : coeff k u x = ⟪k x, u⟫_ℂ := rfl

/-- Arzelà-Ascoli. -/
theorem coeff_compact (k : C(H, E)) : IsCompactOperator (coeff k) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (coeff k : E →ₗ[ℂ] (H →ᵇ ℂ)) one_pos).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖k‖) (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    show ‖⟪k x, u⟫_ℂ‖ ≤ _
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (k.norm_coe_le_norm x) hu (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.continuousAt_iff'.1 k.continuous.continuousAt) ε hε] with y hy
    rintro ⟨_, u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    show dist ⟪k x, u⟫_ℂ ⟪k y, u⟫_ℂ < ε
    rw [dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hu) ?_)
    rwa [← dist_eq_norm, dist_comm]

end Compact

section Main
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular]

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- Translation on `L²(H)`: `(U c u) y = u (c⁻¹ y)`. -/
def trans : H →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun c :=
    { toFun := fun u => DomMulAct.mk c⁻¹ • u
      invFun := fun u => DomMulAct.mk c • u
      map_add' := fun u v => smul_add _ _ _
      map_smul' := fun a u => smul_comm _ _ _
      left_inv := fun u => by beta_reduce; rw [smul_smul, ← DomMulAct.mk_mul, inv_mul_cancel, DomMulAct.mk_one, one_smul]
      right_inv := fun u => by beta_reduce; rw [smul_smul, ← DomMulAct.mk_mul, mul_inv_cancel, DomMulAct.mk_one, one_smul]
      norm_map' := fun u => DomMulAct.norm_smul_Lp _ u }
  map_one' := by
    ext1 u; show DomMulAct.mk (1 : H)⁻¹ • u = u
    rw [inv_one, DomMulAct.mk_one, one_smul]
  map_mul' c d := by
    ext1 u; show DomMulAct.mk (c * d)⁻¹ • u = DomMulAct.mk c⁻¹ • DomMulAct.mk d⁻¹ • u
    rw [smul_smul, ← DomMulAct.mk_mul, mul_inv_rev]

theorem trans_apply (c : H) (u : Lp ℂ 2 μ) : trans μ c u = DomMulAct.mk c⁻¹ • u := rfl

theorem trans_continuous (u : Lp ℂ 2 μ) : Continuous fun c => trans μ c u :=
  (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

include μ in
theorem exists_of_measure [T2Space H] {h : H} (hne : h ≠ 1) :
    ∃ (n : ℕ) (ρ : H →* Matrix.unitaryGroup (Fin n) ℂ), Continuous ρ ∧ ρ h ≠ 1 := by
  -- a function with different values at `1` and `h⁻¹`
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := (1 : H))) (isClosed_singleton (x := h⁻¹))
    (by rw [disjoint_singleton]; exact fun e => hne (inv_eq_one.1 e.symm))
  let f' : BoundedContinuousFunction H ℂ := BoundedContinuousFunction.mkOfCompact ⟨fun x => (f x : ℂ), by fun_prop⟩
  let toL := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
  have hinj : Function.Injective toL := BoundedContinuousFunction.toLp_injective μ
  have htr : ∀ (c : H) (w : BoundedContinuousFunction H ℂ), trans μ c (toL w) =
      toL (w.compContinuous ⟨fun x => c⁻¹ * x, by fun_prop⟩) := fun c w => rfl
  let F := toL f'
  have hF : trans μ h F ≠ F := fun e => by
    have e1 := hinj ((htr h f').symm.trans e)
    have e2 : ((f (h⁻¹ * 1) : ℝ) : ℂ) = (f 1 : ℝ) := DFunLike.congr_fun e1 1
    rw [mul_one, hf0 rfl, hf1 rfl] at e2
    simp at e2
  let k : C(H, Lp ℂ 2 μ) := ⟨fun x => trans μ x F, trans_continuous μ F⟩
  let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := toL ∘L coeff k
  have hB : IsCompactOperator B := (coeff_compact k).clm_comp toL
  have hadj : ∀ c u v, ⟪u, trans μ c v⟫_ℂ = ⟪trans μ c⁻¹ u, v⟫_ℂ := fun c u v => by
    rw [← (trans μ c).inner_map_map (trans μ c⁻¹ u) v, act_inv]
  have hBU : ∀ c u, B (trans μ c u) = trans μ c (B u) := fun c u => by
    show toL _ = trans μ c (toL _)
    rw [htr]
    congr 1
    ext x
    show ⟪trans μ x F, trans μ c u⟫_ℂ = ⟪trans μ (c⁻¹ * x) F, u⟫_ℂ
    rw [hadj, map_mul]; rfl
  obtain ⟨u, hu⟩ : ∃ u, B (trans μ h u) ≠ B u := by
    by_contra! hcon
    refine hF ?_
    have h1 : ∀ u, ⟪trans μ h⁻¹ F, u⟫_ℂ = ⟪F, u⟫_ℂ := fun u => by
      have h2 : ⟪trans μ 1 F, trans μ h u⟫_ℂ = ⟪trans μ 1 F, u⟫_ℂ := DFunLike.congr_fun (hinj (hcon u)) 1
      rw [map_one] at h2
      rw [← hadj]; exact h2
    have h3 : trans μ h⁻¹ F = F := ext_inner_right ℂ h1
    calc trans μ h F = trans μ h (trans μ h⁻¹ F) := by rw [h3]
      _ = F := act_inv _ _ _
  obtain ⟨V, hV, hinv, v, hv, hne'⟩ := exists_subspace (trans μ) (trans μ) B hB hBU hu
  exact exists_matrix (trans μ) (trans_continuous μ) V hinv hv hne'

end Main

/-- **Unitary matrices separate the points of a compact group** (weak form of Peter and Weyl). -/
theorem exists_unitary_ne_one {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] {h : H}
    (hne : h ≠ 1) : ∃ (n : ℕ) (ρ : H →* Matrix.unitaryGroup (Fin n) ℂ), Continuous ρ ∧ ρ h ≠ 1 := by
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  exact exists_of_measure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)) hne

end YangMills.PeterWeyl

#print axioms YangMills.PeterWeyl.exists_unitary_ne_one
