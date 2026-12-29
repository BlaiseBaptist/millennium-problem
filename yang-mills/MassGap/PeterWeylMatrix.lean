import MassGap.PeterWeyl
import PublicTheory

/-! # Finite covers of matrix groups are matrix groups

* `exists_injective`: a compact Hausdorff group with a continuous homomorphism to unitary matrices with finite kernel has a continuous
  injective homomorphism to unitary matrices: a block sum of the given one and finitely many from `exists_unitary_ne_one`.
* `ofClosed`: every closed subgroup of a unitary group is a `GaugeGroup`. The matrices `X` with `exp (t X)` in the group for all `t` form a
  vector space, because `exp (t (X + Y))` is the limit of `(exp (t X / n) exp (t Y / n)) ^ n`. So the Lie algebra is no extra input.

Nothing is assumed. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.PeterWeyl
open Filter Function Topology
open NormedSpace (exp)

/-! ## Block sums -/

section Sum
variable {H ι : Type*} [Group H] [TopologicalSpace H] [Fintype ι] [DecidableEq ι]

/-- The block sum of finitely many unitary representations. -/
theorem exists_sum {m : ι → ℕ} (ρ : ∀ i, H →* Matrix.unitaryGroup (Fin (m i)) ℂ) (hρ : ∀ i, Continuous (ρ i)) (N : ℕ)
    (hN : Fintype.card (Σ i, Fin (m i)) = N) :
    ∃ σ : H →* Matrix.unitaryGroup (Fin N) ℂ, Continuous σ ∧ ∀ h, σ h = 1 → ∀ i, ρ i h = 1 := by
  let e : (Σ i, Fin (m i)) ≃ Fin N := Fintype.equivFinOfCardEq hN
  let M : H → Matrix (Fin N) (Fin N) ℂ := fun h => (Matrix.blockDiagonal' fun i => (ρ i h).val).submatrix e.symm e.symm
  have h1 : M 1 = 1 := by
    have : (fun i => (ρ i 1).val) = (1 : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) := funext fun i => by rw [map_one]; rfl
    show Matrix.submatrix _ _ _ = _
    rw [this, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
  have h2 : ∀ a b, M (a * b) = M a * M b := fun a b => by
    show Matrix.submatrix _ _ _ = Matrix.submatrix _ _ _ * Matrix.submatrix _ _ _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
    congr 2; funext i; rw [map_mul]; rfl
  have h3 : ∀ a, star (M a) = M a⁻¹ := fun a => by
    show (Matrix.submatrix _ _ _).conjTranspose = Matrix.submatrix _ _ _
    rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal'_conjTranspose]
    congr 2; funext i; rw [map_inv]; rfl
  let σ : H →* Matrix.unitaryGroup (Fin N) ℂ :=
    { toFun := fun a => ⟨M a, by rw [Matrix.mem_unitaryGroup_iff, h3, ← h2, mul_inv_cancel, h1]⟩
      map_one' := Subtype.ext h1
      map_mul' := fun a b => Subtype.ext (h2 a b) }
  refine ⟨σ, ?_, fun h hh i => Subtype.ext ?_⟩
  · refine Continuous.subtype_mk (Continuous.matrix_submatrix (Continuous.matrix_blockDiagonal' ?_) _ _) _
    exact continuous_pi fun i => continuous_subtype_val.comp (hρ i)
  · ext a b
    have h4 : M h = 1 := congrArg Subtype.val hh
    have h5 := congrFun (congrFun h4 (e ⟨i, a⟩)) (e ⟨i, b⟩)
    simp only [M, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq] at h5
    rw [h5, Matrix.one_apply]
    show _ = (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) a b
    rw [Matrix.one_apply]
    simp

end Sum

/-- **A finite cover of a matrix group is a matrix group**: finitely many unitary representations and `π` together are injective. -/
theorem exists_injective {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] {p : ℕ}
    (π : H →* UnitaryRepresentation p) (hπ : Continuous π) (hfin : (π.ker : Set H).Finite) :
    ∃ (n : ℕ) (σ : H →* UnitaryRepresentation n), Continuous σ ∧ Injective σ ∧ IsClosedEmbedding σ := by
  classical
  let I := {h : H // h ∈ π.ker ∧ h ≠ 1}
  haveI : Finite I := (hfin.subset fun h (hh : h ∈ π.ker ∧ h ≠ 1) => hh.1).to_subtype
  letI : Fintype I := Fintype.ofFinite I
  choose m ρ hρ hne using fun i : I => exists_unitary_ne_one i.2.2
  let m' : Option I → ℕ := fun o => o.elim (p + 1) m
  let ρ' : ∀ o, H →* Matrix.unitaryGroup (Fin (m' o)) ℂ := fun o => match o with
    | none => π
    | some i => ρ i
  have hρ' : ∀ o, Continuous (ρ' o) := fun o => match o with
    | none => hπ
    | some i => hρ i
  haveI : Nonempty (Σ o, Fin (m' o)) := ⟨⟨none, (0 : Fin (p + 1))⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Σ o, Fin (m' o)))
  obtain ⟨σ, h1, h2⟩ := exists_sum ρ' hρ' (n + 1) hn
  have h3 : Injective σ := (injective_iff_map_eq_one σ).2 fun h hh => by
    by_contra hne'
    exact hne ⟨h, h2 h hh none, hne'⟩ (h2 h hh (some ⟨h, h2 h hh none, hne'⟩))
  exact ⟨n, σ, h1, h3, h1.isClosedEmbedding h3⟩

/-! ## The Lie algebra of a closed matrix group -/

section Exp
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

theorem norm_pow_sub_le {a b : B} {C : ℝ} (ha : ‖a‖ ≤ 1) {n : ℕ} (hb : ∀ k ≤ n, ‖b ^ k‖ ≤ C) : ∀ k ≤ n, ‖a ^ k - b ^ k‖ ≤ k * (‖a - b‖ * C)
  | 0, _ => by simp
  | k + 1, hk => by
    have h1 := norm_pow_sub_le ha hb k (by omega)
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    calc _ ≤ ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ * ‖b ^ k‖ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (k * (‖a - b‖ * C)) + ‖a - b‖ * C := add_le_add (mul_le_mul ha h1 (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (hb k (by omega)) (norm_nonneg _))
      _ = _ := by push_cast; ring

/-- A curve through `1` with derivative `Z` and values of norm at most `1`: its powers converge to the exponential. -/
theorem tendsto_pow_exp {c : ℝ → B} {Z : B} (hc : ∀ s, ‖c s‖ ≤ 1) (h0 : c 0 = 1) (hd : HasDerivAt c Z 0) (t : ℝ) :
    Tendsto (fun n : ℕ => c (t / (n + 1)) ^ (n + 1)) atTop (𝓝 (exp (t • Z))) := by
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hec : Continuous fun s : ℝ => exp (s • (t • Z)) := NormedSpace.exp_continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hec.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hd2 : HasDerivAt (fun s : ℝ => c s - exp (s • Z)) 0 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
    have h2 := hd.sub h1
    rw [zero_smul, NormedSpace.exp_zero, one_mul, sub_self] at h2
    exact h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ η * |t| * C < ε := by
    refine ⟨ε / (|t| * C + 1), by positivity, ?_⟩
    rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg t) hC0]
  have h3 := (hasDerivAt_iff_isLittleO.1 hd2).bound hη
  have h4 : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually h3)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h5 := hN n hn
  simp only [h0, zero_smul, NormedSpace.exp_zero, sub_self, sub_zero, smul_zero] at h5
  have hpow : ∀ k : ℕ, exp ((t / (n + 1)) • Z) ^ k = exp (((k : ℝ) / (n + 1)) • (t • Z)) := fun k => by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]; congr 2; ring
  have h6 : exp (t • Z) = exp ((t / (n + 1)) • Z) ^ (n + 1) := by
    rw [hpow]; push_cast; rw [div_self hn1.ne', one_smul]
  have h7 := norm_pow_sub_le (b := exp ((t / (n + 1)) • Z)) (C := C) (hc (t / (n + 1))) (n := n + 1) (fun k hk => by
    rw [hpow]
    refine hC _ ⟨by positivity, (div_le_one hn1).2 (by exact_mod_cast hk)⟩) (n + 1) le_rfl
  rw [dist_eq_norm, h6]
  refine h7.trans_lt (lt_of_le_of_lt ?_ hη')
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn1] at h5
  calc _ ≤ ((n + 1 : ℕ) : ℝ) * (η * (|t| / (n + 1)) * C) := by gcongr
    _ = η * |t| * C := by push_cast; field_simp

end Exp

section Closed
variable {n : ℕ}

/-- `X` is tangent to the group: `exp (t X)` stays in it. -/
def Tangent (K : Subgroup (UnitaryRepresentation n)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  ∀ t : ℝ, exp (t • X) ∈ Set.range (fun u : K ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

open scoped Matrix.Norms.L2Operator in
theorem Tangent.add {K : Subgroup (UnitaryRepresentation n)} (hK : IsClosed (K : Set (UnitaryRepresentation n)))
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hX : Tangent K X) (hY : Tangent K Y) : Tangent K (X + Y) := by
  intro t
  choose a ha using hX
  choose b hb using hY
  have h0 : HasDerivAt (fun s : ℝ => exp (s • X) * exp (s • Y)) (X + Y) 0 := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ))
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h
    exact h
  have h1 := tendsto_pow_exp (c := fun s : ℝ => exp (s • X) * exp (s • Y)) (fun s => by
    have e : exp (s • X) * exp (s • Y) = ((a s * b s : K).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      rw [← ha s, ← hb s]; rfl
    show ‖exp (s • X) * exp (s • Y)‖ ≤ 1
    rw [e]
    exact (CStarRing.norm_of_mem_unitary (a s * b s : K).1.2).le) (by simp) h0 t
  let w : ℕ → K := fun k => (a (t / (k + 1)) * b (t / (k + 1))) ^ (k + 1)
  have h2 : Tendsto (fun k => ((w k).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) atTop (𝓝 (exp (t • (X + Y)))) := by
    refine h1.congr fun k => ?_
    show (exp ((t / (k + 1)) • X) * exp ((t / (k + 1)) • Y)) ^ (k + 1) = _
    rw [← ha, ← hb]; rfl
  have h3 : exp (t • (X + Y)) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    isClosed_unitary.mem_of_tendsto h2 (Eventually.of_forall fun k => (w k).1.2)
  have h4 : Tendsto (fun k => (w k).1) atTop (𝓝 (⟨_, h3⟩ : UnitaryRepresentation n)) := tendsto_subtype_rng.2 h2
  exact ⟨⟨⟨_, h3⟩, hK.mem_of_tendsto h4 (Eventually.of_forall fun k => (w k).2)⟩, rfl⟩

/-- **Every closed subgroup of a unitary group is a `GaugeGroup`.** -/
def ofClosed (K : Subgroup (UnitaryRepresentation n)) (hK : IsClosed (K : Set (UnitaryRepresentation n))) : GaugeGroup where
  n := n
  image := K
  imageClosed := hK
  lieAlgebra :=
    { carrier := {X | Tangent K X}
      add_mem' := fun hX hY => hX.add hK hY
      zero_mem' := fun t => ⟨1, by rw [smul_zero, NormedSpace.exp_zero]; rfl⟩
      smul_mem' := fun a X hX t => by rw [smul_smul]; exact hX (t * a) }
  generates := fun _ => Iff.rfl

end Closed

/-- **The covering group as a `GaugeGroup`.** A compact Hausdorff group `H` that covers `g` with finite kernel is isomorphic, as a
topological group, to the group of a `GaugeGroup` `K`, and the covering map goes over to `K`. -/
theorem exists_gaugeGroup {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] {g : GaugeGroup}
    (π : H →* g.image) (hπ : Continuous π) (hs : Surjective π) (hfin : (π.ker : Set H).Finite) :
    ∃ (K : GaugeGroup) (e : H ≃ₜ* K.image) (ϖ : K.image →* g.image), Continuous ϖ ∧ Surjective ϖ ∧ ∀ x, ϖ (e x) = π x := by
  have hker : (g.image.subtype.comp π).ker = π.ker := by
    ext x; simp [MonoidHom.mem_ker]
  obtain ⟨n, σ, h1, h2, h3⟩ := exists_injective (g.image.subtype.comp π) (continuous_subtype_val.comp hπ) (by rwa [hker])
  have hcl : IsClosed (σ.range : Set (UnitaryRepresentation n)) := by rw [MonoidHom.coe_range]; exact h3.isClosed_range
  let K := ofClosed σ.range hcl
  let e₀ : H ≃* K.image := MonoidHom.ofInjective h2
  have he : Continuous e₀ := h1.subtype_mk _
  let e₁ : H ≃ₜ K.image := he.homeoOfEquivCompactToT2 (f := e₀.toEquiv)
  let e : H ≃ₜ* K.image := { e₀ with continuous_toFun := he, continuous_invFun := e₁.symm.continuous }
  refine ⟨K, e, π.comp e.symm.toMulEquiv.toMonoidHom, hπ.comp e.symm.continuous, hs.comp e.symm.surjective, fun x => ?_⟩
  exact congrArg π (e.symm_apply_apply x)

end YangMills.PeterWeyl

#print axioms YangMills.PeterWeyl.exists_injective
#print axioms YangMills.PeterWeyl.ofClosed
#print axioms YangMills.PeterWeyl.exists_gaugeGroup
