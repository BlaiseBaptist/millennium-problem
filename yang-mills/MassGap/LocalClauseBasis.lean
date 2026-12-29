import MassGap.LocalClauseSectors
import YangMillsMassGap.G5C2_EigenTrace
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Sectors of a finite group of symmetries

**The mass gap is not proved.** `C k` is a unitary representation of a finite abelian group `K` on a Hilbert space.

* `proj C ψ`: the projection on the vectors with the character `ψ`;
* `exists_joint_basis`: a compact positive operator that commutes with all `C k` has a Hilbert basis of joint eigenvectors. Each has an eigenvalue `μ i ≥ 0` and a character `χ i`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalClause
open Finset YangMillsMassGap.EigenBasis
open scoped InnerProductSpace ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type} [AddCommGroup K]

/-- A unitary representation. -/
structure Rep (C : K → E →L[ℂ] E) : Prop where
  zero : C 0 = 1
  add : ∀ k l, C (k + l) = C k * C l
  norm : ∀ k x, ‖C k x‖ = ‖x‖

variable {C : K → E →L[ℂ] E}

theorem Rep.inner (h : Rep C) (k : K) (x y : E) : ⟪C k x, C k y⟫_ℂ = ⟪x, y⟫_ℂ :=
  LinearIsometry.inner_map_map (⟨(C k).toLinearMap, h.norm k⟩ : E →ₗᵢ[ℂ] E) x y

theorem Rep.cancel (h : Rep C) (k : K) (x : E) : C k (C (-k) x) = x := by
  have := congrArg (fun A : E →L[ℂ] E => A x) (h.add k (-k))
  rw [add_neg_cancel, h.zero] at this; exact this.symm

variable [CompleteSpace E]

theorem Rep.adjoint (h : Rep C) (k : K) : (C k).adjoint = C (-k) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← h.inner k, h.cancel]

variable [Fintype K]

/-- The projection on the character `ψ`. -/
def proj (C : K → E →L[ℂ] E) (ψ : AddChar K ℂ) : E →L[ℂ] E := (Fintype.card K : ℂ)⁻¹ • ∑ k, ψ (-k) • C k

theorem card_ne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

omit [CompleteSpace E] in
theorem proj_apply (ψ : AddChar K ℂ) (x : E) : proj C ψ x = (Fintype.card K : ℂ)⁻¹ • ∑ k, ψ (-k) • C k x := by
  simp [proj, _root_.sum_apply]

omit [CompleteSpace E] in
theorem rep_proj (h : Rep C) (ψ : AddChar K ℂ) (l : K) (x : E) : C l (proj C ψ x) = ψ l • proj C ψ x := by
  rw [proj_apply, map_smul, map_sum, smul_comm (ψ l)]
  congr 1
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft l) _ _ fun k => ?_
  have e : C l (C k x) = C (l + k) x := by rw [h.add]; rfl
  have e2 : -k = l + -(l + k) := by abel
  show C l (ψ (-k) • C k x) = ψ l • ψ (-(l + k)) • C (l + k) x
  rw [map_smul, e, smul_smul, ← AddChar.map_add_eq_mul, ← e2]

omit [CompleteSpace E] in
theorem sum_proj (h : Rep C) (x : E) : ∑ ψ, proj C ψ x = x := by
  classical
  simp_rw [proj_apply]
  rw [← smul_sum, sum_comm]
  have e : ∀ k, ∑ ψ : AddChar K ℂ, ψ (-k) • C k x = if k = 0 then (Fintype.card K : ℂ) • x else 0 := fun k => by
    rw [← sum_smul, AddChar.sum_apply_eq_ite]
    by_cases hk : k = 0
    · subst hk; rw [if_pos neg_zero, if_pos rfl, h.zero]; rfl
    · rw [if_neg (neg_ne_zero.2 hk), if_neg hk, zero_smul]
  simp_rw [e]
  rw [sum_ite_eq' univ (0 : K), if_pos (mem_univ _), smul_smul, inv_mul_cancel₀ card_ne, one_smul]

open Classical in
omit [CompleteSpace E] in
/-- The projection of a joint eigenvector. -/
theorem proj_eigen {χ : AddChar K ℂ} {x : E} (hx : ∀ k, C k x = χ k • x) (ψ : AddChar K ℂ) : proj C ψ x = if χ = ψ then x else 0 := by
  rw [proj_apply]
  have e : ∀ k, ψ (-k) • C k x = (χ - ψ) k • x := fun k => by rw [hx, smul_smul, AddChar.sub_apply, mul_comm]
  simp_rw [e]
  rw [← sum_smul, AddChar.sum_eq_ite]
  by_cases h : χ = ψ
  · rw [if_pos (sub_eq_zero.2 h), if_pos h, smul_smul, inv_mul_cancel₀ card_ne, one_smul]
  · rw [if_neg (sub_ne_zero.2 h), if_neg h, zero_smul, smul_zero]

theorem proj_adjoint (h : Rep C) (ψ : AddChar K ℂ) : (proj C ψ).adjoint = proj C ψ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [proj_apply, proj_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  · simp
  refine Fintype.sum_equiv (Equiv.neg K) _ _ fun k => ?_
  rw [Equiv.neg_apply, inner_smul_left, inner_smul_right, neg_neg, AddChar.map_neg_eq_conj, Complex.conj_conj, ← h.adjoint k, ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace E] in
theorem proj_comm {T : E →L[ℂ] E} (hT : ∀ k, Commute (C k) T) (ψ : AddChar K ℂ) : Commute (proj C ψ) T := by
  unfold proj
  exact (Commute.sum_left _ _ _ fun k _ => (hT k).smul_left _).smul_left _

/-- The vectors with the character `ψ`. -/
def sec (C : K → E →L[ℂ] E) (ψ : AddChar K ℂ) : Submodule ℂ E where
  carrier := {x | ∀ k, C k x = ψ k • x}
  zero_mem' k := by simp
  add_mem' h h' k := by rw [map_add, h k, h' k, smul_add]
  smul_mem' c x h k := by rw [map_smul, h k, smul_comm]

omit [CompleteSpace E] [Fintype K] in
theorem isClosed_sec (ψ : AddChar K ℂ) : IsClosed (sec C ψ : Set E) := by
  have : (sec C ψ : Set E) = ⋂ k, {x | C k x = ψ k • x} := by ext; simp [sec]
  rw [this]
  exact isClosed_iInter fun k => isClosed_eq (C k).continuous (continuous_const_smul _)

omit [CompleteSpace E] in
theorem sec_orthogonal (h : Rep C) : OrthogonalFamily ℂ (fun ψ => sec C ψ) fun ψ => (sec C ψ).subtypeₗᵢ := by
  intro ψ ψ' hne x y
  show ⟪(x : E), (y : E)⟫_ℂ = 0
  obtain ⟨k, hk⟩ : ∃ k, ψ k ≠ ψ' k := by
    by_contra H; push Not at H; exact hne (DFunLike.ext _ _ H)
  have e := h.inner k (x : E) (y : E)
  rw [x.2 k, y.2 k, inner_smul_left, inner_smul_right, ← mul_assoc] at e
  by_contra z
  have e1 : conj (ψ k) * ψ' k = 1 := mul_right_cancel₀ z (by rw [e, one_mul])
  refine hk ?_
  have n : ψ k * conj (ψ k) = 1 := by rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  calc ψ k = ψ k * (conj (ψ k) * ψ' k) := by rw [e1, mul_one]
    _ = ψ' k := by rw [← mul_assoc, n, one_mul]

/-- **A joint eigenbasis.** -/
theorem exists_joint_basis (h : Rep C) (T : E →L[ℂ] E) (hc : IsCompactOperator T) (hp : T.IsPositive) (hT : ∀ k, Commute (C k) T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (μ : ι → ℝ) (χ : ι → AddChar K ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ i, T (b i) = (μ i : ℂ) • b i) ∧ ∀ i k, C k (b i) = χ i k • b i := by
  classical
  haveI : ∀ ψ : AddChar K ℂ, CompleteSpace (sec C ψ) := fun ψ => (isClosed_sec ψ).completeSpace_coe
  have inv : ∀ (ψ : AddChar K ℂ), ∀ x ∈ sec C ψ, T x ∈ sec C ψ := fun ψ x hx k => by
    have e : C k (T x) = T (C k x) := congrArg (fun A : E →L[ℂ] E => A x) (hT k).eq
    rw [e, hx k, map_smul]
  let R : ∀ ψ : AddChar K ℂ, sec C ψ →L[ℂ] sec C ψ := fun ψ => (T ∘L (sec C ψ).subtypeL).codRestrict (sec C ψ) fun x => inv ψ x x.2
  have Rc : ∀ ψ, IsCompactOperator (R ψ) := fun ψ => (hc.comp_clm (sec C ψ).subtypeL).codRestrict (fun x => inv ψ x x.2) (isClosed_sec ψ)
  have Rp : ∀ ψ, (R ψ).IsPositive := fun ψ => by
    refine ⟨fun x y => hp.isSymmetric (x : E) (y : E), fun x => ?_⟩
    exact hp.re_inner_nonneg_left (x : E)
  choose α bb μ m0 _ hb using fun ψ => exists_pos_eigen_hilbertBasis (R ψ) (Rc ψ) (Rp ψ)
  let v : (Σ ψ, α ψ) → E := fun a => (sec C a.1).subtypeₗᵢ (bb a.1 a.2)
  have hv : Orthonormal ℂ v := (sec_orthogonal h).orthonormal_sigma_orthonormal fun ψ => (bb ψ).orthonormal
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have o : ∀ ψ, ⟪w, proj C ψ w⟫_ℂ = 0 := fun ψ => by
      have hu : proj C ψ w ∈ sec C ψ := fun k => rep_proj h ψ k w
      have hmap := ((bb ψ).hasSum_repr ⟨_, hu⟩).mapL ((innerSL ℂ w).comp (sec C ψ).subtypeL)
      have hterm : (fun i => ((innerSL ℂ w).comp (sec C ψ).subtypeL) ((bb ψ).repr ⟨_, hu⟩ i • bb ψ i)) = fun _ => (0 : ℂ) := by
        funext i
        have := (Submodule.mem_orthogonal' _ _).1 hw (v ⟨ψ, i⟩) (Submodule.subset_span ⟨⟨ψ, i⟩, rfl⟩)
        have z : ⟪w, ((bb ψ i : sec C ψ) : E)⟫_ℂ = 0 := this
        simp [z]
      rw [hterm] at hmap
      simpa using (hasSum_zero.unique hmap).symm
    have : ⟪w, w⟫_ℂ = 0 := by
      have e := congrArg (fun y => ⟪w, y⟫_ℂ) (sum_proj h w)
      refine (e.symm.trans (inner_sum _ _ _)).trans ?_
      exact sum_eq_zero fun ψ _ => o ψ
    exact inner_self_eq_zero.1 this
  refine ⟨Σ ψ, α ψ, HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun a => μ a.1 a.2, fun a => a.1, fun a => m0 _ _, fun a => ?_, fun a k => ?_⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact congrArg Subtype.val (hb a.1 a.2)
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact (bb a.1 a.2).2 k

end YangMills.LocalClause

#print axioms YangMills.LocalClause.exists_joint_basis
