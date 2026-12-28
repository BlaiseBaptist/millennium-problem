import MassGap.FluxCoverSUFill
import MassGap.FluxCoverMain
import MassGap.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # `SU(N)/Z_N` satisfies the assumptions of `FluxCover`, for every `N ≥ 2`

`SU m` is `SU(N)` with `N = m + 2`, and `PSU m` is its image under `u ↦ u ⊗ ū`, which is `SU(N)/Z_N`. `PSU.fluxCover` assumes nothing. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover.SUn
open Function Set Matrix
open scoped Topology NNReal ComplexOrder Matrix.Norms.Frobenius Kronecker

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-! ## The determinant of an exponential -/

theorem hasDerivAt_det {N : ℕ} {γ : ℝ → Mat N} {X : Mat N} (h : HasDerivAt γ X 0) (h0 : γ 0 = 1) :
    HasDerivAt (fun t => (γ t).det) X.trace 0 := by
  have hd : Differentiable ℝ (fun A : Mat N => A.det) := by
    refine ContDiff.differentiable (n := 1) ?_ one_ne_zero
    have hent : ∀ i j, ContDiff ℝ 1 fun A : Mat N => A i j := fun i j => by
      let L : Mat N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact L.contDiff
    simp only [det_apply]
    exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => hent _ _).const_smul _
  have hL := (hd 1).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (1 + t • X).det) (fderiv ℝ (fun A : Mat N => A.det) 1 X) 0 := by
    have hl : HasDerivAt (fun t : ℝ => 1 + t • X) X 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1).congr_deriv (one_smul _ _)
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => 1 + t • X) ?_ hl
    have h2 : 1 + (0 : ℝ) • X = 1 := by simp
    rw [h2]; exact hL
  have h2 : HasDerivAt (fun t : ℝ => (1 + t • X).det) X.trace 0 := by
    have e : (fun t : ℝ => (1 + t • X).det) = fun t : ℝ => 1 + X.trace * (t : ℂ) +
        (det (1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C)).divX.divX.eval (t : ℂ) * (t : ℂ) ^ 2 := by
      funext t
      rw [← det_one_add_smul]; congr 2
    rw [e]
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hp : HasDerivAt (fun t : ℝ => (det (1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C)).divX.divX.eval (t : ℂ)) _ 0 :=
      (Polynomial.hasDerivAt _ ((0 : ℝ) : ℂ)).comp_ofReal
    exact (((ht.const_mul X.trace).const_add 1).add (hp.mul (ht.pow 2))).congr_deriv (by simp)
  rw [← h1.unique h2]
  refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := γ) ?_ h
  rw [h0]; exact hL

theorem det_exp {N : ℕ} (X : Mat N) (t : ℝ) : (NormedSpace.exp (t • X)).det = Complex.exp (t * X.trace) := by
  have h0 := hasDerivAt_det (γ := fun t : ℝ => NormedSpace.exp (t • X)) (X := X)
    (by have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0; rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h) (by simp)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) ((NormedSpace.exp (t • X)).det * X.trace) t := fun t => by
    have e : (fun s : ℝ => (NormedSpace.exp (s • X)).det) = fun s => (NormedSpace.exp (t • X)).det * (NormedSpace.exp ((s - t) • X)).det := by
      funext s
      rw [← det_mul, ← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left _ |>.smul_right _), ← add_smul]; congr 3; ring
    rw [e]
    refine HasDerivAt.const_mul _ ?_
    have h2 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) X.trace (t - t) := by rwa [sub_self]
    exact (HasDerivAt.scomp (h := fun s : ℝ => s - t) t h2 ((hasDerivAt_id t).sub_const t)).congr_deriv (one_smul _ _)
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det * Complex.exp (-(t * X.trace))) 0 t := fun t => by
    have ht : HasDerivAt (fun t : ℝ => -((t : ℂ) * X.trace)) (-X.trace) t := by
      exact ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const X.trace).neg.congr_deriv (by simp)
    exact ((h1 t).mul ht.cexp).congr_deriv (by ring)
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, zero_smul, NormedSpace.exp_zero, det_one, mul_one] at h4
  rw [Complex.exp_neg] at h4
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h4

/-! ## `SU(N)` -/

/-- `SU(N)`, `N = m + 2`. -/
def SU (m : ℕ) : GaugeGroup where
  n := m + 1
  image :=
    { carrier := {u | u.val.det = 1}
      mul_mem' := fun {a b} ha hb => by change (a.val * b.val).det = 1; rw [det_mul, ha, hb, one_mul]
      one_mem' := det_one
      inv_mem' := fun {u} hu => by change (star u.val).det = 1; rw [star_eq_conjTranspose, det_conjTranspose, hu, star_one] }
  imageClosed := isClosed_eq continuous_subtype_val.matrix_det continuous_const
  lieAlgebra :=
    { carrier := {X | star X = -X ∧ X.trace = 0}
      add_mem' := fun ha hb => ⟨by rw [star_add, ha.1, hb.1]; abel, by rw [trace_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c X hX => ⟨by rw [star_smul, hX.1, star_trivial, smul_neg], by rw [trace_smul, hX.2, smul_zero]⟩ }
  generates := fun X => by
    have hU := (Sanity.ofAlgebra (m + 1) ⊤ fun _ _ => Algebra.mem_top).generates X
    constructor
    · rintro ⟨h1, h2⟩ t
      obtain ⟨u, hu⟩ := hU.1 ⟨trivial, h1⟩ t
      have hu' : u.1.val = NormedSpace.exp (t • X) := hu
      exact ⟨⟨u.1, (congrArg Matrix.det hu').trans ((det_exp X t).trans (by rw [h2, mul_zero, Complex.exp_zero]))⟩, hu⟩
    · intro h
      refine ⟨(hU.2 fun t => ?_).2, ?_⟩
      · obtain ⟨u, hu⟩ := h t; exact ⟨⟨u.1, trivial⟩, hu⟩
      · have h1 : (fun t : ℝ => (NormedSpace.exp (t • X)).det) = fun _ => 1 := funext fun t => by
          obtain ⟨u, hu⟩ := h t
          have hu' : u.1.val = NormedSpace.exp (t • X) := hu
          rw [← hu']; exact u.2
        have h2 := hasDerivAt_det (γ := fun t : ℝ => NormedSpace.exp (t • X)) (X := X)
          (by have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0; rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h) (by simp)
        rw [h1] at h2
        exact h2.unique (hasDerivAt_const _ _)

variable {m : ℕ}

/-- The matrix of an element. -/
def vl (u : (SU m).image) : Mat (m + 2) := u.1.val

theorem mem_G (u : (SU m).image) : vl u ∈ G (Finset.univ : Finset (Fin (m + 2))) :=
  ⟨Matrix.mem_unitaryGroup_iff'.1 u.1.2, u.2, fun j hj => absurd (Finset.mem_univ j) hj⟩

/-- An element of `SU(N)` from its matrix. -/
def ofG {A : Mat (m + 2)} (h : A ∈ G (Finset.univ : Finset (Fin (m + 2)))) : (SU m).image :=
  ⟨⟨A, Matrix.mem_unitaryGroup_iff'.2 h.1⟩, h.2.1⟩

theorem val_inj {u v : (SU m).image} (h : vl u = vl v) : u = v := Subtype.ext (Subtype.ext h)

section
attribute [local instance] imageMetric

/-- **`π₀ = π₁ = π₂ = 0` for `SU(N)`**, with Lipschitz maps. -/
theorem cubeExt_SU (m : ℕ) : CubeExt (SU m).image := by
  classical
  rintro k hk f ⟨K, hf⟩
  haveI : @CompactSpace (SU m).image (imageMetric (SU m)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := compactSpace_image (SU m)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨fun _ => 1, ⟨0, LipschitzWith.const 1⟩, ?_⟩
    rintro x ⟨-, a, -⟩; exact a.elim0
  have hf' : LipschitzOnWith K (fun x => vl (f x)) (cubeBdry k) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => hf.dist_le_mul x hx y hy
  obtain ⟨F, F1, F2, F3⟩ := fill_G hk0 hk Finset.univ_nonempty _ ⟨K, hf'⟩ fun x _ => mem_G (f x)
  have hcl : ∀ x : Fin k → ℝ, clamp x ∈ Icc (0 : Fin k → ℝ) 1 := fun x => ⟨fun i => (clamp_mem x i).1, fun i => (clamp_mem x i).2⟩
  let F₀ : (Fin k → ℝ) → (SU m).image := fun x => ofG (F2 _ (hcl x))
  have hb : ∀ x ∈ cubeBdry k, F₀ x = f x := fun x hx => val_inj (by change F (clamp x) = _; rw [clamp_eq hx.1]; exact F3 x hx)
  have hF₀ : UniformContinuous F₀ := by
    have h1 : UniformContinuousOn F (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous F1
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
    exact ⟨δ, hδ, fun {x y} hxy => h2 _ (hcl x) _ (hcl y) (((lipschitz_clamp.dist_le_mul x y).trans (by simp)).trans_lt hxy)⟩
  obtain ⟨H, hH, hH'⟩ := smooth (exists_near (SU m)) hF₀ (E := cubeBdry k)
    ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => by rw [hb x hx, hb y hy]; exact hf.dist_le_mul x hx y hy⟩
  exact ⟨H, hH, fun x hx => (hH' x hx).trans (hb x hx)⟩
end

/-! ## The adjoint representation -/

/-- Pairs of indices as one index. -/
def e (m : ℕ) : Fin (m + 2) × Fin (m + 2) ≃ Fin ((m + 1) * (m + 3) + 1) := finProdFinEquiv.trans (finCongr (by ring))

abbrev Big (m : ℕ) := Matrix (Fin ((m + 1) * (m + 3) + 1)) (Fin ((m + 1) * (m + 3) + 1)) ℂ

/-- The Kronecker product on the joint index. -/
def kr (A B : Mat (m + 2)) : Big m := reindex (e m) (e m) (A ⊗ₖ B)

/-- A big matrix acts on the matrices. -/
def act' (Y : Big m) (X : Mat (m + 2)) : Mat (m + 2) := of fun i j => (Y *ᵥ fun s => X ((e m).symm s).1 ((e m).symm s).2) (e m (i, j))

theorem act_apply (Y : Big m) (X : Mat (m + 2)) (i j : Fin (m + 2)) : act' Y X i j = ∑ k, ∑ l, Y (e m (i, j)) (e m (k, l)) * X k l := by
  rw [act', of_apply, mulVec, dotProduct, ← (e m).sum_comp, Fintype.sum_prod_type]; simp

theorem act_kr (A B X : Mat (m + 2)) : act' (kr A B) X = A * X * Bᵀ := by
  ext i j
  simp only [act_apply, kr, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem act_inj {Y Y' : Big m} (h : ∀ X, act' Y X = act' Y' X) : Y = Y' := by
  ext s t
  obtain ⟨⟨i, j⟩, rfl⟩ := (e m).surjective s
  obtain ⟨⟨k, l⟩, rfl⟩ := (e m).surjective t
  have := congrFun (congrFun (h (Matrix.single k l 1)) i) j
  simpa [act_apply, Matrix.single_apply, ite_and] using this

theorem kr_mul (A B A' B' : Mat (m + 2)) : kr A B * kr A' B' = kr (A * A') (B * B') := by
  simp only [kr, reindex_apply]; rw [submatrix_mul_equiv, mul_kronecker_mul]

theorem kr_one : kr (1 : Mat (m + 2)) 1 = 1 := by simp [kr]

theorem star_kr (A B : Mat (m + 2)) : star (kr A B) = kr (star A) (star B) := by
  ext s t; simp [kr, star_apply]

/-- Complex conjugation of the entries. -/
def cj : Mat (m + 2) →+* Mat (m + 2) := (starRingEnd ℂ).mapMatrix

theorem cj_apply (A : Mat (m + 2)) (i j : Fin (m + 2)) : cj A i j = star (A i j) := rfl
theorem cj_transpose (A : Mat (m + 2)) : (cj A)ᵀ = star A := by ext i j; rfl
theorem cj_star (A : Mat (m + 2)) : cj (star A) = star (cj A) := by ext i j; rfl

/-- `u ↦ u ⊗ ū` on unitary matrices. -/
def adU (m : ℕ) : UnitaryRepresentation (m + 1) →* UnitaryRepresentation ((m + 1) * (m + 3)) where
  toFun u := ⟨kr u.val (cj u.val), Matrix.mem_unitaryGroup_iff'.2 (by
    rw [star_kr, kr_mul, ← cj_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.1 u.2, map_one, kr_one])⟩
  map_one' := Subtype.ext (by change kr 1 (cj 1) = 1; rw [map_one, kr_one])
  map_mul' u v := Subtype.ext (by change kr (u.val * v.val) (cj (u.val * v.val)) = _ * _; rw [map_mul, ← kr_mul])

theorem continuous_adU : Continuous (adU m) := by
  refine Continuous.subtype_mk (continuous_pi fun s => continuous_pi fun t => ?_) _
  simp only [kr, reindex_apply, submatrix_apply, kroneckerMap_apply, cj_apply]
  have h : ∀ i j, Continuous fun u : UnitaryRepresentation (m + 1) => u.val i j := fun i j => (continuous_apply_apply i j).comp continuous_subtype_val
  exact (h _ _).mul (h _ _).star

/-- The derivative of `u ↦ u ⊗ ū`. -/
def dK (m : ℕ) : Mat (m + 2) →ₗ[ℝ] Big m where
  toFun A := kr A 1 + kr 1 (cj A)
  map_add' A B := by ext s t; simp [kr, map_add]; ring
  map_smul' c A := by ext s t; simp [kr, cj_apply]; ring

theorem act_dK (A X : Mat (m + 2)) : act' (dK m A) X = A * X + X * star A := by
  have : act' (dK m A) X = act' (kr A 1) X + act' (kr 1 (cj A)) X := by
    ext i j; simp [dK, act_apply, add_mul, Finset.sum_add_distrib]
  rw [this, act_kr, act_kr, transpose_one, mul_one, one_mul, cj_transpose]

theorem exp_dK (A : Mat (m + 2)) : NormedSpace.exp (dK m A) = kr (NormedSpace.exp A) (cj (NormedSpace.exp A)) := by
  let f : Mat (m + 2) →+* Big m :=
    { toFun := fun A => kr A 1, map_one' := kr_one, map_mul' := fun A B => by rw [kr_mul, mul_one]
      map_zero' := by simp [kr], map_add' := fun A B => by ext s t; simp [kr]; ring }
  let g : Mat (m + 2) →+* Big m :=
    { toFun := fun A => kr 1 (cj A), map_one' := by rw [map_one, kr_one], map_mul' := fun A B => by rw [kr_mul, mul_one, map_mul]
      map_zero' := by simp [kr], map_add' := fun A B => by ext s t; simp [kr, map_add]; ring }
  have hent : ∀ i j, Continuous fun A : Mat (m + 2) => A i j := fun i j => continuous_id.matrix_elem i j
  have hf : Continuous f := continuous_pi fun s => continuous_pi fun t => (hent _ _).mul continuous_const
  have hg : Continuous g := continuous_pi fun s => continuous_pi fun t => continuous_const.mul (hent _ _).star
  have h1 : dK m A = f A + g A := rfl
  have e1 : NormedSpace.exp (f A) = kr (NormedSpace.exp A) 1 := (NormedSpace.map_exp f hf A).symm
  have e2 : NormedSpace.exp (g A) = kr 1 (cj (NormedSpace.exp A)) := (NormedSpace.map_exp g hg A).symm
  rw [h1, Matrix.exp_add_of_commute, e1, e2, kr_mul, mul_one, one_mul]
  · change kr A 1 * kr 1 (cj A) = kr 1 (cj A) * kr A 1; rw [kr_mul, kr_mul, mul_one, one_mul, mul_one, one_mul]

/-- A matrix that commutes with all others is a multiple of `1`. -/
theorem scalar_of_commute {N : ℕ} [NeZero N] {A : Mat N} (h : ∀ X, A * X = X * A) : A = A 0 0 • 1 := by
  ext i j
  have h1 := congrFun (congrFun (h (Matrix.single 0 j 1)) 0) j
  have h2 := congrFun (congrFun (h (Matrix.single j 0 1)) i) 0
  simp [mul_apply, Matrix.single_apply] at h1 h2
  rcases eq_or_ne i j with rfl | hij
  · simp [h1]
  · rw [h2]; simp [hij, hij.symm]

/-- **A `*`-derivation of the matrix algebra comes from a skew matrix of trace zero.** -/
theorem exists_skew {D : Mat (m + 2) →ₗ[ℂ] Mat (m + 2)} (hD : ∀ X Z, D (X * Z) = D X * Z + X * D Z) (hs : ∀ X, D (star X) = star (D X)) :
    ∃ A : Mat (m + 2), star A = -A ∧ A.trace = 0 ∧ ∀ X, D X = A * X - X * A := by
  let B : Mat (m + 2) := ∑ i, D (Matrix.single i 0 1) * Matrix.single 0 i 1
  have hB : ∀ X, D X = B * X - X * B := by
    intro X
    have h1 : ∑ i, D (X * Matrix.single i 0 1) * Matrix.single 0 i 1 = D X + X * B := by
      have : (∑ i, (Matrix.single i i 1 : Mat (m + 2))) = 1 := by
        ext a b; simp [Matrix.sum_apply, Matrix.single_apply, one_apply, ite_and]
      simp only [hD, add_mul, mul_assoc, Finset.sum_add_distrib, Matrix.single_mul_single_same, mul_one, B, Finset.mul_sum]
      rw [← Finset.mul_sum, this, mul_one]
    have h2 : ∑ i, D (X * Matrix.single i 0 1) * Matrix.single 0 i 1 = B * X := by
      have e1 : ∀ i, X * Matrix.single i 0 1 = ∑ j, X j i • Matrix.single j 0 1 := fun i => by
        ext a b; simp [mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
      have e2 : ∀ j, Matrix.single 0 j 1 * X = ∑ i, X j i • Matrix.single 0 i (1 : ℂ) := fun j => by
        ext a b; simp [mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
      simp only [e1, map_sum, map_smul, Finset.sum_mul, B, mul_assoc, e2, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      exact Finset.sum_comm
    rw [← h2, h1]; abel
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = B.trace / (m + 2 : ℕ) := ⟨_, rfl⟩
  have hN : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hA : ∀ X, D X = (B - c • 1) * X - X * (B - c • 1) := fun X => by rw [hB, sub_mul, mul_sub]; simp
  have htr : (B - c • (1 : Mat (m + 2))).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, hc, smul_eq_mul, div_mul_cancel₀ _ hN, sub_self]
  refine ⟨B - c • 1, ?_, htr, hA⟩
  set A := B - c • (1 : Mat (m + 2)) with hAdef
  have h1 : ∀ X, (A + star A) * X = X * (A + star A) := fun X => by
    have := hs (star X)
    rw [star_star, hA, hA (star X), star_sub, star_mul, star_mul, star_star] at this
    rw [add_mul, mul_add]
    have h2 : A * X + star A * X - (X * A + X * star A) = (A * X - X * A) - (X * star A - star A * X) := by abel
    exact sub_eq_zero.1 (by rw [h2, this, sub_self])
  have h2 := scalar_of_commute h1
  have h3 : (A + star A).trace = 0 := by rw [trace_add, star_eq_conjTranspose, trace_conjTranspose, htr, star_zero, add_zero]
  rw [h2, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h3
  rw [(mul_eq_zero.1 h3).resolve_right hN, zero_smul] at h2
  exact eq_neg_of_add_eq_zero_right h2

/-! ## `SU(N)/Z_N` -/

/-- `SU(N)/Z_N`, `N = m + 2`, as the group of the matrices `u ⊗ ū`. -/
def PSU (m : ℕ) : GaugeGroup where
  n := (m + 1) * (m + 3)
  image := (SU m).image.map (adU m)
  imageClosed := by
    exact ((SU m).imageClosed.isCompact.image continuous_adU).isClosed
  lieAlgebra := (SU m).lieAlgebra.map (dK m)
  generates := fun Y => by
    constructor
    · rintro ⟨A, hA, rfl⟩ t
      obtain ⟨u, hu⟩ := ((SU m).generates A).1 hA t
      refine ⟨⟨adU m u.1, u.1, u.2, rfl⟩, ?_⟩
      change kr u.1.val (cj u.1.val) = _
      have hu' : u.1.val = NormedSpace.exp (t • A) := hu
      rw [← map_smul, exp_dK, hu']
    · intro h
      -- the flow acts by automorphisms
      have h1 : ∀ t : ℝ, ∃ u : Mat (m + 2), star u * u = 1 ∧ ∀ X, act' (NormedSpace.exp (t • Y)) X = u * X * star u := fun t => by
        obtain ⟨⟨_, u, hu, rfl⟩, h2⟩ := h t
        have h2' : kr u.val (cj u.val) = NormedSpace.exp (t • Y) := h2
        exact ⟨u.val, Matrix.mem_unitaryGroup_iff'.1 u.2, fun X => by rw [← h2', act_kr, cj_transpose]⟩
      let D : Mat (m + 2) →ₗ[ℂ] Mat (m + 2) :=
        { toFun := act' Y
          map_add' := fun a b => by ext i j; simp [act_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by ext i j; simp [act_apply, Finset.mul_sum, mul_left_comm] }
      have hder : ∀ X, HasDerivAt (fun t : ℝ => act' (NormedSpace.exp (t • Y)) X) (D X) 0 := fun X => by
        have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
          have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0; rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
        let L : Big m →L[ℝ] Mat (m + 2) := LinearMap.toContinuousLinearMap
          { toFun := fun Z => act' Z X
            map_add' := fun a b => by ext i j; simp [act_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c a => by ext i j; simp [act_apply, Finset.mul_sum, mul_assoc] }
        exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      have h0 : ∀ X, act' (NormedSpace.exp ((0 : ℝ) • Y)) X = X := fun X => by
        rw [zero_smul, NormedSpace.exp_zero, ← kr_one, act_kr, transpose_one, one_mul, mul_one]
      have hD : ∀ X Z, D (X * Z) = D X * Z + X * D Z := fun X Z => by
        have h2 := (hder X).mul (hder Z)
        rw [h0, h0] at h2
        refine (hder (X * Z)).unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
        obtain ⟨u, hu, h3⟩ := h1 t
        simp only [Pi.mul_apply, h3]
        rw [mul_assoc (u * X), ← mul_assoc (star u), ← mul_assoc (star u), hu, one_mul]; simp only [mul_assoc]
      have hs : ∀ X, D (star X) = star (D X) := fun X => by
        refine (hder (star X)).unique ((hder X).star.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
        obtain ⟨u, hu, h3⟩ := h1 t
        simp only [h3, star_mul, star_star, mul_assoc]
      obtain ⟨A, hA1, hA2, hA3⟩ := exists_skew hD hs
      refine ⟨A, ⟨hA1, hA2⟩, act_inj fun X => ?_⟩
      rw [act_dK, hA1, mul_neg, ← sub_eq_add_neg]; exact (hA3 X).symm

/-! ## The cover -/

/-- The covering map. -/
def proj (m : ℕ) : (SU m).image →* (PSU m).image := ((adU m).comp (SU m).image.subtype).codRestrict _ fun u => ⟨u.1, u.2, rfl⟩

/-- The central element of a residue. -/
def cen (m : ℕ) (z : ZMod (m + 2)) : (SU m).image := ofG (A := ZMod.stdAddChar z • 1) <| by
  have h : star (ZMod.stdAddChar z) * ZMod.stdAddChar z = 1 := by
    rw [ZMod.stdAddChar_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  refine ⟨?_, ?_, fun j hj => absurd (Finset.mem_univ j) hj⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, h, one_mul, one_smul]
  · rw [det_smul, det_one, mul_one, Fintype.card_fin, ← AddChar.map_nsmul_eq_pow]; simp

theorem cen_val (z : ZMod (m + 2)) : vl (cen m z) = ZMod.stdAddChar z • (1 : Mat (m + 2)) := rfl

/-- The phases of the torus. -/
def ph (m : ℕ) (t : ℝ) (j : Fin (m + 2)) : ℝ := if j = 0 then (m + 1) * t else -t

theorem ph_sum (t : ℝ) : ∑ j, ph m t j = 0 := by
  rw [Fin.sum_univ_succ]; simp [ph, Fin.succ_ne_zero]

/-- A circle in `SU(N)` through the centre. -/
def tor (m : ℕ) (t : ℝ) : (SU m).image := ofG (A := diagonal fun j => Complex.exp (ph m t j * Complex.I)) <| by
  refine ⟨?_, ?_, fun j hj => absurd (Finset.mem_univ j) hj⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  · rw [det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ph_sum]; simp

theorem tor_val (t : ℝ) : vl (tor m t) = diagonal fun j => Complex.exp (ph m t j * Complex.I) := rfl

/-- **`SU(N) → SU(N)/Z_N` satisfies the assumptions**, for every `N ≥ 2`. Nothing is assumed. -/
def PSU.fluxCover (m : ℕ) : YangMills.FluxCover (PSU m) where
  H := SU m
  π := proj m
  continuous := (continuous_adU.comp continuous_subtype_val).subtype_mk _
  surj := by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  Z := ZMod (m + 2)
  ι := cen m
  ι_add := fun z w => val_inj (by
    change ZMod.stdAddChar (z + w) • (1 : Mat (m + 2)) = (ZMod.stdAddChar z • 1) * (ZMod.stdAddChar w • 1)
    rw [AddChar.map_add_eq_mul, smul_mul_smul_comm, one_mul])
  ι_inj := fun z w h => ZMod.injective_stdAddChar (by
    have := congrFun (congrFun (congrArg vl h) 0) 0
    simp only [cen_val, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this; exact this)
  central := fun z u => val_inj (by
    change (ZMod.stdAddChar z • (1 : Mat (m + 2))) * vl u = vl u * (ZMod.stdAddChar z • 1)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  kernel := fun u => by
    have hu := mem_G u
    constructor
    · intro h
      have h1 : kr (vl u) (cj (vl u)) = 1 := congrArg (fun u : (PSU m).image => u.1.val) h
      have h2 : ∀ X, vl u * X = X * vl u := fun X => by
        have h3 := congrArg (fun Y => act' Y X * vl u) h1
        simp only [← kr_one, act_kr, cj_transpose, transpose_one, one_mul, mul_one] at h3
        rwa [mul_assoc, hu.1, mul_one] at h3
      have h3 := scalar_of_commute h2
      have h4 : (vl u 0 0) ^ (m + 2) = 1 := by
        have := hu.2.1
        rw [h3, det_smul, det_one, mul_one, Fintype.card_fin] at this; exact this
      obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp (m + 2) (by omega)).eq_pow_of_pow_eq_one h4
      refine ⟨(i : ZMod (m + 2)), val_inj ?_⟩
      rw [cen_val, h3, ← hi]
      congr 1
      have := ZMod.stdAddChar_coe (N := m + 2) (i : ℤ)
      rw [Int.cast_natCast] at this
      rw [this, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · rintro ⟨z, rfl⟩
      refine Subtype.ext (Subtype.ext ?_)
      change kr (vl (cen m z)) (cj (vl (cen m z))) = 1
      have h := (mem_G (cen m z))
      refine act_inj fun X => ?_
      rw [act_kr, cj_transpose, ← kr_one, act_kr, transpose_one, one_mul, mul_one, cen_val, smul_mul_assoc, one_mul]
      have h1 := G_mul_star h
      rw [cen_val, smul_mul_assoc, one_mul] at h1
      rw [smul_mul_assoc, ← mul_smul_comm, h1, mul_one]
  rank := 1
  torus := fun t => tor m (t 0)
  torus_add := fun s t => val_inj (by
    change vl (tor m (s 0 + t 0)) = vl (tor m (s 0)) * vl (tor m (t 0))
    rw [tor_val, tor_val, tor_val, diagonal_mul_diagonal]
    congr 1; funext j
    rw [← Complex.exp_add]; congr 1
    unfold ph; split_ifs <;> push_cast <;> ring)
  torus_continuous := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.matrix_diagonal (continuous_pi fun j => ?_)
    unfold ph
    split_ifs <;> fun_prop
  torus_mem := fun z => by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨fun _ => -(2 * Real.pi * i / (m + 2 : ℕ)), val_inj ?_⟩
    rw [tor_val, cen_val, ← diagonal_one, ← diagonal_smul]
    congr 1; funext j
    have hN : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    rw [Pi.smul_apply, smul_eq_mul, mul_one, ZMod.stdAddChar_coe]
    unfold ph
    split_ifs
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-i, ?_⟩
      push_cast; field_simp; ring
    · congr 1; push_cast; field_simp
  ext := cubeExt_SU m

open YangMills.LocalBox YangMills.FluxReach in
/-- **The general theorem for `SU(N)/Z_N`**, where nothing is assumed. -/
theorem PSU.ruleReached (m : ℕ) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily (PSU m),
    RuleReached C (fluxRule C (cov (PSU.fluxCover m))) (fluxCoreBy c C (coverAt (PSU.fluxCover m) δ)) :=
  FluxCover.ruleReached (PSU.fluxCover m)

/-! ## Connectedness -/

/-- A group with a `FluxCover` is connected. So the assumptions fail for groups such as `SU(2) × {1, -1}`. -/
theorem _root_.YangMills.FluxCover.isConnected {g : GaugeGroup} (κ : YangMills.FluxCover g) : g.IsConnected := by
  have h : ∀ u v : κ.H.image, Joined u v := fun u v => by
    classical
    letI := imageMetric κ.H
    obtain ⟨F, ⟨K, hF⟩, hF'⟩ := κ.ext 1 (by norm_num) (fun x => if x 0 = 0 then u else v) (by
      refine ⟨⟨dist u v, dist_nonneg⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
      rintro x ⟨-, a, hx⟩ y ⟨-, b, hy⟩
      rw [Subsingleton.elim a 0] at hx; rw [Subsingleton.elim b 0] at hy
      have h1 := dist_le_pi_dist x y 0
      change _ ≤ dist u v * dist x y
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp only [hx, hy, if_true, one_ne_zero, if_false, dist_self] at h1 ⊢
      · positivity
      · rw [dist_zero_left, norm_one] at h1; exact le_mul_of_one_le_right dist_nonneg h1
      · rw [dist_zero_right, norm_one] at h1; rw [dist_comm v u]; exact le_mul_of_one_le_right dist_nonneg h1
      · positivity)
    have hc : Continuous F := hF.continuous
    refine ⟨{ toFun := fun t => F fun _ => (t : ℝ), continuous_toFun := hc.comp (continuous_pi fun _ => continuous_subtype_val), source' := ?_, target' := ?_ }⟩
    · have := hF' (fun _ => 0) ⟨fun _ => by norm_num, 0, Or.inl rfl⟩; simpa using this
    · have := hF' (fun _ => 1) ⟨fun _ => by norm_num, 0, Or.inr rfl⟩; simpa using this
  haveI : PathConnectedSpace κ.H.image := ⟨⟨1⟩, fun u v => h u v⟩
  exact κ.surj.connectedSpace κ.continuous

theorem PSU.isConnected (m : ℕ) : (PSU m).IsConnected := (PSU.fluxCover m).isConnected

end YangMills.FluxCover.SUn

#print axioms YangMills.FluxCover.SUn.PSU.fluxCover
#print axioms YangMills.FluxCover.SUn.PSU.ruleReached
#print axioms YangMills.FluxCover.isConnected
