import MassGap.FluxCoverSUQuot

/-! # `SU(N)/Z_d` as a gauge group

`Zd m d` is the image of `SU(N)`, `N = m + 2`, under `u ↦ (u ⊗ ū) ⊕ u^{⊗d}`. The kernel is the group of the scalars `c` with `c ^ d = 1`
(`Zd.kernel`), which has `d` elements when `d` divides `N` (`Zd.card_kernel`). `Zd.isSimple`, `Zd.isSUQuotient`: so it is a simple
group whose cover is proved. `d = 1` gives `SU(N)` in another matrix form. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover.SUn
open Function Set Matrix
open scoped Topology NNReal ComplexOrder Matrix.Norms.Frobenius

/-! ## One-parameter groups -/

theorem deriv_exp {M : ℕ} (X : Mat M) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0; rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

theorem exp_neg_mul {M : ℕ} (X : Mat M) (t : ℝ) : NormedSpace.exp (t • -X) * NormedSpace.exp (t • X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).neg_left.smul_left t).smul_right t), smul_neg, neg_add_cancel, NormedSpace.exp_zero]

theorem exp_mul_neg {M : ℕ} (X : Mat M) (t : ℝ) : NormedSpace.exp (t • X) * NormedSpace.exp (t • -X) = 1 := mul_eq_one_comm.1 (exp_neg_mul X t)

theorem exp_add' {M : ℕ} (X : Mat M) (s t : ℝ) : NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)]

/-- A differentiable one-parameter group is an exponential. -/
theorem eq_exp {M : ℕ} {φ : ℝ → Mat M} {Y : Mat M} (h0 : φ 0 = 1) (hadd : ∀ s t, φ (s + t) = φ s * φ t) (hd : HasDerivAt φ Y 0) (t : ℝ) :
    φ t = NormedSpace.exp (t • Y) := by
  have h1 : ∀ t, HasDerivAt φ (φ t * Y) t := fun t => by
    have e : φ = fun s => φ t * φ (s - t) := by funext s; rw [← hadd]; congr 1; ring
    have h2 : HasDerivAt φ Y (t - t) := by rwa [sub_self]
    have h3 := (HasDerivAt.scomp (h := fun s : ℝ => s - t) t h2 ((hasDerivAt_id t).sub_const t)).congr_deriv (one_smul _ _)
    have h4 := h3.const_mul (φ t)
    rw [e]; refine HasDerivAt.congr_deriv h4 ?_; simp only [sub_self, h0, mul_one]
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ t * NormedSpace.exp (t • -Y)) 0 t := fun t => by
    refine ((h1 t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Y) t)).congr_deriv ?_
    rw [mul_assoc, neg_mul, mul_neg, add_neg_cancel]
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t 0
  simp only [h0, zero_smul, NormedSpace.exp_zero, mul_one] at h3
  calc φ t = φ t * (NormedSpace.exp (t • -Y) * NormedSpace.exp (t • Y)) := by rw [exp_neg_mul, mul_one]
    _ = _ := by rw [← mul_assoc, h3, one_mul]

theorem deriv_conj {M : ℕ} (A B : Mat M) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) * B * NormedSpace.exp (t • -A)) (A * B - B * A) 0 := by
  refine (((deriv_exp A).mul_const B).mul (deriv_exp (-A))).congr_deriv ?_
  simp [sub_eq_add_neg]

/-! ## The image of `SU(N)` under a representation that contains the adjoint one -/

/-- A smooth `*`-representation whose image determines `u ⊗ ū`. -/
structure Rep (m : ℕ) where
  n : ℕ
  ρ : Mat (m + 2) →* Mat (n + 1)
  smooth : ContDiff ℝ 1 ρ
  star_map : ∀ u, ρ (star u) = star (ρ u)
  ψ : Mat (n + 1) →ₗ[ℝ] Big m
  ad : ∀ u, ψ (ρ u) = kr u (cj u)

namespace Rep
variable {m : ℕ} (r : Rep m)

/-- The derivative at `1`. -/
def L : Mat (m + 2) →ₗ[ℝ] Mat (r.n + 1) := (fderiv ℝ r.ρ 1).toLinearMap

theorem deriv_comp {γ : ℝ → Mat (m + 2)} {X : Mat (m + 2)} (h : HasDerivAt γ X 0) (h0 : γ 0 = 1) : HasDerivAt (fun t => r.ρ (γ t)) (r.L X) 0 := by
  refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := γ) ?_ h
  rw [h0]; exact (r.smooth.differentiable one_ne_zero 1).hasFDerivAt

theorem map_exp (A : Mat (m + 2)) (t : ℝ) : r.ρ (NormedSpace.exp (t • A)) = NormedSpace.exp (t • r.L A) :=
  eq_exp (φ := fun t => r.ρ (NormedSpace.exp (t • A))) (by simp) (fun s t => by simp only [exp_add', map_mul]) (r.deriv_comp (deriv_exp A) (by simp)) t

theorem deriv_ψ {γ : ℝ → Mat (r.n + 1)} {X : Mat (r.n + 1)} (h : HasDerivAt γ X 0) : HasDerivAt (fun t => r.ψ (γ t)) (r.ψ X) 0 :=
  (LinearMap.toContinuousLinearMap r.ψ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem ψ_L (A : Mat (m + 2)) : r.ψ (r.L A) = dK m A := by
  refine (r.deriv_ψ (r.deriv_comp (deriv_exp A) (by simp))).unique ((deriv_exp (dK m A)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change r.ψ (r.ρ _) = _
  rw [r.ad, ← exp_dK, map_smul]

theorem L_inj {A : Mat (m + 2)} (hA : A ∈ su m) (h : r.L A = 0) : A = 0 := dK_inj hA (by rw [← r.ψ_L, h, map_zero])

theorem L_conj {u v : Mat (m + 2)} (huv : u * v = 1) (B : Mat (m + 2)) : r.L (u * B * v) = r.ρ u * r.L B * r.ρ v := by
  have h1 := r.deriv_comp (γ := fun s : ℝ => u * NormedSpace.exp (s • B) * v) (((deriv_exp B).const_mul u).mul_const v) (by simp [huv])
  have h2 := ((r.deriv_comp (deriv_exp B) (by simp)).const_mul (r.ρ u)).mul_const (r.ρ v)
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [map_mul]))

theorem L_br (A B : Mat (m + 2)) : r.L (A * B - B * A) = r.L A * r.L B - r.L B * r.L A := by
  have h1 : HasDerivAt (fun t : ℝ => r.L (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • -A))) (r.L (A * B - B * A)) 0 :=
    (LinearMap.toContinuousLinearMap r.L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (deriv_conj A B)
  refine h1.unique ((deriv_conj (r.L A) (r.L B)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change r.L _ = _
  rw [r.L_conj (exp_mul_neg A t), r.map_exp, r.map_exp, map_neg]

/-- The representation on unitary matrices. -/
def hom : UnitaryRepresentation (m + 1) →* UnitaryRepresentation r.n where
  toFun u := ⟨r.ρ u.val, Matrix.mem_unitaryGroup_iff'.2 (by rw [← r.star_map, ← map_mul, Matrix.mem_unitaryGroup_iff'.1 u.2, map_one])⟩
  map_one' := Subtype.ext (map_one r.ρ)
  map_mul' u v := Subtype.ext (map_mul r.ρ u.val v.val)

theorem continuous_hom : Continuous r.hom := (r.smooth.continuous.comp continuous_subtype_val).subtype_mk _

/-- Two unitary matrices with the same adjoint action differ by a scalar. -/
theorem scalar_of_ad {u v : Mat (m + 2)} (hu : star u * u = 1) (hv : star v * v = 1) (h : kr u (cj u) = kr v (cj v)) : ∃ c : ℂ, u = c • v := by
  have h1 : ∀ X, (star v * u) * X = X * (star v * u) := fun X => by
    have h2 := congrArg (fun Y => star v * act' Y X * u) h
    simp only [act_kr, cj_transpose] at h2
    calc star v * u * X = star v * (u * X * star u) * u := by simp only [mul_assoc, hu, mul_one]
      _ = star v * (v * X * star v) * u := h2
      _ = (star v * v) * X * (star v * u) := by simp only [mul_assoc]
      _ = _ := by rw [hv, one_mul]
  refine ⟨(star v * u) 0 0, ?_⟩
  calc u = v * star v * u := by rw [mul_eq_one_comm.1 hv, one_mul]
    _ = v * (star v * u) := mul_assoc _ _ _
    _ = v * ((star v * u) 0 0 • 1) := congrArg (v * ·) (scalar_of_commute h1)
    _ = _ := by rw [mul_smul_comm, mul_one]

/-- **The image of `SU(N)`** as a gauge group. -/
def group : GaugeGroup where
  n := r.n
  image := (SU m).image.map r.hom
  imageClosed := ((SU m).imageClosed.isCompact.image r.continuous_hom).isClosed
  lieAlgebra := (su m).map r.L
  generates := fun Y => by
    constructor
    · rintro ⟨A, hA, rfl⟩ t
      obtain ⟨u, hu⟩ := ((SU m).generates A).1 hA t
      have hu' : u.1.val = NormedSpace.exp (t • A) := hu
      refine ⟨⟨r.hom u.1, u.1, u.2, rfl⟩, ?_⟩
      change r.ρ u.1.val = _
      rw [hu', r.map_exp]
    · intro h
      have h1 : ∀ t : ℝ, ∃ u : (SU m).image, r.ρ (vl u) = NormedSpace.exp (t • Y) := fun t => by
        obtain ⟨⟨_, u, hu, rfl⟩, h2⟩ := h t; exact ⟨⟨u, hu⟩, h2⟩
      -- the adjoint part has a generator
      have h2 : ∀ t : ℝ, r.ψ (NormedSpace.exp (t • Y)) = NormedSpace.exp (t • r.ψ Y) := fun t => by
        refine eq_exp (φ := fun t : ℝ => r.ψ (NormedSpace.exp (t • Y))) ?_ (fun s t => ?_) (r.deriv_ψ (deriv_exp Y)) t
        · simp only [zero_smul, NormedSpace.exp_zero]; rw [← map_one r.ρ, r.ad, map_one, kr_one]
        · obtain ⟨u, hu⟩ := h1 s; obtain ⟨v, hv⟩ := h1 t
          simp only [exp_add']
          rw [← hu, ← hv, ← map_mul, r.ad, r.ad, r.ad, kr_mul, map_mul]
      obtain ⟨A, hA, hAY⟩ : r.ψ Y ∈ (PSU m).lieAlgebra := ((PSU m).generates _).2 fun t => by
        obtain ⟨u, hu⟩ := h1 t
        refine ⟨⟨adU m u.1, u.1, u.2, rfl⟩, ?_⟩
        change kr (vl u) (cj (vl u)) = NormedSpace.exp (t • r.ψ Y)
        rw [← h2, ← hu, r.ad]
      -- what remains takes values in a finite group
      let W : ℝ → Mat (r.n + 1) := fun t => NormedSpace.exp (t • Y) * NormedSpace.exp (t • -r.L A)
      have hW : ∀ t, ∃ c : ℂ, c ^ (m + 2) = 1 ∧ W t = r.ρ (c • 1) := fun t => by
        obtain ⟨u, hu⟩ := h1 t
        obtain ⟨v, hv⟩ := ((SU m).generates A).1 hA t
        have hv' : vl v = NormedSpace.exp (t • A) := hv
        obtain ⟨c, hc⟩ := scalar_of_ad (mem_G u).1 (mem_G v).1 (by
          rw [← r.ad, hu, h2, hv', ← exp_dK, map_smul]; exact congrArg (fun Z => NormedSpace.exp (t • Z)) hAY.symm)
        refine ⟨c, ?_, ?_⟩
        · have h3 := (mem_G u).2.1
          rwa [hc, det_smul, (mem_G v).2.1, mul_one, Fintype.card_fin] at h3
        · have h3 : vl u = (c • 1) * vl v := by rw [smul_mul_assoc, one_mul]; exact hc
          simp only [W]
          rw [← hu, h3, map_mul, hv', r.map_exp, mul_assoc, exp_mul_neg, mul_one]
      have hcomm : ∀ s t, W s * NormedSpace.exp (t • r.L A) = NormedSpace.exp (t • r.L A) * W s := fun s t => by
        obtain ⟨c, -, h3⟩ := hW s
        rw [h3, ← r.map_exp, ← map_mul, ← map_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      have hY : ∀ t, NormedSpace.exp (t • Y) = W t * NormedSpace.exp (t • r.L A) := fun t => by simp only [W]; rw [mul_assoc, exp_neg_mul, mul_one]
      have hadd : ∀ s t, W (s + t) = W s * W t := fun s t => by
        have h3 : W (s + t) * NormedSpace.exp ((s + t) • r.L A) = W s * W t * NormedSpace.exp ((s + t) • r.L A) := by
          rw [← hY, exp_add', hY s, hY t, exp_add', mul_assoc, ← mul_assoc _ (W t), ← hcomm]; simp only [mul_assoc]
        have h4 := congrArg (· * NormedSpace.exp ((s + t) • -r.L A)) h3
        simpa only [mul_assoc, exp_mul_neg, mul_one] using h4
      have hpow : ∀ (k : ℕ) (s : ℝ), W (k * s) = W s ^ k := fun k s => by
        induction k with
        | zero => simp [W]
        | succ k ih => rw [pow_succ, ← ih, ← hadd]; congr 1; push_cast; ring
      have hW1 : ∀ t, W t = 1 := fun t => by
        have h3 := hpow (m + 2) (t / (m + 2 : ℕ))
        obtain ⟨c, hc, h4⟩ := hW (t / (m + 2 : ℕ))
        rw [mul_div_cancel₀ _ (by exact_mod_cast (by omega : m + 2 ≠ 0)), h4, ← map_pow, smul_pow, hc, one_pow, one_smul, map_one] at h3
        exact h3
      refine ⟨A, hA, (deriv_exp (r.L A)).unique ((deriv_exp Y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))⟩
      change _ = NormedSpace.exp (t • Y)
      rw [hY, hW1, one_mul]

/-- The map from `SU(N)`. -/
def proj : (SU m).image →* r.group.image := (r.hom.comp (SU m).image.subtype).codRestrict _ fun u => ⟨u.1, u.2, rfl⟩

theorem proj_eq_one (u : (SU m).image) : r.proj u = 1 ↔ r.ρ (vl u) = 1 :=
  ⟨fun h => congrArg (fun u : r.group.image => u.1.val) h, fun h => Subtype.ext (Subtype.ext h)⟩

theorem scalar_of_one {u : Mat (m + 2)} (hu : star u * u = 1) (h : r.ρ u = 1) : ∃ c : ℂ, u = c • 1 :=
  scalar_of_ad hu (by simp) (by rw [← r.ad, ← r.ad, h, map_one r.ρ])

theorem isSUQuotient : IsSUQuotient r.group :=
  ⟨m, r.proj, (r.continuous_hom.comp continuous_subtype_val).subtype_mk _, by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩,
    fun u h => r.scalar_of_one (mem_G u).1 ((r.proj_eq_one u).1 h)⟩

theorem isConnected : r.group.IsConnected := (quotientCover r.isSUQuotient).isConnected

/-- **The image is simple.** -/
theorem isSimple : r.group.IsSimple := by
  have hbr : ∀ X ∈ su m, ∀ Y ∈ su m, X * Y - Y * X ∈ su m := fun X hX Y hY => by
    refine mem_su.2 ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
    rw [star_sub, star_mul, star_mul, (mem_su.1 hX).1, (mem_su.1 hY).1]; noncomm_ring
  constructor
  · obtain ⟨X, hX, Y, hY, h⟩ := exists_br (m := m)
    exact ⟨r.L X, ⟨X, hX, rfl⟩, r.L Y, ⟨Y, hY, rfl⟩, fun h0 => h (r.L_inj (hbr X hX Y hY) ((r.L_br X Y).trans h0))⟩
  · intro J hJ hid
    have hJ' : J ≤ (su m).map r.L := hJ
    have key := ideal_eq (I := J.comap r.L ⊓ su m) inf_le_right (fun X hX Y hY => ⟨by
      change r.L (X * Y - Y * X) ∈ J
      rw [r.L_br]; exact hid _ ⟨X, hX, rfl⟩ _ hY.1, hbr X hX Y hY.2⟩)
    rcases key with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun Y hY => ?_
      obtain ⟨A, hA, rfl⟩ := hJ' hY
      have : A ∈ J.comap r.L ⊓ su m := ⟨hY, hA⟩
      rw [h] at this
      have h0 : A = 0 := (Submodule.mem_bot ℝ).1 this
      exact (congrArg r.L h0).trans (map_zero _)
    · right
      refine le_antisymm hJ ?_
      rintro _ ⟨A, hA, rfl⟩
      have : A ∈ su m := hA
      rw [← h] at this; exact this.1

end Rep

/-! ## Tensor powers -/

variable (m d : ℕ)

/-- The `d`-th tensor power. -/
def tens : Mat (m + 2) →* Matrix (Fin d → Fin (m + 2)) (Fin d → Fin (m + 2)) ℂ where
  toFun u := of fun a b => ∏ i, u (a i) (b i)
  map_one' := by
    ext a b
    rw [of_apply, one_apply]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)
  map_mul' u v := by
    ext a b
    simp only [of_apply, mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

abbrev Ix := Fin ((m + 1) * (m + 3) + 1) ⊕ (Fin d → Fin (m + 2))

/-- The two summands on one index. -/
def ix : Ix m d ≃ Fin (Fintype.card (Ix m d) - 1 + 1) := Fintype.equivFinOfCardEq (by
  have : 0 < Fintype.card (Ix m d) := Fintype.card_pos
  omega)

theorem contDiff_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} {f : E → Mat M} (h : ∀ i j, ContDiff ℝ 1 fun x => f x i j) :
    ContDiff ℝ 1 f := by
  have e : f = fun x => ∑ i, ∑ j, f x i j • (Matrix.single i j 1 : Mat M) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f x)]
    simp [Matrix.smul_single]
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const

/-- `u ↦ (u ⊗ ū) ⊕ u^{⊗d}`. -/
def zdRep : Rep m where
  n := Fintype.card (Ix m d) - 1
  ρ :=
    { toFun := fun u => reindex (ix m d) (ix m d) (fromBlocks (kr u (cj u)) 0 0 (tens m d u))
      map_one' := by rw [map_one, map_one, kr_one, fromBlocks_one]; simp
      map_mul' := fun u v => by
        simp only [reindex_apply]
        rw [submatrix_mul_equiv, fromBlocks_multiply, kr_mul, map_mul, map_mul]; simp }
  smooth := by
    have hent : ∀ i j, ContDiff ℝ 1 fun A : Mat (m + 2) => A i j := fun i j => by
      let L : Mat (m + 2) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact L.contDiff
    refine contDiff_entries fun s t => ?_
    change ContDiff ℝ 1 fun u => fromBlocks (kr u (cj u)) 0 0 (tens m d u) ((ix m d).symm s) ((ix m d).symm t)
    rcases (ix m d).symm s with a | a <;> rcases (ix m d).symm t with b | b
    · exact (hent _ _).mul (Complex.conjCLE.contDiff.comp (hent _ _))
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ 1 fun u : Mat (m + 2) => ∏ i, u (a i) (b i)
      exact contDiff_prod fun i _ => hent _ _
  star_map := fun u => by
    have h1 : tens m d (star u) = star (tens m d u) := by ext a b; simp [tens, star_apply]
    have h2 : star (kr u (cj u)) = kr (star u) (cj (star u)) := by rw [star_kr, cj_star]
    change reindex _ _ (fromBlocks _ 0 0 (tens m d (star u))) = star (reindex _ _ _)
    rw [h1, ← h2]
    simp [star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose]
  ψ :=
    { toFun := fun Z => of fun s t => Z (ix m d (Sum.inl s)) (ix m d (Sum.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ad := fun u => by ext s t; simp

theorem zdRep_eq_one {c : ℂ} (hc : star c * c = 1) : (zdRep m d).ρ (c • 1) = 1 ↔ c ^ d = 1 := by
  have h1 : tens m d (c • 1) = c ^ d • 1 := by
    have : (c • (1 : Mat (m + 2))) = of fun i j => c * (1 : Mat (m + 2)) i j := by ext; simp
    ext a b
    have h2 := congrFun (congrFun (map_one (tens m d)) a) b
    simp only [tens, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h2 ⊢
    rw [h2]
  have h2 : kr (c • 1) (cj (c • (1 : Mat (m + 2)))) = 1 := by
    refine act_inj fun X => ?_
    rw [act_kr, cj_transpose, ← kr_one, act_kr, transpose_one, one_mul, mul_one, star_smul, star_one, smul_mul_assoc, one_mul, smul_mul_smul_comm,
      mul_one, mul_comm c, hc, one_smul]
  change reindex (ix m d) (ix m d) (fromBlocks (kr (c • 1) (cj (c • 1))) 0 0 (tens m d (c • 1))) = 1 ↔ _
  rw [h1, h2]
  constructor
  · intro h
    have := congrFun (congrFun h (ix m d (Sum.inr fun _ => 0))) (ix m d (Sum.inr fun _ => 0))
    simpa using this
  · intro h; rw [h, one_smul, fromBlocks_one]; simp

/-- **`SU(N)/Z_d`**, `N = m + 2`, for `d` dividing `N`. -/
def Zd : GaugeGroup := (zdRep m d).group

variable {m d}

theorem Zd.isSimple : (Zd m d).IsSimple := (zdRep m d).isSimple
theorem Zd.isConnected : (Zd m d).IsConnected := (zdRep m d).isConnected
theorem Zd.isSUQuotient : IsSUQuotient (Zd m d) := (zdRep m d).isSUQuotient

/-- **`SU(N)/Z_d` satisfies the assumptions.** Nothing is assumed. -/
def Zd.fluxCover : YangMills.FluxCover (Zd m d) := quotientCover Zd.isSUQuotient

/-- The kernel of `SU(N) → SU(N)/Z_d`. -/
theorem Zd.kernel (u : (SU m).image) : (zdRep m d).proj u = 1 ↔ ∃ c : ℂ, c ^ d = 1 ∧ vl u = c • 1 := by
  have hn : ∀ c : ℂ, vl u = c • 1 → star c * c = 1 := fun c h => by
    have h1 := congrFun (congrFun (mem_G u).1 0) 0
    rw [h, star_smul, star_one, smul_mul_smul_comm, one_mul] at h1
    simpa using h1
  rw [Rep.proj_eq_one]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (zdRep m d).scalar_of_one (mem_G u).1 h
    exact ⟨c, (zdRep_eq_one m d (hn c hc)).1 (by rw [← hc]; exact h), hc⟩
  · rintro ⟨c, h, hc⟩
    rw [hc]; exact (zdRep_eq_one m d (hn c hc)).2 h

/-- **The kernel has `d` elements** when `d` divides `N`. -/
theorem Zd.card_kernel (hd : d ∣ m + 2) : Nat.card (zdRep m d).proj.ker = d := by
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  haveI : NeZero d := ⟨hd0⟩
  have hG : ∀ c : rootsOfUnity d ℂ, ((c.1 : ℂ) • (1 : Mat (m + 2))) ∈ G (Finset.univ : Finset (Fin (m + 2))) := fun c => by
    have h1 : (c.1 : ℂ) ^ d = 1 := (mem_rootsOfUnity' d c.1).1 c.2
    refine ⟨?_, ?_, fun j hj => absurd (Finset.mem_univ j) hj⟩
    · have : star (c.1 : ℂ) * (c.1 : ℂ) = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h1 hd0]; norm_num
      rw [star_smul, star_one, smul_mul_smul_comm, this, one_mul, one_smul]
    · obtain ⟨k, hk⟩ := hd
      rw [det_smul, det_one, mul_one, Fintype.card_fin, hk, pow_mul, h1, one_pow]
  let f : rootsOfUnity d ℂ → (zdRep m d).proj.ker := fun c => ⟨ofG (hG c), (Zd.kernel _).2 ⟨_, (mem_rootsOfUnity' d c.1).1 c.2, rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro c c' h
      have := congrFun (congrFun (congrArg (fun u => vl u.1) h) 0) 0
      have h2 : (c.1 : ℂ) * (1 : Mat (m + 2)) 0 0 = (c'.1 : ℂ) * (1 : Mat (m + 2)) 0 0 := this
      rw [one_apply_eq, mul_one, mul_one] at h2
      exact Subtype.ext (Units.ext h2)
    · rintro ⟨u, hu⟩
      obtain ⟨c, h1, h2⟩ := (Zd.kernel u).1 hu
      exact ⟨rootsOfUnity.mkOfPowEq c h1, Subtype.ext (val_inj h2.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Complex.card_rootsOfUnity]

end YangMills.FluxCover.SUn

#print axioms YangMills.FluxCover.SUn.Zd.fluxCover
#print axioms YangMills.FluxCover.SUn.Zd.isSimple
#print axioms YangMills.FluxCover.SUn.Zd.card_kernel
