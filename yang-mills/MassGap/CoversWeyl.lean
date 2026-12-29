import MassGap.CoversFinite
import MassGap.FluxCoverSmooth

/-! # Weyl's theorem: a connected covering group of a compact simple matrix group has a finite kernel

`finite_ker_of_isSimple`: let `g` be a gauge group with `g.IsSimple`, and `p : E → g.image` a surjective homomorphism of topological groups
that is a covering map, with `E` connected. Then the kernel of `p` is finite. Nothing is assumed beyond the statement.

Proof. By `finite_ker` it is enough that every continuous homomorphism `F : E → ℝ` is zero. The exponential map `L → g` lifts to
`e : L → E` with `e 0 = 1`, because `L` is simply connected. Two lifts that agree at one point are equal. This gives, for `ℓ = F ∘ e`:

* `ℓ (t • X) = t * ℓ X`, because `t ↦ e (t • X)` is a homomorphism (`lin_smul`);
* `ℓ (u X u⁻¹) = ℓ X` for `u` in the group (`lin_conj`);
* `ℓ (X + Y) = ℓ X + ℓ Y`, from the logarithm of `exp (t X) exp (t Y)` for small `t` (`lin_add`);
* `ℓ (Y X - X Y) = 0`, by differentiation of the second property (`lin_bracket`).

So the zeros of `ℓ` are an ideal that contains all brackets. The Lie algebra is simple and not abelian, so `ℓ = 0`. Then `F = 0` near `1`, and `F = 0`
because `E` is connected. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Covers
open Function Set Filter NormedSpace FluxCover
open scoped Topology NNReal
open Topology (IsInducing)

section Algebra
variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {S : Set B} {L : Submodule ℝ B}

/-! ## Derivatives in the algebra -/

theorem hasDerivAt_exp_line (X : B) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  haveI := FiniteDimensional.complete ℝ B
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t • X) X 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h2 : HasFDerivAt (exp : B → B) (1 : B →L[ℝ] B) ((0 : ℝ) • X) := by rw [zero_smul]; exact h
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- The logarithm of `exp (t X) exp (t Y)`. -/
theorem exists_log (h : IsGroup S L) {X Y : B} (hX : X ∈ L) (hY : Y ∈ L) : ∃ (δ : ℝ) (M : ℝ → B), 0 < δ ∧ ContinuousOn M (Icc (-δ) δ) ∧ M 0 = 0 ∧
    (∀ t ∈ Icc (-δ) δ, M t ∈ L ∧ exp (M t) = exp (t • X) * exp (t • Y)) ∧ HasDerivAt M (X + Y) 0 := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  obtain ⟨r, C, lg, hr, hlg, hlg1, hG⟩ := h.exp_near
  let v : ℝ → B := fun t => exp (t • X) * exp (t • Y)
  have hvc : Continuous v := by
    have := exp_continuous (𝔸 := B)
    fun_prop
  have hv0 : v 0 = 1 := by simp [v]
  have hv : HasDerivAt v (X + Y) 0 := by
    refine ((hasDerivAt_exp_line X).mul (hasDerivAt_exp_line Y)).congr_deriv ?_
    simp
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hvc.continuousAt.preimage_mem_nhds (show Metric.closedBall 1 r ∈ 𝓝 (v 0) by rw [hv0]; exact Metric.closedBall_mem_nhds _ hr))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  have hS : ∀ t, v t ∈ S := fun t => h.mul _ (h.exp_mem (L.smul_mem t hX)) _ (h.exp_mem (L.smul_mem t hY))
  have hM0 : lg (v 0) = 0 := by rw [hv0, hlg1]
  have hMc : ContinuousOn (fun t => lg (v t)) (Icc (-δ) δ) := hlg.continuousOn.comp hvc.continuousOn fun t ht => hsub ht
  have hnear : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hδ
  refine ⟨δ, fun t => lg (v t), hδ, hMc, hM0, fun t ht => hG _ (hS t) (hsub ht), ?_⟩
  have hMt : Tendsto (fun t => lg (v t)) (𝓝 0) (𝓝 0) := by
    have := (hMc.continuousAt hnear).tendsto; rwa [hM0] at this
  have h1 : (fun Z : B => exp Z - 1 - Z) =o[𝓝 0] fun Z => Z := by
    have := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).hasFDerivAt.isLittleO
    simpa using this
  have h2 := h1.comp_tendsto hMt
  have h3 : (fun t => lg (v t)) =O[𝓝 0] fun t : ℝ => t := by
    have h4 : (fun t => lg (v t)) =O[𝓝 0] fun t => v t - v 0 := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.mono hnear fun t ht => ?_)
      have := hlg.dist_le_mul _ (hsub ht) 1 (Metric.mem_closedBall_self hr.le)
      rwa [hlg1, dist_zero_right, dist_eq_norm, ← hv0] at this
    refine h4.trans ?_
    simpa using hv.isBigO_sub
  have h5 := h2.trans_isBigO h3
  rw [hasDerivAt_iff_isLittleO] at hv ⊢
  have h6 : (fun t : ℝ => v t - v 0 - (t - 0) • (X + Y)) =o[𝓝 0] fun t : ℝ => t := by simpa using hv
  have h7 := h6.sub h5
  have h8 : (fun t : ℝ => lg (v t) - lg (v 0) - (t - 0) • (X + Y)) =o[𝓝 0] fun t : ℝ => t := by
    refine h7.congr' (Eventually.mono hnear fun t ht => ?_) (Eventually.of_forall fun _ => rfl)
    have h9 := (hG _ (hS t) (hsub ht)).2
    simp only [comp_apply]
    rw [h9, hM0, hv0]; abel
  simpa using h8

/-! ## The lift of the exponential map -/

variable {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : E →* G} {j : G →* B}

/-- A lift of the exponential map to the covering group. -/
structure ExpLift (p : E →* G) (j : G →* B) (L : Submodule ℝ B) where
  e : L → E
  continuous : Continuous e
  zero : e 0 = 1
  exp : ∀ X : L, j (p (e X)) = NormedSpace.exp (X : B)

theorem exists_expLift (h : IsGroup S L) (hj : IsInducing j) (hj' : Injective j) (hr : range j = S) (hp : IsCoveringMap p) :
    Nonempty (ExpLift p j L) := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have h1 : ∀ X : L, ∃ u, j u = exp (X : B) := fun X => by have := h.exp_mem X.2; rwa [← hr] at this
  choose f hf using h1
  have hfc : Continuous f := hj.continuous_iff.2 (by
    have : j ∘ f = fun X : L => exp (X : B) := funext hf
    rw [this]; exact (exp_continuous (𝔸 := B)).comp continuous_subtype_val)
  have hf0 : f 0 = 1 := hj' (by rw [hf, map_one]; simp)
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hfc⟩ (0 : L) (1 : E) (by rw [map_one]; exact hf0.symm)
  exact ⟨⟨F, F.continuous, h0, fun X => by rw [← hf]; exact congrArg j (congrFun hF X)⟩⟩

variable (κ : ExpLift p j L) (F : E → ℝ)

/-- A homomorphism to `ℝ` on the Lie algebra. -/
def lin (X : L) : ℝ := F (κ.e X)

variable {F} (hp : IsCoveringMap p) (hj' : Injective j) (hF : Continuous F) (hm : ∀ x y, F (x * y) = F x + F y)
include hm

theorem F_one : F 1 = 0 := by have := hm 1 1; rw [mul_one] at this; linarith

theorem F_inv (x : E) : F x⁻¹ = -F x := by have := hm x⁻¹ x; rw [inv_mul_cancel, F_one hm] at this; linarith

include hp hj' hF

theorem lin_smul (t : ℝ) (X : L) : lin κ F (t • X) = t * lin κ F X := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hκ := κ.continuous
  have h1 : (fun q : ℝ × ℝ => κ.e ((q.1 + q.2) • X)) = fun q => κ.e (q.1 • X) * κ.e (q.2 • X) :=
    hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun q => hj' (by
      simp only [comp_apply]
      rw [map_mul, map_mul, κ.exp, κ.exp, κ.exp, ← exp_add_of_commute]
      · push_cast; rw [add_smul]
      · exact ((Commute.refl (X : B)).smul_left _).smul_right _)) (0, 0) (by simp [κ.zero])
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => lin κ F (t • X)) fun s t => by
    show F _ = F _ + F _
    rw [← hm]; exact congrArg F (congrFun h1 (s, t))
  have h2 := map_real_smul f (show Continuous fun t : ℝ => F (κ.e (t • X)) by fun_prop) t 1
  simpa [f] using h2

theorem lin_conj (hs : Surjective p) (u : G) (X Y : L) (h : (Y : B) = j u * X * j u⁻¹) : lin κ F Y = lin κ F X := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hκ := κ.continuous
  obtain ⟨x, rfl⟩ := hs u
  let U : Bˣ := ⟨j (p x), j (p x)⁻¹, by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  have h1 : (fun t : ℝ => κ.e (t • Y)) = fun t => x * κ.e (t • X) * x⁻¹ :=
    hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => hj' (by
      simp only [comp_apply]
      rw [map_mul, map_mul, map_mul, map_mul, κ.exp, κ.exp, map_inv]
      have h2 := exp_units_conj U (((t • X : L) : B))
      have h3 : ((t • Y : L) : B) = U * ((t • X : L) : B) * (U⁻¹ : Bˣ) := by
        push_cast; rw [h, mul_smul_comm, smul_mul_assoc]; rfl
      rw [h3, h2]; rfl)) 0 (by simp [κ.zero])
  have h2 := congrFun h1 1
  simp only [one_smul] at h2
  show F _ = F _
  rw [h2, hm, hm, F_inv hm]; ring

theorem lin_add (h : IsGroup S L) (X Y : L) : lin κ F (X + Y) = lin κ F X + lin κ F Y := by
  haveI := FiniteDimensional.complete ℝ B
  have hκ := κ.continuous
  obtain ⟨δ, M, hδ, hMc, hM0, hM, hMd⟩ := exists_log h X.2 Y.2
  let N : Icc (-δ) δ → L := fun t => ⟨M t, (hM t t.2).1⟩
  have hNc : Continuous N := (continuousOn_iff_continuous_restrict.1 hMc).subtype_mk _
  haveI : PreconnectedSpace (Icc (-δ) δ) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have h1 : (fun t => κ.e (N t)) = fun t : Icc (-δ) δ => κ.e ((t : ℝ) • X) * κ.e ((t : ℝ) • Y) :=
    hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => hj' (by
      simp only [comp_apply]
      rw [map_mul, map_mul, κ.exp, κ.exp, κ.exp]; exact (hM t t.2).2)) ⟨0, h0⟩ (by
        have : N ⟨0, h0⟩ = 0 := Subtype.ext hM0
        simp [this, κ.zero])
  have h2 : ∀ t : Icc (-δ) δ, (t : ℝ) ≠ 0 → lin κ F ((t : ℝ)⁻¹ • N t) = lin κ F X + lin κ F Y := fun t ht => by
    have h3 : lin κ F (N t) = lin κ F ((t : ℝ) • X) + lin κ F ((t : ℝ) • Y) := by
      show F _ = F _ + F _
      rw [← hm]; exact congrArg F (congrFun h1 t)
    rw [lin_smul κ hp hj' hF hm, h3, lin_smul κ hp hj' hF hm, lin_smul κ hp hj' hF hm]
    field_simp
  -- the limit `t → 0`
  let a : ℕ → ℝ := fun n => δ / (n + 1)
  have ha0 : ∀ n, a n ≠ 0 := fun n => by positivity
  have ha : ∀ n, a n ∈ Icc (-δ) δ := fun n => by
    have h4 : 0 < a n := by positivity
    refine ⟨by linarith, div_le_self hδ.le ?_⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hat : Tendsto a atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa [a, div_eq_mul_inv] using this, Eventually.of_forall ha0⟩
  have h5 : Tendsto (fun n => (a n)⁻¹ • N ⟨a n, ha n⟩) atTop (𝓝 (X + Y)) := by
    refine tendsto_subtype_rng.2 ?_
    have h6 := (hasDerivAt_iff_tendsto_slope.1 hMd).comp hat
    refine h6.congr fun n => ?_
    simp [slope_def_module, hM0, N]
  have h7 : Tendsto (fun n => lin κ F ((a n)⁻¹ • N ⟨a n, ha n⟩)) atTop (𝓝 (lin κ F (X + Y))) :=
    ((hF.comp hκ).tendsto _).comp h5
  refine tendsto_nhds_unique h7 ?_
  simp only [h2 ⟨a _, ha _⟩ (ha0 _)]
  exact tendsto_const_nhds

theorem lin_bracket (h : IsGroup S L) (hr : range j = S) (hs : Surjective p) (Y X : L) :
    ∃ Z : L, (Z : B) = Y * X - X * Y ∧ lin κ F Z = 0 := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hκ := κ.continuous
  let c : ℝ → B := fun t => exp (t • (Y : B)) * X * exp (t • (-(Y : B)))
  have hc0 : c 0 = X := by simp [c]
  have hd : HasDerivAt c (Y * X - X * Y) 0 := by
    refine (((hasDerivAt_exp_line (Y : B)).mul_const (X : B)).mul (hasDerivAt_exp_line (-(Y : B)))).congr_deriv ?_
    simp [sub_eq_add_neg]
  have hu : ∀ t : ℝ, j (p (κ.e (t • Y))) = exp (t • (Y : B)) := fun t => by rw [κ.exp]; rfl
  have hu' : ∀ t : ℝ, j (p (κ.e (t • Y)))⁻¹ = exp (t • (-(Y : B))) := fun t => by
    have h1 : j (p (κ.e (t • Y)))⁻¹ * exp (t • (Y : B)) = 1 := by rw [← hu, ← map_mul, inv_mul_cancel, map_one]
    have h2 : exp (t • (Y : B)) * exp (t • (-(Y : B))) = 1 := by
      rw [← exp_add_of_commute, ← smul_add, add_neg_cancel, smul_zero, exp_zero]
      exact ((Commute.refl (Y : B)).neg_right.smul_left _).smul_right _
    exact left_inv_eq_right_inv h1 h2
  have hcL : ∀ t, c t ∈ L := fun t => (h.lie _).2 fun s => by
    let u := p (κ.e (t • Y))
    let U : Bˣ := ⟨j u, j u⁻¹, by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
    have h3 : s • c t = U * (s • (X : B)) * (U⁻¹ : Bˣ) := by
      show s • (exp (t • (Y : B)) * X * exp (t • (-(Y : B)))) = j u * (s • (X : B)) * j u⁻¹
      rw [hu, hu', mul_smul_comm, smul_mul_assoc]
    rw [h3, exp_units_conj]
    have hU : ∀ w : G, j w ∈ S := fun w => hr ▸ mem_range_self w
    exact h.mul _ (h.mul _ (hU u) _ ((h.lie _).1 X.2 s)) _ (hU u⁻¹)
  have hl : ∀ t, lin κ F ⟨c t, hcL t⟩ = lin κ F X := fun t =>
    lin_conj κ hp hj' hF hm hs (p (κ.e (t • Y))) X _ (by rw [hu, hu'])
  let q : ℝ → L := fun t => t⁻¹ • (⟨c t, hcL t⟩ - X)
  have hq : ∀ t, lin κ F (q t) = 0 := fun t => by
    have h4 := lin_add κ hp hj' hF hm h (⟨c t, hcL t⟩ - X) X
    rw [sub_add_cancel, hl] at h4
    rw [lin_smul κ hp hj' hF hm]
    rw [show lin κ F (⟨c t, hcL t⟩ - X) = 0 by linarith, mul_zero]
  have h5 : Tendsto (fun t => (q t : B)) (𝓝[≠] 0) (𝓝 (Y * X - X * Y)) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun t => ?_
    simp [slope_def_module, hc0, q]
  have hZ : (Y * X - X * Y : B) ∈ L := L.closed_of_finiteDimensional.mem_of_tendsto h5 (Eventually.of_forall fun t => (q t).2)
  refine ⟨⟨_, hZ⟩, rfl, ?_⟩
  have h6 : Tendsto q (𝓝[≠] 0) (𝓝 ⟨_, hZ⟩) := tendsto_subtype_rng.2 h5
  have h7 : Tendsto (fun t => lin κ F (q t)) (𝓝[≠] 0) (𝓝 (lin κ F ⟨_, hZ⟩)) := ((hF.comp hκ).tendsto _).comp h6
  simp only [hq] at h7
  exact tendsto_nhds_unique h7 tendsto_const_nhds

/-! ## No real character -/

omit κ in
/-- **A connected covering group of a matrix group with simple Lie algebra has no real character.** -/
theorem character_eq_zero [ConnectedSpace E] (h : IsGroup S L) (hj : IsInducing j) (hr : range j = S) (hs : Surjective p)
    (hna : ∃ X ∈ L, ∃ Y ∈ L, X * Y - Y * X ≠ 0)
    (hsimple : ∀ I : Submodule ℝ B, I ≤ L → (∀ X ∈ L, ∀ Y ∈ I, X * Y - Y * X ∈ I) → I = ⊥ ∨ I = L) (x : E) : F x = 0 := by
  haveI := FiniteDimensional.complete ℝ B
  obtain ⟨κ⟩ := exists_expLift h hj hj' hr hp
  let ℓ : L →ₗ[ℝ] ℝ :=
    { toFun := lin κ F
      map_add' := lin_add κ hp hj' hF hm h
      map_smul' := lin_smul κ hp hj' hF hm }
  let I : Submodule ℝ B := (LinearMap.ker ℓ).map L.subtype
  have hI : ∀ Z : L, lin κ F Z = 0 → (Z : B) ∈ I := fun Z hZ => ⟨Z, hZ, rfl⟩
  have hIL : I = L := by
    rcases hsimple I (Submodule.map_subtype_le _ _) (fun X hX Y hY => by
      obtain ⟨Y, -, rfl⟩ := hY
      obtain ⟨Z, hZ, hZ'⟩ := lin_bracket κ hp hj' hF hm h hr hs ⟨X, hX⟩ Y
      have := hI Z hZ'; rwa [hZ] at this) with h1 | h1
    · obtain ⟨X, hX, Y, hY, hne⟩ := hna
      obtain ⟨Z, hZ, hZ'⟩ := lin_bracket κ hp hj' hF hm h hr hs ⟨X, hX⟩ ⟨Y, hY⟩
      have h2 := hI Z hZ'
      rw [h1, hZ] at h2
      exact absurd ((Submodule.mem_bot ℝ).1 h2) hne
    · exact h1
  have hl : ∀ Z : L, F (κ.e Z) = 0 := fun Z => by
    have h2 : (Z : B) ∈ I := hIL.symm.le Z.2
    obtain ⟨Z', h3, h4⟩ := h2
    have : Z' = Z := Subtype.ext h4
    rw [← this]; exact h3
  -- `F` is zero near `1`
  obtain ⟨r, C, lg, hr0, hlg, hlg1, hG⟩ := h.exp_near
  have hjp : Continuous fun y : E => j (p y) := hj.continuous.comp hp.continuous
  let D : Set E := {y | dist (j (p y)) 1 ≤ r}
  have hD : D ∈ 𝓝 (1 : E) := by
    have h1 : Metric.closedBall (1 : B) r ∈ 𝓝 (j (p 1)) := by rw [map_one, map_one]; exact Metric.closedBall_mem_nhds _ hr0
    exact hjp.continuousAt.preimage_mem_nhds h1
  have hS : ∀ y, j (p y) ∈ S := fun y => hr ▸ mem_range_self _
  obtain ⟨P, hP, hP'⟩ := exists_proj L
  let z : E → L := fun y => ⟨P (lg (j (p y))), hP _⟩
  have hz : Tendsto z (𝓝 1) (𝓝 0) := by
    refine tendsto_subtype_rng.2 ?_
    have h1 : ContinuousAt (fun y => lg (j (p y))) (1 : E) :=
      (hlg.continuousOn.comp hjp.continuousOn fun y hy => hy).continuousAt hD
    have h2 := (P.continuous.tendsto _).comp h1.tendsto
    rw [map_one, map_one, hlg1, map_zero] at h2; exact h2
  have h3 : Tendsto (fun y => (κ.e (z y))⁻¹ * y) (𝓝 1) (𝓝 1) := by
    have h4 := ((κ.continuous.tendsto 0).comp hz).inv.mul (tendsto_id (α := E) (x := 𝓝 1))
    rw [κ.zero, inv_one, one_mul] at h4; exact h4
  have h5 : ∀ᶠ y in 𝓝 (1 : E), F y = 0 := by
    filter_upwards [h3.eventually (ker_near hp), hD] with y hy hyD
    obtain ⟨h6, h7⟩ := hG _ (hS y) hyD
    have h8 : p (κ.e (z y)) = p y := hj' (by
      rw [κ.exp]; show NormedSpace.exp (P (lg (j (p y)))) = _
      rw [hP' _ h6, h7])
    rw [← inv_mul_eq_one.1 (hy (by rw [map_mul, map_inv, h8, inv_mul_cancel]))]
    exact hl _
  let K : Subgroup E :=
    { carrier := {y | F y = 0}
      mul_mem' := fun {a b} ha hb => by show F (a * b) = 0; rw [hm, (ha : F a = 0), (hb : F b = 0), add_zero]
      one_mem' := F_one hm
      inv_mem' := fun {a} ha => by show F a⁻¹ = 0; rw [F_inv hm, (ha : F a = 0), neg_zero] }
  have hKo : IsOpen (K : Set E) := K.isOpen_of_mem_nhds (g := 1) h5
  have hKc : IsClosed (K : Set E) := isClosed_singleton.preimage hF
  have hKu : (K : Set E) = univ := IsClopen.eq_univ ⟨hKc, hKo⟩ ⟨1, K.one_mem⟩
  exact (hKu ▸ mem_univ x : x ∈ (K : Set E))

end Algebra

/-! ## Gauge groups -/

open scoped Matrix.Norms.Frobenius in
/-- **Weyl's theorem.** Let the Lie algebra of `g` be simple. A connected covering group of `g.image` has a finite kernel. -/
theorem finite_ker_of_isSimple {g : GaugeGroup} (hg : g.IsSimple) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [ConnectedSpace E] {p : E →* g.image} (hp : IsCoveringMap p) (hs : Surjective p) : Finite p.ker := by
  haveI := compactSpace_image g
  let j : g.image →* Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := (Submonoid.subtype _).comp g.image.subtype
  have hj : IsInducing j := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hj' : Injective j := Subtype.val_injective.comp Subtype.val_injective
  exact finite_ker hp hs fun F hF hm x =>
    character_eq_zero (S := range fun u : g.image => (u.1.val : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) (L := g.lieAlgebra) hp hj' hF hm
      (isGroup_image g) hj rfl hs hg.1 hg.2 x

end YangMills.Covers

#print axioms YangMills.Covers.character_eq_zero
#print axioms YangMills.Covers.finite_ker_of_isSimple
