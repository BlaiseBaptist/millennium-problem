import MassGap.LatticeGap

/-! # Lipschitz maps into a matrix group near `1`

`exists_local`: for every closed matrix group there are a radius `r` and a constant `C` such that a `K`-Lipschitz map from any
subset of a metric space into the ball of radius `r` about `1` extends to the whole space, with values in the group and
constant `C * K`. Proof: a neighbourhood of `1` in the group is the exponential of a neighbourhood of `0` in the Lie algebra
(`exp_near`, the closed subgroup theorem), and maps to a vector space extend. Nothing is assumed. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Filter Set NormedSpace
open scoped Topology NNReal

section Algebra
variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

/-- A closed group of invertible elements of an algebra, with its Lie algebra. -/
structure IsGroup (S : Set B) (L : Submodule ℝ B) : Prop where
  closed : IsClosed S
  mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  inv : ∀ a ∈ S, ∃ b ∈ S, b * a = 1
  lie : ∀ X, X ∈ L ↔ ∀ t : ℝ, exp (t • X) ∈ S

variable {S : Set B} {L : Submodule ℝ B}

theorem exists_proj (L : Submodule ℝ B) : ∃ P : B →L[ℝ] B, (∀ X, P X ∈ L) ∧ ∀ X ∈ L, P X = X := by
  obtain ⟨W, hW⟩ := L.exists_isCompl
  exact ⟨LinearMap.toContinuousLinearMap (L.subtype ∘ₗ Submodule.projectionOnto _ _ hW),
    fun X => (Submodule.projectionOnto _ _ hW X).2,
    fun X hX => congrArg Subtype.val (Submodule.projectionOnto_apply_left hW ⟨X, hX⟩)⟩

theorem IsGroup.one (h : IsGroup S L) : (1 : B) ∈ S := by
  have := (h.lie 0).1 L.zero_mem 0; simpa using this

theorem IsGroup.exp_mem (h : IsGroup S L) {X : B} (hX : X ∈ L) : exp X ∈ S := by simpa using (h.lie X).1 hX 1

theorem IsGroup.exp_int (h : IsGroup S L) {Y : B} (hY : exp Y ∈ S) (k : ℤ) : exp ((k : ℝ) • Y) ∈ S := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hn : ∀ n : ℕ, exp ((n : ℝ) • Y) ∈ S := fun n => by
    induction n with
    | zero => simpa using h.one
    | succ n ih =>
      have : exp (((n + 1 : ℕ) : ℝ) • Y) = exp ((n : ℝ) • Y) * exp Y := by
        rw [← exp_add_of_commute ((Commute.refl Y).smul_left _)]; push_cast; rw [add_smul, one_smul]
      rw [this]; exact h.mul _ ih _ hY
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hn n
  · obtain ⟨b, hb, h2⟩ := h.inv _ (hn n)
    have h1 : exp ((n : ℝ) • Y) * exp (-((n : ℝ) • Y)) = 1 := by
      rw [← exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel, exp_zero]
    have h3 := left_inv_eq_right_inv h2 h1
    rw [h3] at hb; push_cast; rwa [neg_smul]

/-- **A direction in which the group accumulates at `1` lies in the Lie algebra.** -/
theorem IsGroup.mem_of_seq (h : IsGroup S L) {Y : ℕ → B} (h0 : ∀ j, Y j ≠ 0) (hY : Tendsto Y atTop (𝓝 0)) (hG : ∀ j, exp (Y j) ∈ S)
    {Z : B} (hZ : Tendsto (fun j => (‖Y j‖⁻¹ : ℝ) • Y j) atTop (𝓝 Z)) : Z ∈ L := by
  haveI := FiniteDimensional.complete ℝ B
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  refine (h.lie Z).2 fun t => ?_
  have hpos : ∀ j, 0 < ‖Y j‖ := fun j => norm_pos_iff.2 (h0 j)
  have hlim : Tendsto (fun j => ((⌊t / ‖Y j‖⌋ : ℝ) * ‖Y j‖)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun j => ‖Y j‖) atTop (𝓝 0) := by simpa using hY.norm
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h1
    have h2 := Int.floor_le (t / ‖Y j‖); have h3 := Int.lt_floor_add_one (t / ‖Y j‖)
    rw [le_div_iff₀ (hpos j)] at h2; rw [div_lt_iff₀ (hpos j)] at h3
    rw [Real.dist_eq, abs_le]; constructor <;> nlinarith
  have h4 : Tendsto (fun j => exp ((⌊t / ‖Y j‖⌋ : ℝ) • Y j)) atTop (𝓝 (exp (t • Z))) := by
    refine ((exp_continuous (𝔸 := B)).tendsto _).comp ((hlim.smul hZ).congr fun j => ?_)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos j).ne', mul_one]
  exact h.closed.mem_of_tendsto h4 (Eventually.of_forall fun j => h.exp_int (hG j) _)

/-- The two factors of an element near `1`. -/
def two (P : B →L[ℝ] B) (X : B) : B := exp (P X) * exp (X - P X)

theorem two_deriv (P : B →L[ℝ] B) : HasStrictFDerivAt (two P) (ContinuousLinearEquiv.refl ℝ B : B →L[ℝ] B) 0 := by
  haveI := FiniteDimensional.complete ℝ B
  have h0 : ∀ T : B →L[ℝ] B, HasStrictFDerivAt (fun X : B => exp (T X)) T 0 := fun T => by
    have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)
    rw [← map_zero T] at h
    have h2 := h.comp (0 : B) T.hasStrictFDerivAt
    exact h2
  refine ((h0 P).mul' (h0 (ContinuousLinearMap.id ℝ B - P))).congr_fderiv ?_
  ext X
  simp

/-- **Near `1` the group is the exponential of the Lie algebra**, with a Lipschitz logarithm. -/
theorem IsGroup.exp_near (h : IsGroup S L) : ∃ (r : ℝ) (C : ℝ≥0) (lg : B → B), 0 < r ∧ LipschitzOnWith C lg (Metric.closedBall 1 r) ∧ lg 1 = 0 ∧
    ∀ u ∈ S, dist u 1 ≤ r → lg u ∈ L ∧ exp (lg u) = u := by
  haveI := FiniteDimensional.complete ℝ B
  obtain ⟨P, hP, hP'⟩ := exists_proj L
  have hd := two_deriv P
  let Ψ := hd.localInverse (two P) (ContinuousLinearEquiv.refl ℝ B) 0
  have h01 : two P 0 = 1 := by simp [two]
  have hΨ := hd.to_localInverse
  have hΨ1 : Ψ (two P 0) = 0 := hd.localInverse_apply_image
  have hinv : ∀ᶠ y in 𝓝 (two P 0), two P (Ψ y) = y := hd.eventually_right_inverse
  rw [h01] at hΨ hΨ1 hinv
  have hc : Tendsto Ψ (𝓝 1) (𝓝 0) := by have := hΨ.continuousAt.tendsto; rwa [show hd.localInverse (two P) _ 0 1 = 0 from hΨ1] at this
  have key : ∀ᶠ y in 𝓝 (1 : B), y ∈ S → Ψ y - P (Ψ y) = 0 := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨y, hy, hy'⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hinv)
    simp only [Classical.not_imp] at hy'
    let Y : ℕ → B := fun j => Ψ (y j) - P (Ψ (y j))
    have hY0 : ∀ j, Y j ≠ 0 := fun j => (hy' j).1.2
    have hY : Tendsto Y atTop (𝓝 0) := by
      have h1 := hc.comp hy
      have h2 := h1.sub ((P.continuous.tendsto _).comp h1)
      rw [map_zero, sub_zero] at h2; exact h2
    have hG : ∀ j, exp (Y j) ∈ S := fun j => by
      obtain ⟨⟨hu, -⟩, h2⟩ := hy' j
      obtain ⟨b, hb, h3⟩ := h.inv _ (h.exp_mem (hP (Ψ (y j))))
      have h4 : exp (Y j) = b * y j := by
        conv_rhs => rw [← h2, two, ← mul_assoc, h3, one_mul]
      rw [h4]; exact h.mul _ hb _ hu
    have hs : ∀ j, (‖Y j‖⁻¹ : ℝ) • Y j ∈ Metric.sphere (0 : B) 1 := fun j => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hY0 j))]
    haveI := FiniteDimensional.proper ℝ B
    obtain ⟨Z, hZ, φ, hφ, hlim⟩ := (isCompact_sphere (0 : B) 1).tendsto_subseq hs
    have h1 := h.mem_of_seq (fun j => hY0 (φ j)) (hY.comp hφ.tendsto_atTop) (fun j => hG (φ j)) hlim
    have h2 : ∀ j, P (Y j) = 0 := fun j => by simp only [Y]; rw [map_sub, hP' _ (hP _), sub_self]
    have h3 : P Z = 0 := tendsto_nhds_unique ((P.continuous.tendsto _).comp hlim) (by simp [comp_def, h2])
    rw [hP' Z h1] at h3
    rw [h3] at hZ; simp at hZ
  obtain ⟨C, s, hs, hL⟩ := hΨ.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hs (hinv.and key))
  refine ⟨r, C, Ψ, hr, hL.mono fun y hy => (hsub hy).1, hΨ1, fun u hu hu' => ?_⟩
  obtain ⟨-, h1, h2⟩ := hsub (show u ∈ Metric.closedBall 1 r from hu')
  have h3 := h2 hu
  have h4 := sub_eq_zero.1 h3
  refine ⟨h4 ▸ hP _, ?_⟩
  rw [two, h3, ← h4] at h1
  simpa using h1

/-- **Lipschitz maps near `1` extend.** -/
theorem IsGroup.extend (h : IsGroup S L) : ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ ∀ (X : Type) [PseudoMetricSpace X]
    (A : Set X) (f : X → B) (K : ℝ≥0), LipschitzOnWith K f A → (∀ x ∈ A, f x ∈ S ∧ dist (f x) 1 ≤ r) →
      ∃ F : X → B, LipschitzWith (C * K) F ∧ (∀ x, F x ∈ S) ∧ ∀ x ∈ A, F x = f x := by
  haveI := FiniteDimensional.complete ℝ B
  obtain ⟨r₁, C₁, lg, hr₁, hlg, hlg1, hG⟩ := h.exp_near
  obtain ⟨P, hP, hP'⟩ := exists_proj L
  obtain ⟨C₂, s, hs, hE⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).exists_lipschitzOnWith
  let ι := Fin (Module.finrank ℝ B)
  let e : B ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  let j : (ι → ℝ) →L[ℝ] B := P ∘L (e.symm : (ι → ℝ) →L[ℝ] B)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (j.continuous.continuousAt.preimage_mem_nhds
    (show s ∈ 𝓝 (j 0) by rwa [map_zero]))
  let cl : (ι → ℝ) → (ι → ℝ) := fun v i => max (-ρ) (min ρ (v i))
  have hcl : LipschitzWith 1 cl := LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist v w i)
    have h1 := ((LipschitzWith.id.const_min ρ).const_max (-ρ)).dist_le_mul (v i) (w i)
    simpa using h1
  have hclb : ∀ v, cl v ∈ Metric.closedBall (0 : ι → ℝ) ρ := fun v => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ.le]
    exact fun i => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl' : ∀ v, ‖v‖ ≤ ρ → cl v = v := fun v hv => by
    funext i
    have := abs_le.1 ((norm_le_pi_norm v i).trans hv)
    simp only [cl]; rw [min_eq_right this.2, max_eq_right this.1]
  let Ce : ℝ≥0 := ‖(e : B →L[ℝ] (ι → ℝ))‖₊
  let Cj : ℝ≥0 := ‖j‖₊
  have hCe : LipschitzWith Ce e := (e : B →L[ℝ] (ι → ℝ)).lipschitz
  obtain ⟨r₂, hr₂, hr₂', hr₂''⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ∀ u, dist u 1 ≤ r₂ → ‖e (lg u)‖ ≤ ρ := by
    refine ⟨min r₁ (ρ / (Ce * C₁ + 1)), lt_min hr₁ (by positivity), min_le_left _ _, fun u hu => ?_⟩
    have h1 := hCe.dist_le_mul (lg u) (lg 1)
    have h2 := hlg.dist_le_mul u (hu.trans (min_le_left _ _)) 1 (Metric.mem_closedBall_self hr₁.le)
    have h3 := (le_div_iff₀ (by positivity)).1 (hu.trans (min_le_right _ _))
    have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 Ce.2)
    rw [hlg1, map_zero, dist_zero_right] at h5
    refine h5.trans ?_
    have h4 : (0 : ℝ) ≤ dist u 1 := dist_nonneg
    change (Ce : ℝ) * (C₁ * dist u 1) ≤ ρ
    nlinarith
  refine ⟨r₂, C₂ * (Cj * (Ce * C₁)), hr₂, fun X _ A f K hf hA => ?_⟩
  have h1 : LipschitzOnWith (Ce * (C₁ * K)) (fun x => e (lg (f x))) A :=
    hCe.comp_lipschitzOnWith (hlg.comp hf fun x hx => (hA x hx).2.trans hr₂')
  obtain ⟨G, hG1, hG2⟩ := h1.extend_pi
  refine ⟨fun x => exp (j (cl (G x))), ?_, fun x => h.exp_mem (hP _), fun x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have a1 := hE.dist_le_mul _ (hsub (hclb (G x))) _ (hsub (hclb (G y)))
    have a2 := j.lipschitz.dist_le_mul (cl (G x)) (cl (G y))
    have a3 := hcl.dist_le_mul (G x) (G y)
    have a4 := hG1.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at a3
    calc _ ≤ (C₂ : ℝ) * (Cj * ((Ce * (C₁ * K) : ℝ≥0) * dist x y)) :=
          a1.trans (mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left (a3.trans a4) Cj.2)) C₂.2)
      _ = _ := by push_cast; ring
  · obtain ⟨u1, u2⟩ := hA x hx
    obtain ⟨u3, u4⟩ := hG _ u1 (u2.trans hr₂')
    have e1 : G x = e (lg (f x)) := (hG2 hx).symm
    show exp (P (e.symm (cl (G x)))) = f x
    rw [e1, hcl' _ (hr₂'' _ u2), e.symm_apply_apply, hP' _ u3, u4]

end Algebra

/-! ## Matrix groups -/

/-- Maps that extend with a uniform constant when they stay near `1`. -/
def LocalExt (G : Type) [PseudoMetricSpace G] [One G] : Prop := ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ ∀ (X : Type) [PseudoMetricSpace X]
  (A : Set X) (f : X → G) (K : ℝ≥0), LipschitzOnWith K f A → (∀ x ∈ A, dist (f x) 1 ≤ r) →
    ∃ F : X → G, LipschitzWith (C * K) F ∧ ∀ x ∈ A, F x = f x

open scoped Matrix.Norms.Frobenius

/-- The Frobenius distance on a matrix group. Its topology is the usual one by `rfl`, but not for instance search, so this
is not an instance. -/
@[reducible] def imageMetric (g : GaugeGroup) : MetricSpace g.image := inferInstance

theorem dist_image {g : GaugeGroup} (u v : g.image) : dist u v = ‖(u.1.val - v.1.val : Matrix _ _ ℂ)‖ :=
  dist_eq_norm (u.1.val : Matrix _ _ ℂ) v.1.val

/-- **Lipschitz maps near `1` extend**, for every closed matrix group. -/
theorem exists_local (g : GaugeGroup) : LocalExt g.image := by
  have h : IsGroup (range fun u : g.image => (u.1.val : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) g.lieAlgebra :=
    { closed := by
        haveI := compactSpace_image g
        have hc : Continuous fun u : g.image => (u.1.val : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
          continuous_subtype_val.comp continuous_subtype_val
        have h1 := (isCompact_range hc).isClosed
        exact h1
      mul := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
      inv := by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, ⟨a⁻¹, rfl⟩, congrArg (fun u : g.image => u.1.val) (inv_mul_cancel a)⟩
      lie := g.generates }
  obtain ⟨r, C, hr, hE⟩ := h.extend
  refine ⟨r, C, hr, fun X _ A f K hf hA => ?_⟩
  obtain ⟨F, F1, F2, F3⟩ := hE X A (fun x => (f x).1.val) K (LipschitzOnWith.of_dist_le_mul fun x hx y hy => hf.dist_le_mul x hx y hy)
    fun x hx => ⟨⟨f x, rfl⟩, hA x hx⟩
  choose F' hF' using F2
  refine ⟨F', LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => Subtype.ext (Subtype.ext ((hF' x).trans (F3 x hx)))⟩
  have := F1.dist_le_mul x y
  rw [← hF' x, ← hF' y] at this; exact this

end YangMills.FluxCover

#print axioms YangMills.FluxCover.exists_local
