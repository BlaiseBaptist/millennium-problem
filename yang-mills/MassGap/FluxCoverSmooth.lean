import MassGap.FluxCoverGroup

/-! # From continuous to Lipschitz extensions

`cubeExt_of_sphere`: if every continuous map from the spheres `S⁰`, `S¹`, `S²` to a closed matrix group extends to the ball, then every
Lipschitz map from the boundary of a cube of dimension at most 3 has a Lipschitz extension (`CubeExt`). So `FluxCover` needs the textbook
statement only (`TextbookCover`).

`smooth`: a continuous map with Lipschitz values on a closed set is changed into a Lipschitz map, without a change on this set. The space is
covered by small balls about the points of a grid. The grid has `5 ^ k` colours, and balls of one colour are far apart, so one can treat
one colour after the other. Each step is a Lipschitz extension near one group element, with control of the distance (`extend_near`). The number
of steps does not depend on the size of the balls, so the error stays small. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Filter Set NormedSpace
open scoped Topology NNReal

/-! ## Extension near `1` with control of the distance -/

/-- As `LocalExt`; the extension stays as near to `1` as the map, up to the constant. -/
def NearExt (G : Type) [PseudoMetricSpace G] [One G] : Prop := ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ 1 ≤ C ∧ ∀ (X : Type) [PseudoMetricSpace X]
  (A : Set X) (f : X → G) (K : ℝ≥0) (s : ℝ), 0 ≤ s → s ≤ r → LipschitzOnWith K f A → (∀ x ∈ A, dist (f x) 1 ≤ s) →
    ∃ F : X → G, LipschitzWith (C * K) F ∧ (∀ x ∈ A, F x = f x) ∧ ∀ x, dist (F x) 1 ≤ C * s

section Algebra
variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {S : Set B} {L : Submodule ℝ B}

theorem IsGroup.extend_near (h : IsGroup S L) : ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ ∀ (X : Type) [PseudoMetricSpace X]
    (A : Set X) (f : X → B) (K : ℝ≥0) (s : ℝ), 0 ≤ s → s ≤ r → LipschitzOnWith K f A → (∀ x ∈ A, f x ∈ S ∧ dist (f x) 1 ≤ s) →
      ∃ F : X → B, LipschitzWith (C * K) F ∧ (∀ x, F x ∈ S) ∧ (∀ x ∈ A, F x = f x) ∧ ∀ x, dist (F x) 1 ≤ C * s := by
  haveI := FiniteDimensional.complete ℝ B
  obtain ⟨r₁, C₁, lg, hr₁, hlg, hlg1, hG⟩ := h.exp_near
  obtain ⟨P, hP, hP'⟩ := exists_proj L
  obtain ⟨C₂, s₀, hs₀, hE⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).exists_lipschitzOnWith
  let ι := Fin (Module.finrank ℝ B)
  let e : B ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  let j : (ι → ℝ) →L[ℝ] B := P ∘L (e.symm : (ι → ℝ) →L[ℝ] B)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (j.continuous.continuousAt.preimage_mem_nhds
    (show s₀ ∈ 𝓝 (j 0) by rwa [map_zero]))
  let Ce : ℝ≥0 := ‖(e : B →L[ℝ] (ι → ℝ))‖₊
  let Cj : ℝ≥0 := ‖j‖₊
  have hCe : LipschitzWith Ce e := (e : B →L[ℝ] (ι → ℝ)).lipschitz
  refine ⟨min r₁ (ρ / (Ce * C₁ + 1)), C₂ * (Cj * (Ce * C₁)), lt_min hr₁ (by positivity), fun X _ A f K s hs hsr hf hA => ?_⟩
  -- the size of the clamp
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Ce * (C₁ * s) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσρ : σ ≤ ρ := by
    have h3 := (le_div_iff₀ (by positivity)).1 (hsr.trans (min_le_right _ _))
    rw [hσ]; nlinarith
  have hsr₁ : s ≤ r₁ := hsr.trans (min_le_left _ _)
  let cl : (ι → ℝ) → (ι → ℝ) := fun v i => max (-σ) (min σ (v i))
  have hcl : LipschitzWith 1 cl := LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist v w i)
    have h1 := ((LipschitzWith.id.const_min σ).const_max (-σ)).dist_le_mul (v i) (w i)
    simpa using h1
  have hclb' : ∀ v, ‖cl v‖ ≤ σ := fun v => by
    rw [pi_norm_le_iff_of_nonneg hσ0]
    exact fun i => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclb : ∀ v, cl v ∈ Metric.closedBall (0 : ι → ℝ) ρ := fun v => by
    rw [mem_closedBall_zero_iff]; exact (hclb' v).trans hσρ
  have hcl' : ∀ v, ‖v‖ ≤ σ → cl v = v := fun v hv => by
    funext i
    have := abs_le.1 ((norm_le_pi_norm v i).trans hv)
    simp only [cl]; rw [min_eq_right this.2, max_eq_right this.1]
  have hlgs : ∀ u, dist u 1 ≤ s → ‖e (lg u)‖ ≤ σ := fun u hu => by
    have h1 := hCe.dist_le_mul (lg u) (lg 1)
    have h2 := hlg.dist_le_mul u (hu.trans hsr₁) 1 (Metric.mem_closedBall_self hr₁.le)
    rw [hlg1, map_zero, dist_zero_right] at h1
    rw [hlg1] at h2
    rw [hσ]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hu C₁.2)) Ce.2)
  have h1 : LipschitzOnWith (Ce * (C₁ * K)) (fun x => e (lg (f x))) A :=
    hCe.comp_lipschitzOnWith (hlg.comp hf fun x hx => (hA x hx).2.trans hsr₁)
  obtain ⟨G, hG1, hG2⟩ := h1.extend_pi
  refine ⟨fun x => exp (j (cl (G x))), ?_, fun x => h.exp_mem (hP _), fun x hx => ?_, fun x => ?_⟩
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
    obtain ⟨u3, u4⟩ := hG _ u1 (u2.trans hsr₁)
    have e1 : G x = e (lg (f x)) := (hG2 hx).symm
    show exp (P (e.symm (cl (G x)))) = f x
    rw [e1, hcl' _ (hlgs _ u2), e.symm_apply_apply, hP' _ u3, u4]
  · have a1 := hE.dist_le_mul _ (hsub (hclb (G x))) _ (hsub (Metric.mem_closedBall_self hρ.le))
    have a2 := j.lipschitz.dist_le_mul (cl (G x)) 0
    rw [map_zero, exp_zero] at a1
    rw [map_zero, dist_zero_right (cl (G x))] at a2
    calc _ ≤ (C₂ : ℝ) * (Cj * σ) := a1.trans (mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left (hclb' _) Cj.2)) C₂.2)
      _ = _ := by rw [hσ]; push_cast; ring

end Algebra

section Smooth
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] {k : ℕ}

/-- The points near a grid point whose colour lies in `T`. -/
def near (ρ : ℝ) (T : Finset (Fin k → ZMod 5)) : Set (Fin k → ℝ) :=
  {x | ∃ v : Fin k → ℤ, (fun i => (v i : ZMod 5)) ∈ T ∧ dist x (fun i => ρ * v i) ≤ ρ}

theorem near_univ {ρ : ℝ} (hρ : 0 < ρ) (x : Fin k → ℝ) : x ∈ near ρ (Finset.univ : Finset (Fin k → ZMod 5)) := by
  refine ⟨fun i => ⌊x i / ρ⌋, Finset.mem_univ _, (dist_pi_le_iff hρ.le).2 fun i => ?_⟩
  have h1 := Int.floor_le (x i / ρ); have h2 := Int.lt_floor_add_one (x i / ρ)
  rw [le_div_iff₀ hρ] at h1; rw [div_lt_iff₀ hρ] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

/-- Grid points of one colour are far from each other. -/
theorem grid_far {ρ : ℝ} (hρ : 0 < ρ) {v w : Fin k → ℤ} (hc : (fun i => (v i : ZMod 5)) = fun i => (w i : ZMod 5))
    (h : dist (fun i => ρ * (v i : ℝ)) (fun i => ρ * (w i : ℝ)) < 5 * ρ) : v = w := by
  funext i
  have h1 := (dist_le_pi_dist _ _ i).trans_lt h
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hρ, mul_comm 5 ρ, mul_lt_mul_iff_right₀ hρ] at h1
  have h2 : |v i - w i| < 5 := by exact_mod_cast h1
  have h3 : ((5 : ℕ) : ℤ) ∣ v i - w i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 5).1 (congrFun hc i).symm
  rw [abs_lt] at h2; omega

theorem smooth_step (hnear : NearExt G) {E : Set (Fin k → ℝ)} {H₀ : (Fin k → ℝ) → G} (hL : ∃ K, LipschitzOnWith K H₀ E)
    (T : Finset (Fin k → ZMod 5)) : ∀ η : ℝ, 0 < η → ∃ ω : ℝ, 0 < ω ∧ ∀ ρ : ℝ, 0 < ρ → (∀ x y, dist x y ≤ 2 * ρ → dist (H₀ x) (H₀ y) ≤ ω) →
      ∃ (H : (Fin k → ℝ) → G) (K : ℝ≥0), LipschitzOnWith K H (E ∪ near ρ T) ∧ (∀ x ∈ E, H x = H₀ x) ∧
        ∀ x ∈ E ∪ near ρ T, dist (H x) (H₀ x) ≤ η := by
  classical
  obtain ⟨r, C, hr, hC, hext⟩ := hnear
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  induction T using Finset.induction_on with
  | empty =>
    refine fun η hη => ⟨1, one_pos, fun ρ _ _ => ?_⟩
    obtain ⟨K, hK⟩ := hL
    have h0 : near ρ (∅ : Finset (Fin k → ZMod 5)) = ∅ := by ext x; simp [near]
    exact ⟨H₀, K, by rwa [h0, union_empty], fun _ _ => rfl, fun x _ => by rw [dist_self]; exact hη.le⟩
  | insert t T ht ih =>
    intro η hη
    obtain ⟨η₁, hη₁, hη₁r, hη₁'⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ 2 * η₁ ≤ r ∧ 3 * C * η₁ ≤ η := by
      refine ⟨min (r / 2) (η / (3 * C)), lt_min (by positivity) (by positivity), ?_, ?_⟩
      · linarith [min_le_left (r / 2) (η / (3 * C))]
      · have := min_le_right (r / 2) (η / (3 * C)); rw [le_div_iff₀ (by positivity)] at this; linarith
    obtain ⟨ω₁, hω₁, h⟩ := ih η₁ hη₁
    refine ⟨min ω₁ η₁, lt_min hω₁ hη₁, fun ρ hρ hosc => ?_⟩
    obtain ⟨H, K, hH, hHE, hHd⟩ := h ρ hρ fun x y hxy => (hosc x y hxy).trans (min_le_left _ _)
    have hosc' : ∀ x y, dist x y ≤ 2 * ρ → dist (H₀ x) (H₀ y) ≤ η₁ := fun x y hxy => (hosc x y hxy).trans (min_le_right _ _)
    obtain ⟨A, hA⟩ : ∃ A, A = E ∪ near ρ T := ⟨_, rfl⟩
    rw [← hA] at hH hHd
    let pt : (Fin k → ℤ) → (Fin k → ℝ) := fun v i => ρ * v i
    have hex : ∀ v, ∃ F : (Fin k → ℝ) → G, LipschitzWith (C * K) F ∧ (∀ x ∈ A, dist x (pt v) ≤ 2 * ρ → F x = H x) ∧
        ∀ x, dist (F x) (H₀ (pt v)) ≤ C * (2 * η₁) := fun v => by
      obtain ⟨F, F1, F2, F3⟩ := hext (Fin k → ℝ) (A ∩ {x | dist x (pt v) ≤ 2 * ρ}) (fun x => H x * (H₀ (pt v))⁻¹) K (2 * η₁) (by positivity) hη₁r
        (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by rw [dist_mul_right]; exact hH.dist_le_mul x hx.1 y hy.1)
        (fun x hx => by
          rw [dist_mul_inv']
          linarith [dist_triangle (H x) (H₀ x) (H₀ (pt v)), hHd x hx.1, hosc' x (pt v) hx.2])
      refine ⟨fun x => F x * H₀ (pt v), LipschitzWith.of_dist_le_mul fun x y => by rw [dist_mul_right]; exact F1.dist_le_mul x y,
        fun x hx hx' => ?_, fun x => ?_⟩
      · show F x * H₀ (pt v) = H x
        rw [F2 x ⟨hx, hx'⟩, inv_mul_cancel_right]
      · have := F3 x
        rwa [← dist_mul_right (F x) 1 (H₀ (pt v)), one_mul] at this
    choose F F1 F2 F3 using hex
    let Nr : (Fin k → ℝ) → (Fin k → ℤ) → Prop := fun x v => (fun i => (v i : ZMod 5)) = t ∧ dist x (pt v) ≤ ρ
    let H' : (Fin k → ℝ) → G := fun x => if x ∈ A then H x else if h : ∃ v, Nr x v then F h.choose x else 1
    have hA' : E ∪ near ρ (insert t T) = A ∪ {x | ∃ v, Nr x v} := by
      rw [hA]; ext x
      simp only [near, mem_union, mem_setOf_eq, Finset.mem_insert, Nr, pt]
      constructor
      · rintro (h | ⟨v, h | h, h'⟩)
        exacts [Or.inl (Or.inl h), Or.inr ⟨v, h, h'⟩, Or.inl (Or.inr ⟨v, h, h'⟩)]
      · rintro ((h | ⟨v, h, h'⟩) | ⟨v, h, h'⟩)
        exacts [Or.inl h, Or.inr ⟨v, Or.inr h, h'⟩, Or.inr ⟨v, Or.inl h, h'⟩]
    have e1 : ∀ x ∈ A, H' x = H x := fun x hx => if_pos hx
    have e2 : ∀ x ∉ A, ∀ v, Nr x v → H' x = F v x := fun x hx v hv => by
      have h : ∃ v, Nr x v := ⟨v, hv⟩
      have h1 : H' x = F h.choose x := by simp only [H']; rw [if_neg hx, dif_pos h]
      have h2 : h.choose = v := grid_far hρ (h.choose_spec.1.trans hv.1.symm) (by
        have := dist_triangle_left (pt h.choose) (pt v) x
        have a := h.choose_spec.2; have b := hv.2
        exact this.trans_lt (by linarith))
      rw [h1, h2]
    obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ x y : G, dist x y ≤ D := ⟨⟨Metric.diam (univ : Set G), Metric.diam_nonneg⟩, fun x y =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)⟩
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ≥0, (ρ' : ℝ) = ρ := ⟨⟨ρ, hρ.le⟩, rfl⟩
    refine ⟨H', C * K + D / ρ', ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hA']
      have near' : ∀ x ∈ A ∪ {x | ∃ v, Nr x v}, ∀ y ∉ A, ∀ v, Nr y v → dist x y < ρ → H' x = F v x := by
        intro x hx y _ v hv hxy
        have hxv : dist x (pt v) ≤ 2 * ρ := by linarith [dist_triangle x y (pt v), hv.2]
        by_cases hxA : x ∈ A
        · rw [e1 x hxA, F2 v x hxA hxv]
        · obtain ⟨w, hw⟩ := hx.resolve_left hxA
          have : w = v := grid_far hρ (hw.1.trans hv.1.symm) (by
            have := dist_triangle_left (pt w) (pt v) x
            exact this.trans_lt (by linarith [hw.2]))
          rw [e2 x hxA v (this ▸ hw)]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hpos : 0 ≤ (D : ℝ) / ρ * dist x y := by positivity
      have hpos' : 0 ≤ (C : ℝ) * K * dist x y := by positivity
      push_cast; rw [hρ', add_mul]
      rcases lt_or_ge (dist x y) ρ with hxy | hxy
      · by_cases hyA : y ∈ A
        · by_cases hxA : x ∈ A
          · rw [e1 x hxA, e1 y hyA]
            have h1 := hH.dist_le_mul x hxA y hyA
            have h2 : (K : ℝ) * dist x y ≤ C * K * dist x y := by
              rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC'
            linarith
          · obtain ⟨v, hv⟩ := hx.resolve_left hxA
            rw [near' y hy x hxA v hv (by rwa [dist_comm]), e2 x hxA v hv]
            have := (F1 v).dist_le_mul x y; push_cast at this; linarith
        · obtain ⟨v, hv⟩ := hy.resolve_left hyA
          rw [near' x hx y hyA v hv hxy, e2 y hyA v hv]
          have := (F1 v).dist_le_mul x y; push_cast at this; linarith
      · have : (D : ℝ) ≤ D / ρ * dist x y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; exact mul_le_mul_of_nonneg_left hxy D.2
        linarith [hD (H' x) (H' y)]
    · rw [e1 x (by rw [hA]; exact Or.inl hx)]; exact hHE x hx
    · rw [hA'] at hx
      by_cases hxA : x ∈ A
      · rw [e1 x hxA]; exact (hHd x hxA).trans (by nlinarith)
      · obtain ⟨v, hv⟩ := hx.resolve_left hxA
        rw [e2 x hxA v hv]
        have h1 := F3 v x
        have h2 := hosc' (pt v) x (by rw [dist_comm]; linarith [hv.2])
        have := dist_triangle (F v x) (H₀ (pt v)) (H₀ x)
        nlinarith

/-- **A continuous map becomes Lipschitz** without a change on a set where it is Lipschitz. -/
theorem smooth (hnear : NearExt G) {E : Set (Fin k → ℝ)} {H₀ : (Fin k → ℝ) → G} (hc : UniformContinuous H₀)
    (hL : ∃ K, LipschitzOnWith K H₀ E) : ∃ H : (Fin k → ℝ) → G, (∃ K, LipschitzWith K H) ∧ ∀ x ∈ E, H x = H₀ x := by
  obtain ⟨ω, hω, h⟩ := smooth_step hnear hL Finset.univ 1 one_pos
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hc ω hω
  obtain ⟨H, K, hH, hE, -⟩ := h (δ / 3) (by positivity) fun x y hxy => (hδ' (by linarith)).le
  refine ⟨H, ⟨K, ?_⟩, hE⟩
  have : E ∪ near (δ / 3) Finset.univ = (univ : Set (Fin k → ℝ)) := eq_univ_of_forall fun x => Or.inr (near_univ (by positivity) x)
  rwa [this, lipschitzOnWith_univ] at hH

end Smooth

/-! ## Spheres and cubes -/

/-- **`π₀ = π₁ = π₂ = 0` in textbook form**: every continuous map from the unit sphere of dimension `n ≤ 2` extends continuously to the ball. -/
def SphereExt (G : Type) [TopologicalSpace G] : Prop := ∀ n ≤ 2, ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, G),
  ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, G), ∀ x, F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x

section Cube
variable {k : ℕ}

/-- The Euclidean vector with given coordinates. -/
def eu (y : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 y

theorem continuous_eu : Continuous (eu : (Fin k → ℝ) → _) := PiLp.continuous_toLp 2 _

theorem eu_eq_zero {y : Fin k → ℝ} : eu y = 0 ↔ y = 0 := by
  constructor
  · intro h; funext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin k) => z i) h
  · rintro rfl; rfl

/-- The cube onto the ball, along the rays. -/
def ball (y : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) := (‖y‖ * ‖eu y‖⁻¹) • eu y

theorem norm_ball (y : Fin k → ℝ) : ‖ball y‖ = ‖y‖ := by
  by_cases h : y = 0
  · subst h; simp [ball]
  · have : ‖eu y‖ ≠ 0 := norm_ne_zero_iff.2 fun h' => h (eu_eq_zero.1 h')
    rw [ball, norm_smul, norm_mul, norm_inv, norm_norm, norm_norm, inv_mul_cancel_right₀ this]

theorem continuous_ball : Continuous (ball : (Fin k → ℝ) → _) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y = 0
  · subst h
    have h0 : ball (0 : Fin k → ℝ) = 0 := by simp [ball]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_ball]
    have := (continuous_norm (E := Fin k → ℝ)).tendsto 0
    rwa [norm_zero] at this
  · have h1 : ‖eu y‖ ≠ 0 := norm_ne_zero_iff.2 fun h' => h (eu_eq_zero.1 h')
    exact (continuous_norm.continuousAt.mul ((continuous_eu.norm.continuousAt).inv₀ h1)).smul continuous_eu.continuousAt

/-- The point of the boundary of the cube on the ray of `x`. -/
def ray (x : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ := ‖(x : Fin k → ℝ)‖⁻¹ • (x : Fin k → ℝ)

theorem ray_ball {y : Fin k → ℝ} (h : ‖y‖ = 1) : ray (ball y) = y := by
  have h0 : y ≠ 0 := fun h' => by rw [h', norm_zero] at h; exact zero_ne_one h
  have h1 : 0 < ‖eu y‖ := norm_pos_iff.2 fun h' => h0 (eu_eq_zero.1 h')
  have h2 : ((ball y : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ) = ‖eu y‖⁻¹ • y := by
    funext i; simp [ball, h, eu]
  rw [ray, h2, norm_smul, h, norm_inv, norm_norm, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-- The unit cube, with its centre moved to `0` and side 2. -/
def ctr2 (x : Fin k → ℝ) : Fin k → ℝ := fun i => 2 * x i - 1

theorem norm_ctr2 {x : Fin k → ℝ} (hx : x ∈ cubeBdry k) : ‖ctr2 x‖ = 1 := by
  obtain ⟨h, a, ha⟩ := hx
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs, abs_le, ctr2]; constructor <;> linarith [(h i).1, (h i).2]
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (ctr2 x) a)
    rcases ha with h | h <;> rw [ctr2, h] <;> norm_num

theorem mem_of_norm {y : Fin k → ℝ} (hk : 0 < k) (hy : ‖y‖ = 1) : (fun i => (y i + 1) / 2) ∈ cubeBdry k := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun i => ?_, ?_⟩
  · have := abs_le.1 ((norm_le_pi_norm y i).trans hy.le); constructor <;> linarith
  · obtain ⟨a, ha⟩ := Finite.exists_max fun i => ‖y i‖
    have h1 : ‖y a‖ = 1 := le_antisymm ((norm_le_pi_norm y a).trans hy.le) (hy ▸ (pi_norm_le_iff_of_nonempty _).2 ha)
    refine ⟨a, ?_⟩
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · right; show (y a + 1) / 2 = 1; rw [h]; norm_num
    · left; show (y a + 1) / 2 = 0; rw [h]; norm_num

/-- The nearest point of the unit cube. -/
def clamp (x : Fin k → ℝ) : Fin k → ℝ := fun i => max 0 (min 1 (x i))

theorem lipschitz_clamp : LipschitzWith 1 (clamp : (Fin k → ℝ) → _) := LipschitzWith.of_dist_le_mul fun v w => by
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist v w i)
  have h1 := ((LipschitzWith.id.const_min (1 : ℝ)).const_max 0).dist_le_mul (v i) (w i)
  simpa [clamp] using h1

theorem clamp_mem (x : Fin k → ℝ) (i : Fin k) : 0 ≤ clamp x i ∧ clamp x i ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq {x : Fin k → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : clamp x = x := by
  funext i; rw [clamp, min_eq_right (h i).2, max_eq_right (h i).1]

/-- A continuous map of the boundary of a cube extends, to a uniformly continuous map of the whole space. -/
theorem SphereExt.cube {G : Type} [MetricSpace G] (h : SphereExt G) (hk : 0 < k) (hk3 : k ≤ 3) {f : (Fin k → ℝ) → G}
    (hf : ContinuousOn f (cubeBdry k)) : ∃ F : (Fin k → ℝ) → G, UniformContinuous F ∧ ∀ x ∈ cubeBdry k, F x = f x := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hne : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖(x.1 : Fin (n + 1) → ℝ)‖ ≠ 0 := fun x h0 => by
    have h1 : (x.1 : Fin (n + 1) → ℝ) = 0 := norm_eq_zero.1 h0
    have h2 : x.1 = 0 := by ext i; exact congrFun h1 i
    have h3 := x.2
    rw [h2, mem_sphere_zero_iff_norm, norm_zero] at h3; exact zero_ne_one h3
  have hof : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (x.1 : Fin (n + 1) → ℝ) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hr : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => ray x.1 := (hof.norm.inv₀ hne).smul hof
  have hrn : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖ray x.1‖ = 1 := fun x => by
    rw [ray, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x)]
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → cubeBdry (n + 1) := fun x => ⟨_, mem_of_norm hk (hrn x)⟩
  have hq : Continuous q := Continuous.subtype_mk (continuous_pi fun i => (((continuous_apply i).comp hr).add continuous_const).div_const 2) _
  obtain ⟨F, hF⟩ := h n (by omega) ⟨fun x => f (q x), (continuousOn_iff_continuous_restrict.1 hf).comp hq⟩
  have hb : ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ball (ctr2 x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_ball]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs, abs_le, ctr2]; constructor <;> linarith [(hx i).1, (hx i).2]
  have hct : Continuous (ctr2 : (Fin (n + 1) → ℝ) → _) :=
    continuous_pi fun i => (continuous_const.mul (continuous_apply i)).sub continuous_const
  let F₁ : Icc (0 : Fin (n + 1) → ℝ) 1 → G := fun x => F ⟨_, hb x.1 fun i => ⟨x.2.1 i, x.2.2 i⟩⟩
  have hF₁ : Continuous F₁ := F.continuous.comp (Continuous.subtype_mk (continuous_ball.comp (hct.comp continuous_subtype_val)) _)
  have hF₁u : UniformContinuous F₁ := CompactSpace.uniformContinuous_of_continuous hF₁
  refine ⟨fun x => F₁ ⟨clamp x, fun i => (clamp_mem x i).1, fun i => (clamp_mem x i).2⟩,
    hF₁u.comp (lipschitz_clamp.uniformContinuous.subtype_mk _), fun x hx => ?_⟩
  have h1 : ‖ball (ctr2 x)‖ = 1 := by rw [norm_ball, norm_ctr2 hx]
  have h2 := hF ⟨ball (ctr2 x), mem_sphere_zero_iff_norm.2 h1⟩
  have h3 : F₁ ⟨clamp x, fun i => (clamp_mem x i).1, fun i => (clamp_mem x i).2⟩ = F ⟨ball (ctr2 x), hb x hx.1⟩ := by
    simp only [F₁, clamp_eq hx.1]
  show F₁ _ = f x
  rw [h3]
  refine h2.trans ?_
  show f (fun i => (ray (ball (ctr2 x)) i + 1) / 2) = f x
  rw [ray_ball (norm_ctr2 hx)]
  congr 1; funext i; simp only [ctr2]; ring

end Cube

/-! ## Matrix groups -/

section Metric
attribute [local instance] imageMetric

open scoped Matrix.Norms.Frobenius in
theorem isGroup_image (g : GaugeGroup) :
    IsGroup (range fun u : g.image => (u.1.val : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) g.lieAlgebra where
  closed := by
    haveI := compactSpace_image g
    have hc : Continuous fun u : g.image => (u.1.val : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h1 := (isCompact_range hc).isClosed
    exact h1
  mul := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
  inv := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a⁻¹, rfl⟩, congrArg (fun u : g.image => u.1.val) (inv_mul_cancel a)⟩
  lie := g.generates

open scoped Matrix.Norms.Frobenius in
theorem exists_near (g : GaugeGroup) : NearExt g.image := by
  obtain ⟨r, C, hr, hE⟩ := (isGroup_image g).extend_near
  refine ⟨r, max C 1, hr, le_max_right _ _, fun X _ A f K s hs hsr hf hA => ?_⟩
  obtain ⟨F, F1, F2, F3, F4⟩ := hE X A (fun x => (f x).1.val) K s hs hsr
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => hf.dist_le_mul x hx y hy) fun x hx => ⟨⟨f x, rfl⟩, hA x hx⟩
  choose F' hF' using F2
  have hC : (C : ℝ) ≤ (max C 1 : ℝ≥0) := by exact_mod_cast le_max_left C 1
  refine ⟨F', LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => Subtype.ext (Subtype.ext ((hF' x).trans (F3 x hx))), fun x => ?_⟩
  · have h1 := F1.dist_le_mul x y
    rw [← hF' x, ← hF' y] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_right hC K.2
  · have h1 := F4 x
    rw [← hF' x] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC hs)

/-- **The textbook statement gives the Lipschitz statement**, for every closed matrix group. -/
theorem cubeExt_of_sphere {g : GaugeGroup} (h : SphereExt g.image) : CubeExt g.image := by
  haveI : @CompactSpace g.image (imageMetric g).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := compactSpace_image g
  rintro k hk f ⟨K, hf⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨fun _ => 1, ⟨0, LipschitzWith.const 1⟩, ?_⟩
    rintro x ⟨-, a, -⟩; exact a.elim0
  obtain ⟨F₀, F1, F2⟩ := SphereExt.cube (G := g.image) h hk0 hk hf.continuousOn
  obtain ⟨F, hF, hF'⟩ := smooth (exists_near g) F1 (E := cubeBdry k)
    ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => by rw [F2 x hx, F2 y hy]; exact hf.dist_le_mul x hx y hy⟩
  exact ⟨F, hF, fun x hx => (hF' x hx).trans (F2 x hx)⟩

end Metric

/-! ## The assumptions in textbook form -/

/-- **Assumed data of a finite central cover, in textbook form.** The fields are those of `FluxCover`, except that `sphere` asks for continuous
extensions of continuous maps from `S⁰`, `S¹`, `S²`. Every field is assumed; none is an axiom. -/
structure _root_.YangMills.TextbookCover (g : GaugeGroup) where
  /-- The covering group, compact and in matrix form. Assumed. -/
  H : GaugeGroup
  /-- The covering map. Assumed. -/
  π : H.image →* g.image
  continuous : Continuous π
  surj : Surjective π
  /-- The fundamental group of `g`. Assumed finite. -/
  Z : Type
  [addCommGroup : AddCommGroup Z]
  [fintype : Fintype Z]
  /-- Its embedding in the centre of `H`. Assumed. -/
  ι : Z → H.image
  ι_add : ∀ z w, ι (z + w) = ι z * ι w
  ι_inj : Injective ι
  central : ∀ z u, ι z * u = u * ι z
  kernel : ∀ u, π u = 1 ↔ ∃ z, ι z = u
  /-- A torus that contains the kernel. Assumed. -/
  rank : ℕ
  torus : (Fin rank → ℝ) → H.image
  torus_add : ∀ s t, torus (s + t) = torus s * torus t
  torus_continuous : Continuous torus
  torus_mem : ∀ z, ∃ t, torus t = ι z
  /-- `π₀(H) = π₁(H) = π₂(H) = 0`. Assumed. -/
  sphere : SphereExt H.image

/-- The structure used in the proofs. -/
def _root_.YangMills.TextbookCover.toFluxCover {g : GaugeGroup} (κ : YangMills.TextbookCover g) : YangMills.FluxCover g :=
  { κ with ext := cubeExt_of_sphere κ.sphere }

end YangMills.FluxCover

#print axioms YangMills.FluxCover.smooth
#print axioms YangMills.FluxCover.cubeExt_of_sphere
#print axioms YangMills.TextbookCover.toFluxCover
