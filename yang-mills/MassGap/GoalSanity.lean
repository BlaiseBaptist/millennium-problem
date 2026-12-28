import MassGap.Goal
import MassGap.Sanity

/-! Checks of the repaired goal against the two defects of the old one. -/

noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
open Sanity

/-! ## Groups -/

theorem corner_ne_zero {u : Matrix (Fin 3) (Fin 3) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (h5 : u 2 0 = 0) (h6 : u 2 1 = 0) : u 2 2 ≠ 0 := by
  intro h22
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hu) 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, h5, h6, h22] at h

theorem not_isConnected_SU2xZ2 : ¬ SU2xZ2.IsConnected := by
  intro h
  haveI : ConnectedSpace SU2xZ2.image := h
  let f : SU2xZ2.image → ℝ := fun u => (u.1.1 2 2).re
  have hf : Continuous f := Complex.continuous_re.comp
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem 2 2)
  have hne : ∀ u, f u ≠ 0 := by
    intro u h0
    obtain ⟨-, -, -, -, h5, h6, h7⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from u.2)
    exact corner_ne_zero u.1.2 h5 h6 (Complex.ext h0 h7)
  let m : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -1]
  have hm : m ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [m, Matrix.mul_apply, Matrix.diagonal, Matrix.star_apply]
  let a : SU2xZ2.image := ⟨⟨m, hm⟩, by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp [m, Matrix.diagonal]⟩
  have h1 : f 1 = 1 := by simp [f]
  have ha : f a = -1 := by simp [f, a, m, Matrix.diagonal]
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hf
    ⟨a, by rw [ha]; norm_num⟩ ⟨1, by rw [h1]; norm_num⟩
  exact hne u hu

/-- The unit quaternion with coordinates `v`. -/
def quat (v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; ⟨-v 2, v 3⟩, ⟨v 0, -v 1⟩]

/-- Every matrix of `SU(2)` form is a unit quaternion. -/
theorem exists_quat {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h1 : u 1 1 = star (u 0 0)) (h2 : u 1 0 = -star (u 0 1)) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, quat v = u := by
  have h0 := congrArg Complex.re
    (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hu) 0) 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h0
  refine ⟨WithLp.toLp 2 ![(u 0 0).re, (u 0 0).im, (u 0 1).re, (u 0 1).im], ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four]
    linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [quat, h1, h2, Complex.ext_iff]

theorem isConnected_SU2 : SU2.IsConnected := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  have hsum : ∀ v : S, v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 + v.1 3 ^ 2 = 1 := by
    intro v
    have h := EuclideanSpace.norm_sq_eq v.1
    rw [mem_sphere_zero_iff_norm.mp v.2] at h
    simp [Fin.sum_univ_four] at h
    linarith
  have hu : ∀ v : S, quat v.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro v
    have h := hsum v
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
      (constructor <;> nlinarith)
  let f : S → SU2.image := fun v => ⟨⟨quat v.1, hu v⟩, by
    change _ ∧ _
    constructor <;> simp [quat, Complex.ext_iff]⟩
  have hc : Continuous fun v : S => quat v.1 := by
    refine continuous_matrix fun i j => ?_
    have e : ∀ k, Continuous fun v : S => v.1 k := fun k => by fun_prop
    fin_cases i <;> fin_cases j <;>
      simp only [quat, Complex.mk_eq_add_mul_I] <;> simp <;> fun_prop
  have hf : Continuous f := (hc.subtype_mk _).subtype_mk _
  have hs : Surjective f := by
    rintro ⟨⟨u, hu⟩, h1, h2⟩
    obtain ⟨v, hv, e⟩ := exists_quat hu h1 h2
    exact ⟨⟨v, hv⟩, Subtype.ext (Subtype.ext e)⟩
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  exact hs.connectedSpace hf

/-! ## The decoupled theory violates the laws -/

/-- A test function of nonzero integral over one point. -/
theorem exists_test_integral_ne :
    ∃ f : TestFunction, ∫ x : Points 1, f (x.ofLp 0) ≠ 0 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  let F : Spacetime → ℂ := fun x => ((b x : ℝ) : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport F := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  refine ⟨hs.toSchwartzMap hF, ?_⟩
  let e : Points 1 ≃ₜ Spacetime :=
    (PiLp.homeomorph 2 (fun _ : Fin 1 => Spacetime)).trans (Homeomorph.funUnique (Fin 1) Spacetime)
  have hpos : 0 < ∫ x : Points 1, b (e x) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e.symm 0)
      (b.continuous.comp e.continuous) (b.hasCompactSupport.comp_homeomorph e)
      (fun x => b.nonneg) ?_
    have : b (0 : Spacetime) = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [this]
  have h : (∫ x : Points 1, (hs.toSchwartzMap hF) (x.ofLp 0)) =
      ((∫ x : Points 1, b (e x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; rfl
  rw [h]
  exact_mod_cast hpos.ne'

/-- **The counterexample is blocked.** The theory installed by `decoupling`, which has all of
`Properties` and nothing to do with the lattice, does not satisfy `ConstructionLaws`: its
compensating phase gives a zero field the expectation `2`. -/
theorem decoupled_not_laws {g : GaugeGroup} {C₀ : WilsonFamily g} (T : Hierarchy C₀)
    (C₁ : WilsonFamily g) (hz : ZeroTagsVanish T) :
    ¬ Nonempty (decoupled T C₁).ConstructionLaws := by
  rintro ⟨laws⟩
  obtain ⟨H, A, W, hW⟩ := laws.phases z1
  let v : Fin 1 → (decoupled T C₁).Tag := fun _ => ⟨0, 0⟩
  have hcorr : ∀ x : Points 1, (decoupled T C₁).correlation (some z1) v x = 2 := by
    intro x
    have h0 : T.correlation (some T.selected) v x = 0 :=
      hz 1 v x (injective_of_subsingleton x.ofLp) ⟨0, rfl⟩
    have hm : ∏ i, marker T (v i) = 1 :=
      Finset.prod_eq_one fun i _ => if_pos ⟨rfl, rfl⟩
    change (if z1 = z0 then _ else 2 * ∏ i, marker T (v i) - T.correlation (some T.selected) v x) = 2
    rw [if_neg z1_ne, h0, hm]; norm_num
  have hW2 : ∀ (z : Fin 1 → ℂ) (s : Fin 1 → Space), W v z s = 2 := by
    intro z s
    have htube : ∀ w : ℂ, (fun _ : Fin 1 => w) ∈ Hierarchy.orderedTube 1 := fun w =>
      Subsingleton.strictMono _
    have hd : Differentiable ℂ fun w : ℂ => W v (fun _ => w) s := fun w =>
      (((hW.holomorphic v s).differentiableAt ((by
        have : Hierarchy.orderedTube 1 = univ := eq_univ_of_forall fun z => Subsingleton.strictMono _
        rw [this]; exact univ_mem))).comp w (by fun_prop))
    have himag : ∀ t : ℝ, W v (fun _ => (t : ℂ) * Complex.I) s = 2 := by
      intro t
      let x : Points 1 := WithLp.toLp 2 fun _ => WithLp.toLp 2 (Fin.snoc (fun j => s 0 j) t)
      have h := hW.euclidean v x (Subsingleton.strictMono _)
      rw [hcorr] at h
      convert h using 2
      · funext i; simp [Hierarchy.imaginaryTimes, x, time]
      · funext i; rw [Subsingleton.elim i 0]; ext j; simp [Hierarchy.spatialPoints, x, spatial]
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), W v (fun _ => w) s = 2 := by
      have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
      exact ht.frequently (Eventually.of_forall himag).frequently
    have h := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd).eq_of_frequently_eq
      (analyticOnNhd_const (v := (2 : ℂ))) hfreq
    have := congrFun h (z 0)
    rwa [show (fun _ => z 0) = z from funext fun i => by rw [Subsingleton.elim i 0]] at this
  obtain ⟨f, hf⟩ := exists_test_integral_ne
  have hb := hW.boundary v (fun _ => 0) (Subsingleton.strictMono _) (fun _ => f)
  have hzero : A.fields.vacuumExpectation
      (fun i => (decoupled T C₁).toLabel (v i).1 (v i).2) (fun _ => f) = 0 := by
    have : ∀ i, (decoupled T C₁).toLabel (v i).1 (v i).2 = 0 := fun i => map_zero _
    simp [FieldSystem.vacuumExpectation, FieldSystem.vector, this]
  rw [hzero] at hb
  simp only [hW2, Hierarchy.tensorTest, Finset.univ_unique, Finset.prod_singleton] at hb
  have h2 := tendsto_nhds_unique hb tendsto_const_nhds
  rw [integral_const_mul] at h2
  exact hf (by simpa using h2.symm)

end YangMills

#print axioms YangMills.yangMillsMassGap_of_inputs
#print axioms YangMills.exists_excited_of_laws
#print axioms YangMills.not_isConnected_SU2xZ2
#print axioms YangMills.isConnected_SU2
#print axioms YangMills.decoupled_not_laws
