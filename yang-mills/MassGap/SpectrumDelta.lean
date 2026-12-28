import MassGap.SpectrumPair

/-! # Joining configurations, and approximate delta functions

`glue M x y` is the configuration `(M xₙ, …, M x₁, y₁, …, yₘ)`, a measure-preserving function of
the pair. `peaks κ p` are product tests concentrating at `p`. -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex
open Euclid Hierarchy
open scoped Topology InnerProductSpace SchwartzMap ContDiff

/-! ## Joining -/

/-- Reverse and transform the left points, then list the right points. -/
def glue (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) {k m : ℕ} (x : Points k) (y : Points m) : Points (k + m) :=
  WithLp.toLp 2 (Fin.append (fun i => M (x i.rev)) fun j => y j)

theorem glue_left (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) {k m : ℕ} (x : Points k) (y : Points m)
    (i : Fin k) : glue M x y (Fin.castAdd m i) = M (x i.rev) := by
  change (Fin.append (fun i => M (x i.rev)) fun j => y j : Fin (k + m) → Spacetime) _ = _
  rw [Fin.append_left]

theorem glue_right (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) {k m : ℕ} (x : Points k) (y : Points m)
    (j : Fin m) : glue M x y (Fin.natAdd k j) = y j := by
  change (Fin.append (fun i => M (x i.rev)) fun j => y j : Fin (k + m) → Spacetime) _ = _
  rw [Fin.append_right]

theorem points_ext {n : ℕ} {x y : Points n} (h : ∀ i, x i = y i) : x = y := PiLp.ext h

theorem points_ext_add {k m : ℕ} {x y : Points (k + m)}
    (h1 : ∀ i, x (Fin.castAdd m i) = y (Fin.castAdd m i))
    (h2 : ∀ j, x (Fin.natAdd k j) = y (Fin.natAdd k j)) : x = y :=
  points_ext fun i => Fin.addCases h1 h2 i

def glueIso (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) (k m : ℕ) :
    WithLp 2 (Points k × Points m) ≃ₗᵢ[ℝ] Points (k + m) where
  toFun p := glue M p.fst p.snd
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 fun i => M.symm (z (Fin.castAdd m i.rev)),
    WithLp.toLp 2 fun j => z (Fin.natAdd k j))
  map_add' p q := points_ext_add
    (fun i => by simp only [PiLp.add_apply, glue_left, WithLp.add_fst, map_add])
    (fun j => by simp only [PiLp.add_apply, glue_right, WithLp.add_snd])
  map_smul' c p := points_ext_add
    (fun i => by simp only [PiLp.smul_apply, glue_left, WithLp.smul_fst, map_smul, RingHom.id_apply])
    (fun j => by simp only [PiLp.smul_apply, glue_right, WithLp.smul_snd, RingHom.id_apply])
  left_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext (points_ext fun i => ?_) (points_ext fun j => ?_))
    · change M.symm (glue M p.fst p.snd (Fin.castAdd m i.rev)) = p.fst i
      rw [glue_left, Fin.rev_rev, M.symm_apply_apply]
    · exact glue_right M p.fst p.snd j
  right_inv z := points_ext_add
    (fun i => by
      refine (glue_left M _ _ i).trans ?_
      change M (M.symm (z (Fin.castAdd m i.rev.rev))) = _
      rw [Fin.rev_rev, M.apply_symm_apply])
    (fun j => glue_right M _ _ j)
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖glue M p.fst p.snd‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
    simp only [glue_left, glue_right, LinearIsometryEquiv.norm_map]
    rw [← Equiv.sum_comp Fin.revPerm fun i => ‖p.fst i‖ ^ 2]
    rfl

theorem measurePreserving_glue (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) (k m : ℕ) :
    MeasurePreserving fun p : Points k × Points m => glue M p.1 p.2 :=
  (glueIso M k m).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

theorem continuous_glue (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) (k m : ℕ) :
    Continuous fun p : Points k × Points m => glue M p.1 p.2 :=
  (glueIso M k m).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

theorem integral_glue (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) {k m : ℕ} {G : Points (k + m) → ℂ}
    (hG : Continuous G) : ∫ z, G z = ∫ p : Points k × Points m, G (glue M p.1 p.2) := by
  rw [← (measurePreserving_glue M k m).map_eq]
  exact integral_map (measurePreserving_glue M k m).measurable.aemeasurable
    hG.aestronglyMeasurable

theorem integrable_glue (M : Spacetime ≃ₗᵢ[ℝ] Spacetime) {k m : ℕ} {G : Points (k + m) → ℂ}
    (hG : Integrable G) : Integrable fun p : Points k × Points m => G (glue M p.1 p.2) :=
  (measurePreserving_glue M k m).integrable_comp_of_integrable hG

/-- Time reflection as an isometry. -/
def mirrorIso : Spacetime ≃ₗᵢ[ℝ] Spacetime where
  toFun := mirror
  invFun := mirror
  map_add' x y := by ext a; by_cases h : a = timeAxis <;> simp [mirror, h]; ring
  map_smul' c x := by ext a; by_cases h : a = timeAxis <;> simp [mirror, h]
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖mirror x‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a = timeAxis <;> simp [mirror, h]

/-! ## Approximate delta functions -/

def bump (k : ℕ) : ContDiffBump (0 : Spacetime) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- A smooth probability density in the ball of radius `1/(k+1)`. -/
def density (k : ℕ) : Spacetime → ℝ := (bump k).normed volume

theorem density_eq_zero {k : ℕ} {x : Spacetime} (h : 1 / ((k : ℝ) + 1) ≤ ‖x‖) : density k x = 0 := by
  by_contra hne
  have : x ∈ Function.support (density k) := hne
  rw [density, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at this
  exact absurd this (not_lt.mpr h)

/-- The same as a test function. -/
def peak (k : ℕ) : TestFunction :=
  ((bump k).hasCompactSupport_normed (μ := volume) |>.comp_left (g := ((↑) : ℝ → ℂ))
    ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp (bump k).contDiff_normed)

theorem peak_apply (k : ℕ) (x : Spacetime) : peak k x = (density k x : ℂ) := rfl

theorem conjugateTest_peak (k : ℕ) : conjugateTest (peak k) = peak k := by
  ext x; rw [conjugateTest_apply, peak_apply, conj_ofReal]

/-- Product tests concentrating at the configuration `p`. -/
def peaks {n : ℕ} (κ : Fin n → ℕ) (p : Points n) : Fin n → TestFunction :=
  fun j => shift (p j) (peak (κ j))

theorem joinTests_peaks {k m : ℕ} (κ : Fin k → ℕ) (κ' : Fin m → ℕ) (p : Points k) (p' : Points m) :
    joinTests (peaks κ p) (peaks κ' p') =
      peaks (Fin.append (fun i => κ i.rev) κ') (glue (.refl ℝ _) p p') := by
  ext1 j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [joinTests, peaks, Fin.append_left, glue_left]
    change shift (p i.rev) (conjugateTest (peak _)) = _
    rw [conjugateTest_peak]; rfl
  · simp only [joinTests, peaks, Fin.append_right, glue_right]

theorem tensorTest_peaks {n : ℕ} (κ : Fin n → ℕ) (p x : Points n) :
    tensorTest (peaks κ p) x = ((∏ j, density (κ j) (x j - p j) : ℝ) : ℂ) := by
  unfold tensorTest peaks
  push_cast
  exact Finset.prod_congr rfl fun j _ => by rw [SchwartzMap.compSubConstCLM_apply, peak_apply]

/-- Split off the first point. -/
def consIso (n : ℕ) : WithLp 2 (Spacetime × Points n) ≃ₗᵢ[ℝ] Points (n + 1) where
  toFun p := WithLp.toLp 2 (Fin.cons p.fst fun j => p.snd j)
  invFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 fun j => z j.succ)
  map_add' p q := points_ext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_smul' c p := points_ext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  left_inv p := rfl
  right_inv z := points_ext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(WithLp.toLp 2 (Fin.cons p.fst fun j => p.snd j) : Points (n + 1))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ p.snd,
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) => Spacetime), Fin.sum_univ_succ]
    rfl

theorem integral_points_prod : ∀ {n : ℕ} (f : Fin n → Spacetime → ℝ),
    ∫ x : Points n, ∏ j, f j (x j) = ∏ j, ∫ x, f j x := by
  intro n
  induction n with
  | zero =>
    intro f
    let e : Points 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
      { toFun := fun _ => 0, invFun := fun _ => 0, map_add' := fun _ _ => (add_zero _).symm
        map_smul' := fun _ _ => (smul_zero _).symm
        left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _
        norm_map' := fun x => by
          rw [show x = 0 from Subsingleton.elim _ _, norm_zero]; exact norm_zero }
    have h1 := (PiLp.volume_preserving_ofLp (Fin 0)).comp e.measurePreserving
    have h2 : (volume : Measure (Points 0)).real univ = 1 := by
      rw [Measure.real, ← preimage_univ (f := (@WithLp.ofLp 2 (Fin 0 → ℝ)) ∘ e),
        h1.measure_preimage MeasurableSet.univ.nullMeasurableSet, Measure.volume_pi_eq_dirac 0]
      simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, h2, smul_eq_mul, mul_one]
  | succ n ih =>
    intro f
    have h1 := (consIso n).measurePreserving.comp (WithLp.volume_preserving_toLp Spacetime (Points n))
    have h2 := h1.integral_comp ((consIso n).toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Spacetime × Points n)).measurableEmbedding)
      (fun x : Points (n + 1) => ∏ j, f j (x j))
    rw [← h2, Fin.prod_univ_succ, ← ih, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact Fin.prod_univ_succ _

theorem integral_peaks {n : ℕ} (κ : Fin n → ℕ) (p : Points n) :
    ∫ x : Points n, ∏ j, density (κ j) (x j - p j) = 1 := by
  rw [integral_points_prod fun j x => density (κ j) (x - p j)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [integral_sub_right_eq_self (density (κ j)) (p j)]
  exact (bump _).integral_normed

/-- **Approximate identity.** -/
theorem tendsto_peaks {n : ℕ} {ι : Type*} {l : Filter ι} {κ : ι → Fin n → ℕ}
    (hκ : ∀ j, Tendsto (fun i => κ i j) l atTop) {G : Points n → ℂ} (hG : Continuous G)
    {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) (p : Points n) :
    Tendsto (fun i => ∫ x, G x * tensorTest (peaks (κ i) p) x) l (𝓝 (G p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := p)) (ε / 2) (half_pos hε)
  have h0 : Tendsto (fun k : ℕ => (n : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (n : ℝ)
  have hsmall : ∀ j, ∀ᶠ i in l, (n : ℝ) * (1 / ((κ i j : ℝ) + 1)) < ρ := fun j =>
    (hκ j).eventually (h0.eventually_lt_const hρ)
  filter_upwards [eventually_all.mpr hsmall] with i hi
  let K : Points n → ℝ := fun x => ∏ j, density (κ i j) (x j - p j)
  have hK0 : ∀ x, 0 ≤ K x := fun x => Finset.prod_nonneg fun j _ => (bump _).nonneg_normed _
  have hKi : Integrable K := by
    by_contra h
    have := integral_peaks (κ i) p
    rw [show (fun x : Points n => ∏ j, density (κ i j) (x j - p j)) = K from rfl,
      integral_undef h] at this
    exact zero_ne_one this
  have e : ∀ x, tensorTest (peaks (κ i) p) x = (K x : ℂ) := tensorTest_peaks _ _
  simp only [e]
  have hGi : Integrable fun x => G x * (K x : ℂ) :=
    hKi.ofReal.bdd_mul hG.aestronglyMeasurable (ae_of_all _ hB)
  have e2 : (∫ x, G x * (K x : ℂ)) - G p = ∫ x, (G x - G p) * (K x : ℂ) := by
    have h1 : ∫ x, (K x : ℂ) = 1 := by
      exact integral_ofReal.trans ((congrArg ((↑) : ℝ → ℂ) (integral_peaks (κ i) p)).trans ofReal_one)
    have h2 := integral_sub hGi (hKi.ofReal.const_mul (G p))
    rw [integral_const_mul] at h2
    simp only [RCLike.ofReal_eq_complex_ofReal] at h2
    rw [h1, mul_one] at h2
    exact h2.symm.trans (integral_congr_ae (ae_of_all _ fun x => (sub_mul _ _ _).symm))
  rw [dist_eq_norm, e2]
  have hb : ∀ x, ‖(G x - G p) * (K x : ℂ)‖ ≤ ε / 2 * K x := fun x => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hK0 x)]
    by_cases hx : K x = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_right ?_ (hK0 x)
      rw [← dist_eq_norm]
      refine (hball ?_).le
      have hj : ∀ j, ‖x j - p j‖ < 1 / ((κ i j : ℝ) + 1) := fun j => by
        by_contra hcon
        exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (density_eq_zero (not_lt.mp hcon)))
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Subsingleton.elim x p, dist_self]; exact hρ
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [dist_eq_norm]
        refine (norm_points_le (x - p)).trans_lt ?_
        have hsm : ∀ j ∈ Finset.univ, ‖(x - p) j‖ < ρ / n := fun j _ => by
          rw [PiLp.sub_apply, lt_div_iff₀ hn', mul_comm]
          exact (mul_lt_mul_of_pos_left (hj j) hn').trans (hi j)
        haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hsm).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  refine (norm_integral_le_of_norm_le (hKi.const_mul _) (ae_of_all _ hb)).trans_lt ?_
  rw [integral_const_mul, show ∫ x, K x = 1 from integral_peaks _ _, mul_one]
  exact half_lt_self hε

end YangMills.Spectrum

#print axioms YangMills.Spectrum.tendsto_peaks
