import MassGap.SpectrumTranslate

/-! # The Osterwalder-Schrader formula in one phase

The part of `Euclidean.lean` from the smeared continuation to `inner_euclidWord`, restated for a
phase with a continuation (`Hierarchy.Sel`) instead of a `Reconstructed` hierarchy, and with
`WordShift` instead of `TranslationTrivial`. The proofs are those of `Euclidean.lean`, except
`measurable_integrand` (now by continuity) and `evolve_wordVec`; the threshold for the Poisson weight
is now independent of the heights. Both hypotheses are proved: `Sel.polynomialTube` and `wordShift`. -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex
open Euclid Hierarchy WightmanTheory
open scoped Topology InnerProductSpace SchwartzMap

section Words
variable {H : HilbertSpace} {Lb : FieldLabels} {W : WightmanTheory H Lb}

theorem evolve_wordVec (hL : WordShift W) (s : ℝ) {n : ℕ} (v : Fin n → Lb.carrier)
    (f : Fin n → TestFunction) (a : Fin n → ℝ) :
    W.evolve s (W.wordVec v f a) = W.wordVec v f fun i => s + a i := by
  refine (hL (timeVec s) v fun i => shift (timeVec (a i)) (f i)).trans ?_
  simp only [shift_shift, ← timeVec_add]; rfl

theorem wordVec_ray (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction)
    : ∃ L₀ : ℕ, ∀ (η : Fin n → ℝ) L, L₀ ≤ L → ∀ s : ℝ,
      Integrable fun y : ℝ => poissonWeight L 1 y • W.wordVec v f fun j => s + y * η j := by
  obtain ⟨B, L₀, hB, h⟩ := growth_wordVec A v f
  refine ⟨L₀, fun η L hL s => ?_⟩
  refine integrable_poissonWeight_smul (C := B * ((1 + |s| + ‖η‖) * 3) ^ L) one_pos
    ((continuous_wordVec A v f).comp (by fun_prop)).aestronglyMeasurable fun y => (h _).trans ?_
  have h1 : ‖fun j => s + y * η j‖ ≤ |s| + |y| * ‖η‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (norm_add_le _ _).trans (by
      rw [norm_mul]; gcongr
      · exact le_rfl
      · exact le_rfl
      · exact norm_le_pi_norm η j)
  have h2 : 1 + |y| ≤ 3 * ‖(y : ℂ) + I‖ := by
    have := one_add_norm_le (w := y) (by simp)
    rwa [norm_real] at this
  have h3 : 1 + ‖fun j => s + y * η j‖ ≤ (1 + |s| + ‖η‖) * 3 * ‖(y : ℂ) + I‖ := by
    calc _ ≤ (1 + |s| + ‖η‖) * (1 + |y|) := by
          nlinarith [abs_nonneg s, abs_nonneg y, norm_nonneg η, mul_nonneg (abs_nonneg s) (abs_nonneg y)]
      _ ≤ (1 + |s| + ‖η‖) * (3 * ‖(y : ℂ) + I‖) := by gcongr
      _ = _ := by ring
  rw [mul_assoc, ← mul_pow]
  gcongr B * ?_
  calc _ ≤ (1 + ‖fun j => s + y * η j‖) ^ L :=
        pow_le_pow_right₀ (by linarith [norm_nonneg fun j => s + y * η j]) hL
    _ ≤ _ := by gcongr

/-- Matrix elements of the Euclidean evolution between continued words, as iterated integrals
of vacuum expectations. -/
theorem inner_euclidWordAt (A : W.Axioms) (hL : WordShift W) {k m : ℕ}
    (v : Fin k → Lb.carrier) (f : Fin k → TestFunction)
    (v' : Fin m → Lb.carrier) (g : Fin m → TestFunction) :
    ∃ L₀ : ℕ, ∀ (η : Fin k → ℝ) (η' : Fin m → ℝ) L₁ L₂ L₃, L₀ ≤ L₁ → L₀ ≤ L₃ → ∀ t : ℝ, 0 < t →
      ⟪W.euclidWordAt L₁ v f η, W.euclid t (W.euclidWordAt L₃ v' g η')⟫_ℂ =
        ∫ y₁, poissonWeight L₁ 1 y₁ * ∫ y₂, poissonWeight L₂ t y₂ * ∫ y₃, poissonWeight L₃ 1 y₃ *
          ⟪W.wordVec v f fun j => -y₁ * η j, W.wordVec v' g fun j => y₂ + y₃ * η' j⟫_ℂ := by
  obtain ⟨La, ha⟩ := wordVec_ray A v f
  obtain ⟨Lb', hb⟩ := wordVec_ray A v' g
  refine ⟨max La Lb', fun η η' L₁ L₂ L₃ l₁ l₃ t ht => ?_⟩
  have ia := ha η L₁ ((le_max_left _ _).trans l₁) 0
  have ib := hb η' L₃ ((le_max_right _ _).trans l₃)
  simp only [zero_add] at ia
  have ib0 := ib 0
  simp only [zero_add] at ib0
  have hs : ∀ s, W.evolve s (W.euclidWordAt L₃ v' g η') =
      ∫ y₃ : ℝ, poissonWeight L₃ 1 y₃ • W.wordVec v' g fun j => s + y₃ * η' j := fun s => by
    unfold euclidWordAt
    rw [← ContinuousLinearMap.integral_comp_comm _ ib0]
    simp_rw [map_smul, evolve_wordVec hL]
  have hin : ∀ χ : H.carrier, ⟪χ, W.euclid t (W.euclidWordAt L₃ v' g η')⟫_ℂ =
      ∫ y₂, poissonWeight L₂ t y₂ * ∫ y₃, poissonWeight L₃ 1 y₃ *
        ⟪χ, W.wordVec v' g fun j => y₂ + y₃ * η' j⟫_ℂ := fun χ => by
    rw [euclid_of_pos A.w0 L₂ ht, ← integral_inner (integrable_poisson_evolve L₂ ht _)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only
    rw [inner_smul_right, hs, ← integral_inner (ib s)]
    simp_rw [inner_smul_right]
  set X := W.euclid t (W.euclidWordAt L₃ v' g η') with hX
  have e1 : ⟪W.euclidWordAt L₁ v f η, X⟫_ℂ =
      ∫ y₁ : ℝ, poissonWeight L₁ 1 (-y₁) * ⟪W.wordVec v f fun j => y₁ * η j, X⟫_ℂ := by
    rw [← inner_conj_symm]
    unfold euclidWordAt
    rw [← integral_inner ia, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [inner_conj_symm, inner_smul_left, conj_poissonWeight]
  rw [e1, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [neg_neg]
  rw [hin]

end Words

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem measurable_integrand (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) (f : Fin n → TestFunction) :
    Measurable fun x : Points n => T.continuation v (fun i => (time (x i) : ℂ) + ζ i)
      (spatialPoints x) * tensorTest f x :=
  (((tubeFn_continuation R v).continuous_slice hζ).mul (continuous_tensorTest f)).measurable

theorem integrable_integrand (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    Integrable fun x : Points n => T.continuation v (fun i => (time (x i) : ℂ) + ζ i)
      (spatialPoints x) * tensorTest f x := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hζ
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN δ hδ
  exact ((integrable_weight n).const_mul _).mono' (measurable_integrand R v hζ f).aestronglyMeasurable
    (ae_of_all _ (integrand_bound hB hg f))

/-- The smeared continuation is holomorphic along every complex line in the tube. -/
theorem pair_differentiableAt (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) (ζ d : Fin n → ℂ) {w₀ : ℂ}
    (h : (fun j => ζ j + w₀ * d j) ∈ orderedTube n) :
    DifferentiableAt ℂ (fun w => T.pair v f fun j => ζ j + w * d j) w₀ := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube h
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN (δ / 2) (by positivity)
  set r : ℝ := min 1 (δ / (4 * (1 + ‖d‖))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hdr : r * ‖d‖ ≤ δ / 4 := by
    calc r * ‖d‖ ≤ δ / (4 * (1 + ‖d‖)) * (1 + ‖d‖) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = δ / 4 := by field_simp
  have hgap : ∀ w ∈ Metric.ball w₀ r, ∀ i j, i < j →
      δ / 2 ≤ (ζ j + w * d j).im - (ζ i + w * d i).im := fun w hw i j hij => by
    have hk : ∀ k, |((w - w₀) * d k).im| ≤ δ / 4 := fun k => by
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (mul_le_mul hw.le (norm_le_pi_norm d k) (norm_nonneg _) hr0.le).trans hdr
    have e : ∀ k, (ζ k + w * d k).im = (ζ k + w₀ * d k).im + ((w - w₀) * d k).im := fun k => by
      rw [← add_im]; congr 1; ring
    have := hg i j hij
    rw [e, e]
    have := abs_le.mp (hk i); have := abs_le.mp (hk j)
    linarith
  unfold pair
  refine differentiableAt_integral hr0 (b := fun x => |B| * 2 ^ N *
    (1 + (‖ζ‖ + (‖w₀‖ + 1) * ‖d‖)) ^ N *
        (∏ i, decayNorm (N + (Module.finrank ℝ (Points n) + 1)) (f i)) *
        ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹) ((integrable_weight n).const_mul _)
    (fun w hw => (measurable_integrand R v (mem_tube_of_gap (by positivity) (hgap w hw))
      f).aestronglyMeasurable) (fun x => ?_) fun w hw x => ?_
  · refine DifferentiableOn.mul_const ?_ _
    refine (R.analytic v (spatialPoints x)).comp (by fun_prop) fun w hw => ?_
    exact mem_tube_of_gap (δ := δ / 2) (by positivity) fun i j hij => by simpa using hgap w hw i j hij
  · refine (integrand_bound hB (hgap w hw) f x).trans ?_
    have hw1 : ‖w‖ ≤ ‖w₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have := norm_sub_norm_le w w₀
      have := min_le_left 1 (δ / (4 * (1 + ‖d‖)))
      linarith
    have : ‖fun j => ζ j + w * d j‖ ≤ ‖ζ‖ + (‖w₀‖ + 1) * ‖d‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (norm_add_le _ _).trans (by
        rw [norm_mul]; gcongr
        · exact norm_le_pi_norm ζ i
        · exact norm_le_pi_norm d i)
    have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) =>
      decayNorm_nonneg (N + (Module.finrank ℝ (Points n) + 1)) (f i)
    gcongr

/-- The smeared continuation as a multilinear functional of the tests. -/
def pairML (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    MultilinearMap ℂ (fun _ : Fin n => TestFunction) ℂ where
  toFun f := T.pair v f ζ
  map_update_add' f j a b := by
    unfold pair
    rw [← integral_add (integrable_integrand R hP v _ hζ) (integrable_integrand R hP v _ hζ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [tensorTest_update, _root_.add_apply]; ring
  map_update_smul' f j c a := by
    unfold pair
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [tensorTest_update, _root_.smul_apply, smul_eq_mul]; ring

theorem pairML_sepCont (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) : SepCont (pairML R hP v hζ) := by
  classical
  intro f j
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hζ
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN δ hδ
  set M := N + (Module.finrank ℝ (Points n) + 1) with hM
  let K : ℝ := |B| * 2 ^ N * (1 + ‖ζ‖) ^ N * (∏ i ∈ Finset.univ \ {j}, decayNorm M (f i)) *
    ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹
  have hK : 0 ≤ K := by
    have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ \ {j}) => decayNorm_nonneg M (f i)
    have : 0 ≤ ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹ :=
      integral_nonneg fun x => by positivity
    positivity
  have hbd : ∀ u : TestFunction, ‖pairML R hP v hζ (Function.update f j u)‖ ≤ K * decayNorm M u :=
    fun u => by
    refine (norm_integral_le_of_norm_le ((integrable_weight n).const_mul _)
      (ae_of_all _ (integrand_bound hB hg _))).trans_eq ?_
    rw [integral_const_mul]
    have e : ∏ i, decayNorm M (Function.update f j u i) =
        decayNorm M u * ∏ i ∈ Finset.univ \ {j}, decayNorm M (f i) := by
      rw [← Finset.prod_update_of_mem (Finset.mem_univ j) (fun i => decayNorm M (f i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e]; ring
  exact (SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun u : TestFunction => pairML R hP v hζ (Function.update f j u))
    (fun a b => (pairML R hP v hζ).map_update_add f j a b)
    (fun c a => (pairML R hP v hζ).map_update_smul f j c a)
    ⟨Finset.Iic (M, 0), K * 2 ^ M, by positivity, fun u => (hbd u).trans_eq (by
      change K * (2 ^ M * _) = _; rw [← mul_assoc]; rfl)⟩).continuous

/-- The boundary field, rephrased for `pair`. -/
theorem pair_boundary (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag) {h : Fin n → ℝ}
    (hh : StrictMono h) (f : Fin n → TestFunction) :
    Tendsto (fun r : ℝ => T.pair v f fun i => ((r * h i : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) f)) :=
  R.boundary v h hh f

/-- Along any sequence of heights shrinking to zero, the smeared continuation is bounded on
the real edge by one polynomial. This is where uniform boundedness on Schwartz space enters. -/
theorem edge_bound (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    (f : Fin n → TestFunction) {h : Fin n → ℝ} (hh : StrictMono h) {r : ℕ → ℝ}
    (hr0 : ∀ k, 0 < r k) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ k (a : Fin n → ℝ),
      ‖T.pair v f fun i => ((r k * h i : ℝ) : ℂ) * I + a i‖ ≤ B * (1 + ‖a‖) ^ L := by
  have hmem : ∀ k, (fun i => ((r k * h i : ℝ) : ℂ) * I) ∈ orderedTube n := fun k i j hij => by
    simpa using mul_lt_mul_of_pos_left (hh hij) (hr0 k)
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
  obtain ⟨B, L, hB, hBL⟩ := translate_growth (fun k => pairML R hP v (hmem k))
    (fun k => pairML_sepCont R hP v (hmem k)) (fun f => by
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _
        ((pair_boundary R v hh f).comp hr')).exists_norm_le
      exact ⟨B, fun k => hB _ ⟨k, rfl⟩⟩) f
  refine ⟨B, L, hB, fun k a => ?_⟩
  have h1 := hBL k fun j => timeVec (a j)
  change ‖T.pair v (fun j => shift (timeVec (a j)) (f j)) _‖ ≤ _ at h1
  rw [pair_shift] at h1
  refine h1.trans ?_
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    rw [norm_timeVec]; exact norm_le_pi_norm a j

theorem edge_limit (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag)
    (f : Fin n → TestFunction) {h : Fin n → ℝ} (hh : StrictMono h) (a : Fin n → ℝ) :
    Tendsto (fun r : ℝ => T.pair v f fun i => ((r * h i : ℝ) : ℂ) * I + a i) (𝓝[>] 0)
      (𝓝 (T.vevShift v f a)) := by
  have := pair_boundary R v hh fun j => shift (timeVec (a j)) (f j)
  simp_rw [pair_shift] at this
  exact this

/-- **Iterated Poisson representation of the smeared continuation.** At purely imaginary
shifts the continuation is an integral of time-translated vacuum expectations. -/
theorem pair_eq_poisson (R : T.Sel) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) :
    ∃ L₀ : ℕ, ∀ {d₁ d₂ d₃ : Fin n → ℝ}, Monotone d₁ → Monotone d₂ → Monotone d₃ →
      ∀ L₁ L₂ L₃, L₀ ≤ L₁ → L₀ ≤ L₂ → L₀ ≤ L₃ → ∀ τ₁ τ₂ τ₃ : ℝ, 0 < τ₁ → 0 < τ₂ → 0 < τ₃ →
      StrictMono (fun j => τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j) →
      ∫ y₁, poissonWeight L₁ τ₁ y₁ * ∫ y₂, poissonWeight L₂ τ₂ y₂ * ∫ y₃, poissonWeight L₃ τ₃ y₃ *
          T.vevShift v f (fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j) =
        T.pair v f fun j => ((τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j : ℝ) : ℂ) * I := by
  let h : Fin n → ℝ := fun j => (j : ℕ)
  have hh : StrictMono h := fun i j hij => by simpa [h] using hij
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
  obtain ⟨K, LK, hK0, hK⟩ := edge_bound R hP v f hh hr0 hr
  obtain ⟨N, hN⟩ := pair_bound hP v f
  refine ⟨max LK N, fun {d₁ d₂ d₃} m₁ m₂ m₃ L₁ L₂ L₃ l₁ l₂ l₃ τ₁ τ₂ τ₃ t₁ t₂ t₃ hmono => ?_⟩
  let ζ : ℕ → Fin n → ℂ := fun k i => ((r k * h i : ℝ) : ℂ) * I
  let u : ℕ → ℂ → ℂ → ℂ → ℂ := fun k w₁ w₂ w₃ => T.pair v f (mix (ζ k) d₁ d₂ d₃ w₁ w₂ w₃)
  have him : ∀ k w₁ w₂ w₃ j, (mix (ζ k) d₁ d₂ d₃ w₁ w₂ w₃ j).im =
      r k * h j + w₁.im * d₁ j + w₂.im * d₂ j + w₃.im * d₃ j := fun k w₁ w₂ w₃ j => by
    simp [mix, ζ]
  have hsm : ∀ k (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
      StrictMono fun j => r k * h j + a * d₁ j + b * d₂ j + c * d₃ j := fun k a b c ha hb hc =>
    (((hh.const_mul (hr0 k)).add_monotone (m₁.const_mul ha)).add_monotone
      (m₂.const_mul hb)).add_monotone (m₃.const_mul hc)
  have key : Tendsto (fun k => u k (τ₁ * I) (τ₂ * I) (τ₃ * I)) atTop
      (𝓝 (∫ y₁, poissonWeight L₁ τ₁ y₁ * ∫ y₂, poissonWeight L₂ τ₂ y₂ *
        ∫ y₃, poissonWeight L₃ τ₃ y₃ *
          T.vevShift v f (fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j))) := by
    refine tendsto_triple (K := K * ((1 + ‖(0 : Fin n → ℂ)‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * 27) ^ LK)
      t₁ t₂ t₃ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k w₂ w₃ i₂ i₃
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k 0 w₂.im w₃.im le_rfl i₂ i₃) m₁
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ 0 w₂ w₃) (fun j => (d₁ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k w₁ w₃ i₁ i₃
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k w₁.im 0 w₃.im i₁ le_rfl i₃) m₂
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ w₁ 0 w₃) (fun j => (d₂ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k w₁ w₂ i₁ i₂
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k w₁.im w₂.im 0 i₁ i₂ le_rfl) m₃
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ w₁ w₂ 0) (fun j => (d₃ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k
      obtain ⟨δ, hδ, hgap⟩ := gap_of_mem_tube (ζ := ζ k) (fun i j hij => by
        simpa [ζ] using mul_lt_mul_of_pos_left (hh hij) (hr0 k))
      obtain ⟨B, hB0, hB⟩ := hN δ hδ
      refine ⟨B * ((1 + ‖ζ k‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * 27) ^ N, fun w₁ w₂ w₃ i₁ i₂ i₃ => ?_⟩
      refine (hB _ fun i j hij => ?_).trans (pow_growth (one_le_norm_add_I i₁) (one_le_norm_add_I i₂)
        (one_le_norm_add_I i₃) (by positivity) (by positivity) hB0
        (mix_growth (ζ k) d₁ d₂ d₃ i₁ i₂ i₃)
        ((le_max_right _ _).trans l₁) ((le_max_right _ _).trans l₂) ((le_max_right _ _).trans l₃))
      have h1 := hgap i j hij
      have h2 := mul_le_mul_of_nonneg_left (m₁ hij.le) i₁
      have h3 := mul_le_mul_of_nonneg_left (m₂ hij.le) i₂
      have h4 := mul_le_mul_of_nonneg_left (m₃ hij.le) i₃
      rw [him, him]
      simp only [ζ, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at h1
      linarith
    · intro k y₁ y₂ y₃
      have h1 := hK k fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j
      have h2 := mix_growth (0 : Fin n → ℂ) d₁ d₂ d₃ (w₁ := y₁) (w₂ := y₂) (w₃ := y₃)
        (by simp) (by simp) (by simp)
      have h3 : ‖fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j‖ ≤
          ‖mix (0 : Fin n → ℂ) d₁ d₂ d₃ y₁ y₂ y₃‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
          refine le_of_eq_of_le ?_ (norm_le_pi_norm _ j)
          rw [← norm_real]; congr 1; simp [mix]
      have h4 : u k y₁ y₂ y₃ = T.pair v f fun i => ((r k * h i : ℝ) : ℂ) * I +
          ((y₁ * d₁ i + y₂ * d₂ i + y₃ * d₃ i : ℝ) : ℂ) := by
        simp only [u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring
      rw [h4]
      refine h1.trans (pow_growth (one_le_norm_add_I (by simp)) (one_le_norm_add_I (by simp))
        (one_le_norm_add_I (by simp)) (by positivity) (by positivity) hK0
        ((add_le_add_right h3 1).trans h2)
        ((le_max_left _ _).trans l₁) ((le_max_left _ _).trans l₂) ((le_max_left _ _).trans l₃))
    · intro y₁ y₂ y₃
      refine ((edge_limit R v f hh fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j).comp hr').congr
        fun k => ?_
      simp only [Function.comp_apply, u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring
  refine tendsto_nhds_unique key ?_
  have hc := (pair_differentiableAt R hP v f
    (fun j => ((τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j : ℝ) : ℂ) * I) (fun j => h j * I) (w₀ := 0)
    (fun i j hij => by simpa using hmono hij)).continuousAt.tendsto
  have := hc.comp (((continuous_ofReal.tendsto 0).comp hr))
  simp only [zero_mul, add_zero] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring

/-- Every list of tags has an adjoint list. -/
theorem exists_adjointTags (R : T.Sel) {k : ℕ} (a : Fin k → T.Tag) :
    ∃ b, T.AdjointTags a b := by
  choose b hb using fun i => R.covers (T.theory.adjointLabel (T.lab (a i)))
  exact ⟨b, hb⟩

theorem inner_eq_vevShift (R : T.Sel) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) (x : Fin k → ℝ) (b : Fin m → T.Tag)
    (g : Fin m → TestFunction) (y : Fin m → ℝ) :
    ⟪T.theory.wordVec (T.lab ∘ a) f x, T.theory.wordVec (T.lab ∘ b) g y⟫_ℂ =
      T.vevShift (joinTags a' b) (joinTests f g) (Fin.append (fun i => x i.rev) y) := by
  rw [inner_wordVec R.axioms]
  unfold vevShift joinTags joinTests
  congr 1
  ext1 j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]; exact (ha i.rev).symm
  · rw [Fin.append_right, Fin.append_right]; rfl

/-- The formula at positive separation, before identifying the weights. -/
theorem inner_euclidWordAt_eq_pair (R : T.Sel) (hP : T.PolynomialTube)
    (hL : WordShift T.theory) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction)
    (b : Fin m → T.Tag) (g : Fin m → TestFunction) :
    ∃ L₀ : ℕ, ∀ {η : Fin k → ℝ}, PosTimes η → ∀ {η' : Fin m → ℝ}, PosTimes η' → ∀ L₁ L₃, L₀ ≤ L₁ → L₀ ≤ L₃ → ∀ t : ℝ, 0 ≤ t →
      ⟪T.theory.euclidWordAt L₁ (T.lab ∘ a) f η,
          T.theory.euclid t (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')⟫_ℂ =
        T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
  obtain ⟨La, h1⟩ := pair_eq_poisson R hP (joinTags a' b) (joinTests f g)
  obtain ⟨Lb, h2⟩ := inner_euclidWordAt R.axioms hL (T.lab ∘ a) f (T.lab ∘ b) g
  refine ⟨max La Lb, fun {η} hη {η'} hη' => ?_⟩
  let d₁ : Fin (k + m) → ℝ := Fin.append (fun i => -η i.rev) fun _ => 0
  let d₂ : Fin (k + m) → ℝ := Fin.append (fun _ => 0) fun _ => 1
  let d₃ : Fin (k + m) → ℝ := Fin.append (fun _ => 0) η'
  have m₁ : Monotone d₁ := append_monotone
    (fun i j h => neg_le_neg (hη.1.monotone (Fin.rev_le_rev.mpr h))) monotone_const
    fun i _ => neg_nonpos.mpr (hη.2 _).le
  have m₂ : Monotone d₂ := append_monotone monotone_const monotone_const fun _ _ => zero_le_one
  have m₃ : Monotone d₃ := append_monotone monotone_const hη'.1.monotone fun _ j => (hη'.2 j).le
  replace h1 := h1 m₁ m₂ m₃
  replace h2 := h2 η η'
  have ej : ∀ t : ℝ, (fun j => (1:ℝ) * d₁ j + t * d₂ j + 1 * d₃ j) = joinTimes η t η' := fun t => by
    ext1 j
    unfold joinTimes
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [d₁, d₂, d₃, Fin.append_left]; ring
    · simp only [d₁, d₂, d₃, Fin.append_right]; ring
  intro L₁ L₃ l₁ l₃
  have pos : ∀ t : ℝ, 0 < t →
      ⟪T.theory.euclidWordAt L₁ (T.lab ∘ a) f η,
          T.theory.euclid t (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')⟫_ℂ =
        T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
    intro t ht
    have h3 := h1 L₁ La L₃ ((le_max_left _ _).trans l₁) le_rfl ((le_max_left _ _).trans l₃)
      1 t 1 one_pos ht one_pos (by rw [ej]; exact joinTimes_strictMono hη ht.le hη')
    have e2 : (fun j => ((1 * d₁ j + t * d₂ j + 1 * d₃ j : ℝ) : ℂ) * I) =
        fun j => (joinTimes η t η' j : ℂ) * I := by
      ext1 j; rw [← ej t]
    rw [e2] at h3
    rw [h2 L₁ La L₃ ((le_max_right _ _).trans l₁) ((le_max_right _ _).trans l₃) t ht, ← h3]
    simp_rw [inner_eq_vevShift R ha]
    have e3 : ∀ y₁ y₂ y₃ : ℝ, (Fin.append (fun i : Fin k => -y₁ * η i.rev) fun j => y₂ + y₃ * η' j) =
        fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j := fun y₁ y₂ y₃ => by
      ext1 j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [d₁, d₂, d₃, Fin.append_left]; ring
      · simp only [d₁, d₂, d₃, Fin.append_right]; ring
    simp_rw [e3]
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · have l1 := tendsto_euclid_zero R.axioms.w0 (T.theory.euclidWordAt L₁ (T.lab ∘ a) f η)
      (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')
    rw [euclid_zero]
    refine tendsto_nhds_unique l1 ?_
    have hc := (pair_differentiableAt R hP (joinTags a' b) (joinTests f g)
      (fun j => (joinTimes η 0 η' j : ℂ) * I) (fun j => d₂ j * I) (w₀ := 0)
      (fun i j hij => by simpa using joinTimes_strictMono hη le_rfl hη' hij)).continuousAt.tendsto
    have h0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hc.comp h0
    simp only [zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pos t ht]
    simp only [Function.comp_apply]
    congr 1
    ext1 j
    rw [← ej t, ← ej 0]; push_cast; ring
  · exact pos t ht

/-- The weight does not matter once it is large. -/
theorem euclidWord_eq (R : T.Sel) (hP : T.PolynomialTube)
    (hL : WordShift T.theory) {k : ℕ} (a : Fin k → T.Tag) (f : Fin k → TestFunction)
    : ∃ L₀ : ℕ, ∀ {η : Fin k → ℝ}, PosTimes η → ∀ L, L₀ ≤ L →
      T.theory.euclidWordAt L (T.lab ∘ a) f η = T.theory.euclidWord (T.lab ∘ a) f η := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  obtain ⟨L₀, h⟩ := inner_euclidWordAt_eq_pair R hP hL ha f a f
  refine ⟨L₀, fun {η} hη => ?_⟩
  replace h := h hη hη
  have h' : ∀ L L', L₀ ≤ L → L₀ ≤ L' → ⟪T.theory.euclidWordAt L (T.lab ∘ a) f η,
      T.theory.euclidWordAt L' (T.lab ∘ a) f η⟫_ℂ =
        T.pair (joinTags a' a) (joinTests f f) fun j => (joinTimes η 0 η j : ℂ) * I := fun L L' l l' => by
    have := h L L' l l' 0 le_rfl
    rw [euclid_zero] at this; exact this
  have hc : ∀ L, L₀ ≤ L → T.theory.euclidWordAt L (T.lab ∘ a) f η =
      T.theory.euclidWordAt L₀ (T.lab ∘ a) f η := fun L l =>
    eq_of_inner (h' L L l l) (h' L L₀ l le_rfl) (h' L₀ L le_rfl l) (h' L₀ L₀ le_rfl le_rfl)
  have ht : Tendsto (fun L => T.theory.euclidWordAt L (T.lab ∘ a) f η) atTop
      (𝓝 (T.theory.euclidWordAt L₀ (T.lab ∘ a) f η)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop L₀).mono fun L l => (hc L l).symm)
  exact fun L l => by rw [hc L l]; exact ht.limUnder_eq.symm

/-- **Osterwalder-Schrader formula, smeared in real time.** Matrix elements of `e^{-tH}` between
continued words are the smeared continuation at the reflected and `t`-shifted heights. -/
theorem inner_euclidWord (R : T.Sel) (hP : T.PolynomialTube)
    (hL : WordShift T.theory) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    (b : Fin m → T.Tag) (g : Fin m → TestFunction) {η' : Fin m → ℝ} (hη' : PosTimes η')
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪T.theory.euclidWord (T.lab ∘ a) f η,
        T.theory.euclid t (T.theory.euclidWord (T.lab ∘ b) g η')⟫_ℂ =
      T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
  obtain ⟨La, h1⟩ := inner_euclidWordAt_eq_pair R hP hL ha f b g
  obtain ⟨Lb, h2⟩ := euclidWord_eq R hP hL a f
  obtain ⟨Lc, h3⟩ := euclidWord_eq R hP hL b g
  have := h1 hη hη' (max La (max Lb Lc)) (max La (max Lb Lc)) (le_max_left _ _) (le_max_left _ _) t ht
  rwa [h2 hη _ ((le_max_left _ _).trans (le_max_right _ _)),
    h3 hη' _ ((le_max_right _ _).trans (le_max_right _ _))] at this

end YangMills.Spectrum

#print axioms YangMills.Spectrum.inner_euclidWord
