import MassGap.SpectrumTotal

/-! # Interface M: Euclidean correlations are matrix elements of `e^{-sH}`

A word of tokens smeared with a test supported at positive increasing times creates the state
`∫ f(x) φ(x₁) ⋯ φ(xₙ) Ω dx` (`state`). Its heat function is the paired correlation
(`paired_eq`), its vacuum overlap the single one (`single_eq`), and these states are total
(`euclideanToHamiltonian`). -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex
open Euclid Hierarchy WightmanTheory
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate ContDiff

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- Configurations with positive increasing times. -/
def positive (n : ℕ) : Set (Points n) := {x | PosTimes fun i => time (x i)}

/-- The state created by unsmeared fields at the Euclidean configuration `x`. -/
def euclidState (T : Hierarchy C) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) : T.H.carrier :=
  T.pointVec a (imaginaryTimes x) (spatialPoints x)

theorem imaginary_upper {n : ℕ} {x : Points n} (hx : x ∈ positive n) :
    imaginaryTimes x ∈ upper n := by
  have e : (fun i => ((time (x i) : ℂ) * I).im) = fun i => time (x i) := by ext i; simp
  change PosTimes fun i => ((time (x i) : ℂ) * I).im
  rw [e]
  exact hx

theorem continuous_imaginary (n : ℕ) :
    Continuous fun x : Points n => (imaginaryTimes x, spatialPoints x) := by
  have := continuous_time; have := continuous_spatial
  unfold imaginaryTimes spatialPoints
  fun_prop

theorem isOpen_positive (n : ℕ) : IsOpen (positive n) := by
  have e : positive n = (fun x : Points n => imaginaryTimes x) ⁻¹' upper n := by
    ext x
    change PosTimes _ ↔ PosTimes fun i => ((time (x i) : ℂ) * I).im
    simp
  rw [e]
  exact (isOpen_upper n).preimage (continuous_fst.comp (continuous_imaginary n))

theorem continuousOn_euclidState (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) :
    ContinuousOn (euclidState T a) (positive n) := by
  let q : Points n → (Fin n → ℂ) × (Fin n → Space) := fun x => (imaginaryTimes x, spatialPoints x)
  have hq : Continuous q := continuous_imaginary n
  have hm : MapsTo q (positive n) (upper n ×ˢ univ) := fun x hx => ⟨imaginary_upper hx, mem_univ _⟩
  have hc := (continuousOn_pointVec R a).comp hq.continuousOn hm
  have e : euclidState T a = (fun p : (Fin n → ℂ) × (Fin n → Space) => T.pointVec a p.1 p.2) ∘ q := by
    ext1 x; rfl
  rw [e]
  exact hc

/-- All points moved up in time by `s`. -/
def lift (n : ℕ) (s : ℝ) : Points n := WithLp.toLp 2 fun _ => timeVec s

theorem spatial_add (x y : Spacetime) : spatial (x + y) = spatial x + spatial y := by
  ext k; rfl

theorem spatial_mirror (x : Spacetime) : spatial (mirror x) = spatial x := by
  ext k
  have : k.castSucc ≠ timeAxis := (Fin.castSucc_lt_last k).ne
  change mirror x k.castSucc = x k.castSucc
  simp [mirror, this]

/-- **Matrix elements of `e^{-sH}` between Euclidean states are correlations.** -/
theorem inner_euclidState (R : T.Sel) {n : ℕ} {a a' : Fin n → T.Tag} (ha : T.AdjointTags a a')
    {x y : Points n} (hx : x ∈ positive n) (hy : y ∈ positive n) {s : ℝ} (hs : 0 ≤ s) :
    ⟪euclidState T a x, T.theory.euclid s (euclidState T a y)⟫_ℂ =
      T.correlation (some T.selected) (joinTags a' a) (glue mirrorIso x (y + lift n s)) := by
  have ht : ∀ i, time ((y + lift n s) i) = time (y i) + s := fun i => by
    change time (y i) + time (timeVec s) = _; rw [time_timeVec]
  have hz : StrictMono fun j => time (glue mirrorIso x (y + lift n s) j) := by
    have := joinTimes_strictMono hx hs hy
    convert this using 1
    ext1 j
    unfold joinTimes
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [glue_left, Fin.append_left]; exact time_mirror _
    · rw [glue_right, Fin.append_right, ht, add_comm]
  rw [← R.phase.euclidean _ _ hz]
  refine (inner_pointVec R ha (imaginary_upper hx) _ a (imaginary_upper hy) _ hs).trans ?_
  congr 1
  · ext1 j
    unfold joinC imaginaryTimes
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [glue_left, Fin.append_left]
      change _ = ((time (mirror (x i.rev)) : ℝ) : ℂ) * I
      rw [time_mirror]; simp
    · rw [glue_right, Fin.append_right, ht]; push_cast; ring
  · ext1 j
    unfold joinS spatialPoints
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [glue_left, Fin.append_left]; exact (spatial_mirror _).symm
    · rw [glue_right, Fin.append_right, PiLp.add_apply, spatial_add]
      change _ = _ + spatial (timeVec s)
      rw [spatial_timeVec, add_zero]

theorem vacuum_euclidState (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {x : Points n}
    (hx : x ∈ positive n) : ⟪T.theory.fields.vacuum.1, euclidState T a x⟫_ℂ =
      T.correlation (some T.selected) a x :=
  (inner_vacuum_pointVec R a (imaginary_upper hx) _).trans (R.phase.euclidean a x hx.1)

/-! ## Smeared states -/

theorem mem_positive {n : ℕ} {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {x : Points n}
    (hx : x ∈ tsupport f) : x ∈ positive n := ⟨(hf x hx).2, (hf x hx).1⟩

/-- The integrand of the created state. -/
def density' (T : Hierarchy C) {n : ℕ} (a : Fin n → T.Tag) (f : WilsonFamily.SeparatedTest n)
    (x : Points n) : T.H.carrier := f x • euclidState T a x

theorem continuous_density (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag)
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) : Continuous (density' T a f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact f.contDiff.continuous.continuousAt.smul
      ((continuousOn_euclidState R a).continuousAt
        ((isOpen_positive n).mem_nhds (mem_positive hf hz)))
  · have h0 : density' T a f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
      rw [density', image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact continuousAt_const.congr h0.symm

theorem compact_density {n : ℕ} (a : Fin n → T.Tag) (f : WilsonFamily.SeparatedTest n) :
    HasCompactSupport (density' T a f) := f.hasCompactSupport.smul_right

theorem integrable_density (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag)
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) : Integrable (density' T a f) :=
  (continuous_density R a hf).integrable_of_hasCompactSupport (compact_density a f)

/-- The state created by the word `a` smeared with `f`. -/
def state (T : Hierarchy C) {n : ℕ} (a : Fin n → T.Tag) (f : WilsonFamily.SeparatedTest n) :
    T.H.carrier := ∫ x, density' T a f x

theorem single_eq (R : T.Sel) {n : ℕ} (v : Fin n → C.Token) {f : WilsonFamily.SeparatedTest n}
    (hf : PosTime f) : ⟪T.theory.fields.vacuum.1, state T (T.project ∘ v) f⟫_ℂ =
      T.single (some T.selected) v f := by
  unfold state Hierarchy.single
  rw [← integral_inner (integrable_density R _ hf)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [density', inner_smul_right]
  by_cases hx : x ∈ tsupport f
  · rw [vacuum_euclidState R _ (mem_positive hf hx)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- Pairs of configurations as one reflected and shifted configuration, without continuity. -/
theorem integral_pairs {n : ℕ} (s : ℝ) (G : Points (n + n) → ℂ) :
    ∫ p : Points n × Points n, G (glue mirrorIso p.1 (p.2 + lift n s)) = ∫ z, G z := by
  have h1 : MeasurePreserving fun p : Points n × Points n => (p.1, p.2 + lift n s) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (lift n s))
  have h2 := (measurePreserving_glue mirrorIso n n).comp h1
  have e1 : MeasurableEmbedding fun p : Points n × Points n => (p.1, p.2 + lift n s) :=
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.addRight (lift n s))).measurableEmbedding
  have e2 : MeasurableEmbedding fun p : Points n × Points n => glue mirrorIso p.1 p.2 :=
    (glueIso mirrorIso n n).toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Points n × Points n)).measurableEmbedding
  exact h2.integral_comp (e2.comp e1) G

theorem pairFun_glue {n : ℕ} (f : Points n → ℂ) (s : ℝ) (x y : Points n) :
    pairFun f s (glue mirrorIso x (y + lift n s)) = conj (f x) * f y := by
  have h1 : reflectBlock (leftBlock (glue mirrorIso x (y + lift n s))) = x := points_ext fun i => by
    change mirror (glue mirrorIso x (y + lift n s) (Fin.castAdd n i.rev)) = x i
    rw [glue_left, Fin.rev_rev]; exact mirror_mirror _
  have h2 : shiftBlock s (rightBlock (glue mirrorIso x (y + lift n s))) = y := points_ext fun i => by
    change glue mirrorIso x (y + lift n s) (Fin.natAdd n i) - timeVec s = y i
    rw [glue_right]; exact add_sub_cancel_right _ _
  rw [pairFun, h1, h2]; rfl

theorem paired_eq (R : T.Sel) (star' : C.Token → C.Token)
    (hs : ∀ v, T.lab (T.project (star' v)) = T.theory.adjointLabel (T.lab (T.project v)))
    {n : ℕ} (v : Fin n → C.Token) {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s : ℕ} :
    T.paired star' (some T.selected) v f s =
      ⟪state T (T.project ∘ v) f, T.theory.euclid s (state T (T.project ∘ v) f)⟫_ℂ := by
  have ha : T.AdjointTags (T.project ∘ v) (T.project ∘ star' ∘ v) := fun i => hs (v i)
  have et : T.project ∘ pairTokens star' v = joinTags (T.project ∘ star' ∘ v) (T.project ∘ v) := by
    ext1 j
    unfold pairTokens joinTags
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
  let Φ := density' T (T.project ∘ v) f
  have hΦ : Continuous Φ := continuous_density R _ hf
  have hi : Integrable Φ := integrable_density R _ hf
  let S := T.theory.euclid (s : ℝ)
  have hc : HasCompactSupport Φ := compact_density _ f
  have hp : Integrable fun p : Points n × Points n => ⟪Φ p.1, S (Φ p.2)⟫_ℂ := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hΦ.comp continuous_fst).inner (S.continuous.comp (hΦ.comp continuous_snd))) ?_
    refine HasCompactSupport.intro (hc.isCompact.prod hc.isCompact) fun p hp => ?_
    by_cases h1 : p.1 ∈ tsupport Φ
    · have h2 : p.2 ∉ tsupport Φ := fun h => hp ⟨h1, h⟩
      rw [image_eq_zero_of_notMem_tsupport h2, map_zero, inner_zero_right]
    · rw [image_eq_zero_of_notMem_tsupport h1, inner_zero_left]
  have h1 : ⟪state T (T.project ∘ v) f, S (state T (T.project ∘ v) f)⟫_ℂ =
      ∫ p : Points n × Points n, ⟪Φ p.1, S (Φ p.2)⟫_ℂ := by
    refine Eq.trans ?_ (integral_prod _ hp).symm
    unfold state
    rw [← inner_conj_symm, ← integral_inner hi, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [inner_conj_symm, ← S.integral_comp_comm hi, ← integral_inner (S.integrable_comp hi)]
  refine Eq.trans ?_ h1.symm
  unfold Hierarchy.paired
  rw [← integral_pairs (s : ℝ), et]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Φ, density', map_smul, inner_smul_left, inner_smul_right]
  rw [pairFun_glue]
  by_cases h1 : p.1 ∈ tsupport f
  · by_cases h2 : p.2 ∈ tsupport f
    · rw [inner_euclidState R ha (mem_positive hf h1) (mem_positive hf h2) (Nat.cast_nonneg s)]
      ring
    · rw [image_eq_zero_of_notMem_tsupport h2]; ring
  · rw [image_eq_zero_of_notMem_tsupport h1]; simp

/-- **Creation.** -/
theorem creates_state (R : T.Sel) (star' : C.Token → C.Token)
    (hs : ∀ v, T.lab (T.project (star' v)) = T.theory.adjointLabel (T.lab (T.project v)))
    {n : ℕ} (v : Fin n → C.Token) {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) :
    T.Creates star' T.selected T.theory v f (state T (T.project ∘ v) f) := by
  refine ⟨fun s _ => ?_, single_eq R v hf⟩
  rw [paired_eq R star' hs v hf, inner_euclid R.axioms.w0 (Nat.cast_nonneg s)]
  simp only [neg_mul]

/-! ## Totality -/

theorem support_ofReal {X : Type*} (h : X → ℝ) :
    Function.support (fun x => (h x : ℂ)) ⊆ Function.support h := fun x hx hx' =>
  hx (by change ((h x : ℝ) : ℂ) = 0; rw [hx', ofReal_zero])

/-- A real test function supported at positive increasing times. -/
def realTest {n : ℕ} (h : Points n → ℝ) (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h)
    (h3 : tsupport h ⊆ positive n) : WilsonFamily.SeparatedTest n where
  toFun x := (h x : ℂ)
  contDiff' := ofRealCLM.contDiff.comp h1
  hasCompactSupport' := h2.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  tsupport_subset' := (closure_mono (support_ofReal h)).trans
    (h3.trans fun _ hx _ _ hij => hx.1.injective (congrArg time hij))

theorem realTest_pos {n : ℕ} {h : Points n → ℝ} (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h)
    (h3 : tsupport h ⊆ positive n) : PosTime (realTest h h1 h2 h3) := fun x hx => by
  have : x ∈ positive n := h3 (closure_mono (support_ofReal h) hx)
  exact ⟨this.2, this.1⟩

/-- A vector orthogonal to all smeared states is orthogonal to the unsmeared ones. -/
theorem perp_euclidState (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {χ : T.H.carrier}
    (h : ∀ f : WilsonFamily.SeparatedTest n, PosTime f → ⟪χ, state T a f⟫_ℂ = 0) :
    ∀ x ∈ positive n, ⟪χ, euclidState T a x⟫_ℂ = 0 := by
  have hc : ContinuousOn (fun x => ⟪χ, euclidState T a x⟫_ℂ) (positive n) :=
    continuousOn_const.inner (continuousOn_euclidState R a)
  have hae := (isOpen_positive n).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hc.locallyIntegrableOn (isOpen_positive n).measurableSet) fun φ h1 h2 h3 => by
      have hp := realTest_pos h1 h2 h3
      have := h _ hp
      unfold state at this
      rw [← integral_inner (integrable_density R a hp)] at this
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [density', inner_smul_right]
      exact real_smul
  have := Measure.eqOn_open_of_ae_eq (μ := volume) (f := fun x => ⟪χ, euclidState T a x⟫_ℂ)
    (g := fun _ => 0) ((ae_restrict_iff' (isOpen_positive n).measurableSet).mpr hae)
    (isOpen_positive n) hc continuousOn_const
  exact this

theorem total_states (R : T.Sel) (hr : Function.Surjective T.project) {S : Set T.H.carrier}
    (hS : ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
      state T (T.project ∘ v) f ∈ S) : Dense (Submodule.span ℂ S : Set T.H.carrier) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro χ hχ
  refine eq_zero_of_perp R fun n a s η hη => ?_
  choose v hv using fun i => hr (a i)
  have ea : T.project ∘ v = a := funext hv
  have hx : pointsAt η (WithLp.toLp 2 s) ∈ positive n := by
    change PosTimes fun i => time (eventAt (η i) (s i))
    simpa only [time_eventAt] using hη
  have := perp_euclidState R a (χ := χ) (fun f hf => by
    have h1 := hS n v f hf
    rw [ea] at h1
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span h1) hχ) _ hx
  unfold euclidState at this
  convert this using 3
  · ext1 i; exact congrArg (fun t : ℝ => (t : ℂ) * I) (time_eventAt _ _).symm
  · ext1 i; exact (spatial_eventAt _ _).symm

/-- **Interface M.** In a phase with a Wightman continuation, smeared Euclidean correlations are
matrix elements of `e^{-sH}` and the states so created are total. -/
theorem euclideanToHamiltonian : EuclideanToHamiltonian := by
  intro g C T star' rec' adj χ H A W h
  have R : (T.phaseAt χ A W).Sel := h.sel rec'
  have hs : ∀ v, (T.phaseAt χ A W).lab ((T.phaseAt χ A W).project (star' v)) =
      (T.phaseAt χ A W).theory.adjointLabel
        ((T.phaseAt χ A W).lab ((T.phaseAt χ A W).project v)) := fun v => by
    refine (adj v).trans ?_
    rw [← h.commonAdjoint]; rfl
  have hc : ∀ {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
      T.Creates star' χ A v f (state (T.phaseAt χ A W) ((T.phaseAt χ A W).project ∘ v) f) :=
    fun v f hf => creates_state R star' hs v hf
  exact ⟨fun v f hf => ⟨_, hc v f hf⟩,
    total_states R rec'.represents fun n v f hf => ⟨n, v, f, hf, hc v f hf⟩⟩

end YangMills.Spectrum

#print axioms YangMills.Spectrum.euclideanToHamiltonian
