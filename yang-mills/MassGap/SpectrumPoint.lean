import MassGap.SpectrumDelta

/-! # States created by fields at points

`pointVec T a w s` is the state `φ(a₁; w₁, s₁) ⋯ φ(aₙ; wₙ, sₙ) Ω` with unsmeared fields at the
complex times `w` (positive increasing imaginary parts) and positions `s`: the limit of continued
words smeared with approximate delta functions. The matrix elements of `e^{-tH}` between these
states are values of the continuation (`inner_pointVec`), and continued words are smears of them
(`euclidWord_eq_integral`). -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open Euclid Hierarchy WightmanTheory
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

namespace Spectrum

/-- The configuration with times `re w` and positions `s`. -/
def placed {n : ℕ} (w : Fin n → ℂ) (s : Fin n → Space) : Points n :=
  WithLp.toLp 2 fun i => eventAt (w i).re (s i)

/-- Complex times whose imaginary parts are positive and increasing. -/
def upper (n : ℕ) : Set (Fin n → ℂ) := {w | PosTimes fun i => (w i).im}

/-- Reflected left times, then right times moved up by `t`. -/
def joinC {k m : ℕ} (w : Fin k → ℂ) (t : ℝ) (w' : Fin m → ℂ) : Fin (k + m) → ℂ :=
  Fin.append (fun i => conj (w i.rev)) fun j => w' j + t * I

def joinS {k m : ℕ} (s : Fin k → Space) (s' : Fin m → Space) : Fin (k + m) → Space :=
  Fin.append (fun i => s i.rev) s'

end Spectrum

variable (T) in
/-- The state created by unsmeared fields at complex times `w` and positions `s`. -/
def Hierarchy.pointVec {n : ℕ} (a : Fin n → T.Tag) (w : Fin n → ℂ) (s : Fin n → Space) :
    T.H.carrier :=
  limUnder atTop fun k : ℕ => T.theory.euclidWord (T.lab ∘ a)
    (Spectrum.peaks (fun _ => k) (Spectrum.placed w s)) fun i => (w i).im

namespace Spectrum

theorem placed_self {n : ℕ} (x : Points n) (η : Fin n → ℝ) :
    placed (fun i => (time (x i) : ℂ) + η i * I) (spatialPoints x) = x := by
  refine points_ext fun i => ?_
  change eventAt ((time (x i) : ℂ) + η i * I).re (spatial (x i)) = x i
  rw [show ((time (x i) : ℂ) + η i * I).re = time (x i) by simp, eventAt_time_spatial]

theorem im_self {n : ℕ} (τ η : Fin n → ℝ) : (fun i => ((τ i : ℂ) + η i * I).im) = η := by
  ext i; simp

theorem isOpen_upper (n : ℕ) : IsOpen (upper n) := by
  have e : upper n = (⋂ i, ⋂ j, ⋂ _ : i < j, {w : Fin n → ℂ | (w i).im < (w j).im}) ∩
      ⋂ i, {w : Fin n → ℂ | 0 < (w i).im} := by
    ext w; simp [upper, PosTimes, StrictMono]
  rw [e]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem joinC_im {k m : ℕ} (w : Fin k → ℂ) (t : ℝ) (w' : Fin m → ℂ) (j : Fin (k + m)) :
    (joinC w t w' j).im = joinTimes (fun i => (w i).im) t (fun i => (w' i).im) j := by
  unfold joinC joinTimes
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left, conj_im]
  · simp only [Fin.append_right]; simp [add_comm]

theorem joinC_mem {k m : ℕ} {w : Fin k → ℂ} (hw : w ∈ upper k) {t : ℝ} (ht : 0 ≤ t)
    {w' : Fin m → ℂ} (hw' : w' ∈ upper m) : joinC w t w' ∈ orderedTube (k + m) := by
  change StrictMono fun j => (joinC w t w' j).im
  simp_rw [joinC_im]
  exact joinTimes_strictMono hw ht hw'

/-- The slice of the continuation at a joined configuration. -/
theorem slice_glue {k m : ℕ} (w : Fin k → ℂ) (s : Fin k → Space) (t : ℝ) (w' : Fin m → ℂ)
    (s' : Fin m → Space) (c : Fin (k + m) → T.Tag) :
    T.continuation c (fun j => (time (glue (.refl ℝ _) (placed w s) (placed w' s') j) : ℂ) +
        (joinTimes (fun i => (w i).im) t (fun i => (w' i).im) j : ℂ) * I)
      (spatialPoints (glue (.refl ℝ _) (placed w s) (placed w' s'))) =
      T.continuation c (joinC w t w') (joinS s s') := by
  congr 1
  · ext1 j
    unfold joinTimes joinC
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [glue_left, Fin.append_left, Fin.append_left]
      change ((time (eventAt (w i.rev).re _) : ℝ) : ℂ) + _ = _
      rw [time_eventAt]
      apply Complex.ext <;> simp
    · rw [glue_right, Fin.append_right, Fin.append_right]
      change ((time (eventAt (w' i).re _) : ℝ) : ℂ) + _ = _
      rw [time_eventAt]
      apply Complex.ext <;> simp [add_comm]
  · ext1 j
    unfold joinS spatialPoints
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [glue_left, Fin.append_left]; exact spatial_eventAt _ _
    · rw [glue_right, Fin.append_right]; exact spatial_eventAt _ _

theorem slice_mem {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) :
    (fun j => (h j : ℂ) * I) ∈ orderedTube n := fun i j hij => by simpa using hh hij

/-! ## Existence and matrix elements -/

theorem inner_peaks_tendsto (R : T.Sel) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') {w : Fin k → ℂ} (hw : w ∈ upper k) (s : Fin k → Space)
    (b : Fin m → T.Tag) {w' : Fin m → ℂ} (hw' : w' ∈ upper m) (s' : Fin m → Space)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun p : ℕ × ℕ =>
      ⟪T.theory.euclidWord (T.lab ∘ a) (peaks (fun _ => p.1) (placed w s)) (fun i => (w i).im),
        T.theory.euclid t (T.theory.euclidWord (T.lab ∘ b) (peaks (fun _ => p.2) (placed w' s'))
          fun i => (w' i).im)⟫_ℂ) atTop
      (𝓝 (T.continuation (joinTags a' b) (joinC w t w') (joinS s s'))) := by
  simp_rw [inner_euclidWord R R.polynomialTube (wordShift R) ha _ hw b _ hw' ht, joinTests_peaks]
  have hF := tubeFn_continuation R (joinTags a' b)
  have hm := slice_mem (joinTimes_strictMono hw ht hw')
  obtain ⟨B, hB⟩ := hF.bound_slice hm
  rw [← slice_glue w s t w' s']
  refine tendsto_peaks (fun j => ?_) (hF.continuous_slice hm) (fun x => hB _ _) _
  rw [← prod_atTop_atTop_eq]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_fst
  · simp only [Fin.append_right]; exact tendsto_snd

theorem tendsto_pointVec (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {w : Fin n → ℂ}
    (hw : w ∈ upper n) (s : Fin n → Space) :
    Tendsto (fun k : ℕ => T.theory.euclidWord (T.lab ∘ a) (peaks (fun _ => k) (placed w s))
      fun i => (w i).im) atTop (𝓝 (T.pointVec a w s)) := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  have h := inner_peaks_tendsto R ha hw s a hw s le_rfl
  simp only [euclid_zero, ContinuousLinearMap.id_apply] at h
  exact (cauchySeq_of_inner h).tendsto_limUnder

/-- **Matrix elements of `e^{-tH}` between point states** are values of the continuation. -/
theorem inner_pointVec (R : T.Sel) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') {w : Fin k → ℂ} (hw : w ∈ upper k) (s : Fin k → Space)
    (b : Fin m → T.Tag) {w' : Fin m → ℂ} (hw' : w' ∈ upper m) (s' : Fin m → Space)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪T.pointVec a w s, T.theory.euclid t (T.pointVec b w' s')⟫_ℂ =
      T.continuation (joinTags a' b) (joinC w t w') (joinS s s') := by
  refine tendsto_nhds_unique ?_ (inner_peaks_tendsto R ha hw s b hw' s' ht)
  rw [← prod_atTop_atTop_eq]
  exact ((tendsto_pointVec R a hw s).comp tendsto_fst).inner
    (((T.theory.euclid t).continuous.tendsto _).comp
      ((tendsto_pointVec R b hw' s').comp tendsto_snd))

theorem inner_pointVec_zero (R : T.Sel) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') {w : Fin k → ℂ} (hw : w ∈ upper k) (s : Fin k → Space)
    (b : Fin m → T.Tag) {w' : Fin m → ℂ} (hw' : w' ∈ upper m) (s' : Fin m → Space) :
    ⟪T.pointVec a w s, T.pointVec b w' s'⟫_ℂ =
      T.continuation (joinTags a' b) (joinC w 0 w') (joinS s s') := by
  have := inner_pointVec R ha hw s b hw' s' le_rfl
  rwa [euclid_zero, ContinuousLinearMap.id_apply] at this

theorem continuous_joinC {k m : ℕ} (t : ℝ) :
    Continuous fun p : (Fin k → ℂ) × (Fin m → ℂ) => joinC p.1 t p.2 := by
  refine continuous_pi fun j => ?_
  unfold joinC
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact continuous_conj.comp (by fun_prop)
  · simp only [Fin.append_right]; fun_prop

theorem continuous_joinS {k m : ℕ} :
    Continuous fun p : (Fin k → Space) × (Fin m → Space) => joinS p.1 p.2 := by
  refine continuous_pi fun j => ?_
  unfold joinS
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

/-- Point states depend continuously on times and positions. -/
theorem continuousOn_pointVec (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) :
    ContinuousOn (fun q : (Fin n → ℂ) × (Fin n → Space) => T.pointVec a q.1 q.2)
      (upper n ×ˢ univ) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_of_inner ?_
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  have hc := (tubeFn_continuation R (joinTags a' a)).cont
  refine (hc.comp_continuous (f := fun p : ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) ×
      ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) =>
      (joinC p.1.1.1 0 p.2.1.1, joinS p.1.1.2 p.2.1.2)) ?_ fun p =>
      ⟨joinC_mem p.1.2.1 le_rfl p.2.2.1, mem_univ _⟩).congr fun p => ?_
  · have h1 : Continuous fun p : ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) ×
        ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) => (p.1.1.1, p.2.1.1) := by fun_prop
    have h2 : Continuous fun p : ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) ×
        ↥(upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) => (p.1.1.2, p.2.1.2) := by fun_prop
    exact ((continuous_joinC 0).comp h1).prodMk (continuous_joinS.comp h2)
  · exact (inner_pointVec_zero R ha p.1.2.1 _ a p.2.2.1 _).symm

/-! ## Continued words as smears of point states -/

/-- The point state at real configuration `x` and heights `η`. -/
abbrev atHeight (T : Hierarchy C) {n : ℕ} (a : Fin n → T.Tag) (η : Fin n → ℝ) (x : Points n) :
    T.H.carrier := T.pointVec a (fun i => (time (x i) : ℂ) + η i * I) (spatialPoints x)

theorem height_upper {n : ℕ} {η : Fin n → ℝ} (hη : PosTimes η) (τ : Fin n → ℝ) :
    (fun i => (τ i : ℂ) + η i * I) ∈ upper n := by
  change PosTimes fun i => ((τ i : ℂ) + η i * I).im
  rwa [im_self]

/-- The kernel of the pairing at heights `ζ`. -/
def kern (T : Hierarchy C) {n : ℕ} (c : Fin n → T.Tag) (h : Fin n → ℝ) (z : Points n) : ℂ :=
  T.continuation c (fun j => (time (z j) : ℂ) + (h j : ℂ) * I) (spatialPoints z)

theorem continuous_kern (R : T.Sel) {n : ℕ} (c : Fin n → T.Tag) {h : Fin n → ℝ} (hh : StrictMono h) :
    Continuous (kern T c h) := (tubeFn_continuation R c).continuous_slice (slice_mem hh)

theorem bound_kern (R : T.Sel) {n : ℕ} (c : Fin n → T.Tag) {h : Fin n → ℝ} (hh : StrictMono h) :
    ∃ B : ℝ, ∀ z, ‖kern T c h z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (tubeFn_continuation R c).bound_slice (slice_mem hh)
  exact ⟨B, fun z => hB (fun i => time (z i)) (spatialPoints z)⟩

theorem integrable_kern (R : T.Sel) {n : ℕ} (c : Fin n → T.Tag) {h : Fin n → ℝ} (hh : StrictMono h)
    (f : Fin n → TestFunction) : Integrable fun z => kern T c h z * tensorTest f z :=
  (tubeFn_continuation R c).integrable_slice (slice_mem hh) f

theorem inner_atHeight (R : T.Sel) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') {η : Fin k → ℝ} (hη : PosTimes η) (b : Fin m → T.Tag)
    {η' : Fin m → ℝ} (hη' : PosTimes η') (x : Points k) (y : Points m) :
    ⟪atHeight T a η x, atHeight T b η' y⟫_ℂ =
      kern T (joinTags a' b) (joinTimes η 0 η') (glue (.refl ℝ _) x y) := by
  rw [inner_pointVec_zero R ha (height_upper hη _) _ b (height_upper hη' _), ← slice_glue]
  simp only [placed_self, im_self]
  rfl

theorem tendsto_atHeight (R : T.Sel) {n : ℕ} (b : Fin n → T.Tag) {η : Fin n → ℝ}
    (hη : PosTimes η) (y : Points n) :
    Tendsto (fun k : ℕ => T.theory.euclidWord (T.lab ∘ b) (peaks (fun _ => k) y) η) atTop
      (𝓝 (atHeight T b η y)) := by
  have h := tendsto_pointVec R b (height_upper hη fun i => time (y i)) (spatialPoints y)
  simpa only [placed_self, im_self] using h

theorem continuous_atHeight (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {η : Fin n → ℝ}
    (hη : PosTimes η) : Continuous (atHeight T a η) := by
  let q : Points n → (Fin n → ℂ) × (Fin n → Space) := fun x =>
    ((fun i => (time (x i) : ℂ) + (η i : ℂ) * I), spatialPoints x)
  have h : Continuous q := continuous_shifted fun i => (η i : ℂ) * I
  have hq : ∀ x, q x ∈ (upper n ×ˢ univ : Set ((Fin n → ℂ) × (Fin n → Space))) := fun x =>
    ⟨height_upper hη fun i => time (x i), mem_univ _⟩
  have hc := (continuousOn_pointVec R a).comp_continuous h hq
  have e : atHeight T a η = fun x => T.pointVec a (q x).1 (q x).2 := by ext1 x; rfl
  rw [e]
  exact hc

theorem norm_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ : E) :
    ‖⟪ψ, ψ⟫_ℂ‖ = ‖ψ‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp

theorem bounded_atHeight (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {η : Fin n → ℝ}
    (hη : PosTimes η) : ∃ B : ℝ, ∀ x, ‖atHeight T a η x‖ ≤ B := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  obtain ⟨B, hB⟩ := bound_kern R (joinTags a' a) (joinTimes_strictMono hη le_rfl hη)
  refine ⟨√B, fun x => Real.le_sqrt_of_sq_le ?_⟩
  rw [← norm_inner_self, inner_atHeight R ha hη a hη]
  exact hB _

theorem integrable_smear (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {η : Fin n → ℝ}
    (hη : PosTimes η) (f : Fin n → TestFunction) :
    Integrable fun x => tensorTest f x • atHeight T a η x := by
  obtain ⟨B, hB⟩ := bounded_atHeight R a hη
  exact (integrable_tensorTest f).smul_bdd (C := B)
    (continuous_atHeight R a hη).aestronglyMeasurable (ae_of_all _ hB)

theorem tensorTest_join {k m : ℕ} (f : Fin k → TestFunction) (f' : Fin m → TestFunction)
    (x : Points k) (y : Points m) : tensorTest (joinTests f f') (glue (.refl ℝ _) x y) =
      conj (tensorTest f x) * tensorTest f' y := by
  unfold tensorTest joinTests
  rw [Fin.prod_univ_add, map_prod]
  simp only [Fin.append_left, Fin.append_right, glue_left, glue_right]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm fun i => conj (f i (x i))]
  exact Finset.prod_congr rfl fun i _ => conjugateTest_apply _ _

section Smear
variable (R : T.Sel) {n : ℕ} {a a' : Fin n → T.Tag} (ha : T.AdjointTags a a') {η : Fin n → ℝ}
  (hη : PosTimes η) (f : Fin n → TestFunction)

include R hη in
/-- The integrand of the pairing on pairs of configurations. -/
theorem integrable_pairs {m : ℕ} (c : Fin (n + m) → T.Tag) {η' : Fin m → ℝ} (hη' : PosTimes η')
    (f' : Fin m → TestFunction) : Integrable fun p : Points n × Points m =>
      kern T c (joinTimes η 0 η') (glue (.refl ℝ _) p.1 p.2) *
        (conj (tensorTest f p.1) * tensorTest f' p.2) := by
  have h := integrable_glue (.refl ℝ _) (integrable_kern R c
    (joinTimes_strictMono hη le_rfl hη') (joinTests f f'))
  simpa only [tensorTest_join] using h

include R ha hη in
theorem inner_word_pairs {m : ℕ} (b : Fin m → T.Tag) {η' : Fin m → ℝ} (hη' : PosTimes η')
    (f' : Fin m → TestFunction) :
    ⟪T.theory.euclidWord (T.lab ∘ a) f η, T.theory.euclidWord (T.lab ∘ b) f' η'⟫_ℂ =
      ∫ p : Points n × Points m, kern T (joinTags a' b) (joinTimes η 0 η')
        (glue (.refl ℝ _) p.1 p.2) * (conj (tensorTest f p.1) * tensorTest f' p.2) := by
  have h := inner_euclidWord R R.polynomialTube (wordShift R) ha f hη b f' hη' le_rfl
  rw [euclid_zero, ContinuousLinearMap.id_apply] at h
  rw [h]
  refine (integral_glue (.refl ℝ _) ((continuous_kern R (joinTags a' b)
    (joinTimes_strictMono hη le_rfl hη')).mul (continuous_tensorTest (joinTests f f')))).trans ?_
  exact integral_congr_ae (ae_of_all _ fun p => congrArg (kern T (joinTags a' b) (joinTimes η 0 η')
    (glue (.refl ℝ _) p.1 p.2) * ·) (tensorTest_join f f' p.1 p.2))

/-- Integrals against a bounded continuous kernel are continuous and bounded. -/
theorem continuous_partial {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ : Measure Y} {K : Y → X → ℂ} (hK : Continuous fun q : Y × X => K q.1 q.2) {B : ℝ}
    (hB : ∀ y x, ‖K y x‖ ≤ B) {φ : Y → ℂ} (hφ : Continuous φ) (hi : Integrable φ μ) :
    Continuous (fun x => ∫ y, K y x * φ y ∂μ) ∧ ∃ B', ∀ x, ‖∫ y, K y x * φ y ∂μ‖ ≤ B' := by
  have hb : ∀ x y, ‖K y x * φ y‖ ≤ B * ‖φ y‖ := fun x y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)
  refine ⟨continuous_of_dominated (fun x => ?_) (fun x => ae_of_all _ (hb x)) (hi.norm.const_mul B)
    (ae_of_all _ fun y => ?_), ∫ y, B * ‖φ y‖ ∂μ, fun x =>
      norm_integral_le_of_norm_le (hi.norm.const_mul B) (ae_of_all _ (hb x))⟩
  · exact ((hK.comp (.prodMk_left x)).mul hφ).aestronglyMeasurable
  · exact (hK.comp (.prodMk_right y)).mul continuous_const

include R ha hη in
/-- The matrix element of a continued word with a point state. -/
theorem inner_word_point {m : ℕ} (b : Fin m → T.Tag) {η' : Fin m → ℝ} (hη' : PosTimes η')
    (y : Points m) : ⟪T.theory.euclidWord (T.lab ∘ a) f η, atHeight T b η' y⟫_ℂ =
      ∫ x, kern T (joinTags a' b) (joinTimes η 0 η') (glue (.refl ℝ _) x y) *
        conj (tensorTest f x) := by
  have hm : StrictMono (joinTimes η 0 η') := joinTimes_strictMono hη le_rfl hη'
  obtain ⟨B, hB⟩ := bound_kern R (joinTags a' b) hm
  have hi : Integrable fun x => conj (tensorTest f x) :=
    (LinearIsometryEquiv.integrable_comp_iff conjLIE).mpr (integrable_tensorTest f)
  obtain ⟨hc, B', hB'⟩ := continuous_partial (μ := volume)
    (K := fun (x : Points n) (y : Points m) =>
      kern T (joinTags a' b) (joinTimes η 0 η') (glue (.refl ℝ _) x y))
    ((continuous_kern R (joinTags a' b) hm).comp (continuous_glue _ _ _)) (fun _ _ => hB _)
    (continuous_conj.comp (continuous_tensorTest f)) hi
  have h1 : Tendsto (fun k : ℕ => ⟪T.theory.euclidWord (T.lab ∘ a) f η,
      T.theory.euclidWord (T.lab ∘ b) (peaks (fun _ => k) y) η'⟫_ℂ) atTop
      (𝓝 ⟪T.theory.euclidWord (T.lab ∘ a) f η, atHeight T b η' y⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_atHeight R b hη' y)
  refine tendsto_nhds_unique h1 ?_
  have h2 := tendsto_peaks (l := atTop) (κ := fun (k : ℕ) (_ : Fin m) => k) (fun _ => tendsto_id) hc
    hB' y
  refine h2.congr fun k => ?_
  rw [inner_word_pairs R ha hη f b hη']
  refine Eq.trans ?_ (integral_prod_symm _ (integrable_pairs R hη f (joinTags a' b) hη' _)).symm
  refine integral_congr_ae (ae_of_all _ fun y' => ?_)
  refine (integral_mul_const _ _).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)

include R hη in
/-- **A continued word is the smear of point states.** -/
theorem euclidWord_eq_integral : T.theory.euclidWord (T.lab ∘ a) f η =
    ∫ x, tensorTest f x • atHeight T a η x := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  have hi := integrable_smear R a hη f
  have hp := integrable_pairs R hη f (joinTags a' a) hη f
  have h1 := inner_word_pairs R ha hη f a hη f
  set E := T.theory.euclidWord (T.lab ∘ a) f η
  set J := ∫ x, tensorTest f x • atHeight T a η x
  have h2 : ⟪E, J⟫_ℂ = ⟪E, E⟫_ℂ := by
    rw [h1, ← integral_inner hi]
    refine Eq.trans ?_ (integral_prod_symm _ hp).symm
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_smul_right]
    rw [inner_word_point R ha hη f a hη, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h3 : ⟪J, E⟫_ℂ = ⟪E, E⟫_ℂ := by
    rw [← inner_conj_symm, h2, inner_conj_symm]
  refine eq_of_inner rfl h2 h3 ?_
  rw [h1]
  refine Eq.trans ?_ (integral_prod _ hp).symm
  have h4 : ∀ x, ⟪atHeight T a η x, J⟫_ℂ = ∫ y, kern T (joinTags a' a) (joinTimes η 0 η)
      (glue (.refl ℝ _) x y) * tensorTest f y := fun x => by
    rw [← integral_inner hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_smul_right]
    rw [inner_atHeight R ha hη a hη]; ring
  rw [← inner_conj_symm, ← integral_inner hi, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [inner_smul_right, map_mul, inner_conj_symm, h4, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

end Smear
end Spectrum
end YangMills

#print axioms YangMills.Spectrum.euclidWord_eq_integral
