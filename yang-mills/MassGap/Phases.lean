import ChallengeSpec

/-! From the unselected (mixed) correlations to the selected phase.

Write `S_i` for `T.correlation (some i)`, `S` for `T.correlation none`, `μ` for the phase
measure. For a word `F = (a, x)` let `θF` be its reflected copy with labels changed by a map
`σ` (in applications the adjoint), and `F_t` its translate by `t` in time.

* `phase_eq_of_varianceControlled`: if `S(θF F_t) - S(θF) S(F) → 0`, `S(θF) = conj S(F)` and
  `VarianceControlled` holds, then `S_i(F) = S(F)` for every phase `i`.
* `varianceControlled_iff`: given the first two facts, `VarianceControlled` is also necessary.
* `VarianceControlled` is not a consequence of `Hierarchy.Properties`. `properties_rephase`
  replaces the phases of any `T` by three others, one of them zero, and keeps every property.
  This keeps `S` and `S_selected`, so it does not decide whether `S_selected = S` could be
  reached by an argument that avoids the other phases.
* `VarianceControlled` follows from phase positivity (`varianceControlled_of_os`), from
  clustering of almost every phase with a lower bound (`varianceControlled_of_phaseClusters`),
  or from the factorized limit that later versions of the specification state
  (`varianceControlled_of_tendsto`).
* `connected_eq`, `connected_bound`: the connected correlations of every phase, hence of the
  selected one, equal the unselected ones and obey the same exponential bound.

The variance argument is credited to D. Bhattacharjee et al., 4Y-M, through the public
repository JoseClaudioSJr/yang-mills-mass-gap-lean (MIT), commit 2c29c74, files
`bridge/SeedBridge/SinglePhase.lean` and `SPPhase.lean`. No code was copied. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Phases
open MeasureTheory Filter Set Function
open scoped Topology ComplexConjugate

/-! ## The variance argument -/

section Core
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem integrable_of_continuous {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_normSq_sub {m : X → ℂ} (hm : Continuous m) :
    ∫ i, ‖m i - ∫ j, m j ∂μ‖ ^ 2 ∂μ = ∫ i, ‖m i‖ ^ 2 ∂μ - ‖∫ j, m j ∂μ‖ ^ 2 := by
  set c := ∫ j, m j ∂μ with hc
  have e : ∀ i, ‖m i - c‖ ^ 2 = ‖m i‖ ^ 2 - 2 * (conj c * m i).re + ‖c‖ ^ 2 := fun i => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : Integrable (fun i => ‖m i‖ ^ 2) μ := integrable_of_continuous μ (by fun_prop)
  have h2 : Integrable (fun i => 2 * (conj c * m i).re) μ :=
    integrable_of_continuous μ (by fun_prop)
  have h3 : ∫ i, (conj c * m i).re ∂μ = ‖c‖ ^ 2 := by
    have h := integral_re (𝕜 := ℂ) ((integrable_of_continuous μ hm).const_mul (conj c))
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul, ← hc, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [e]
  have h4 := integral_add (h1.sub h2) (integrable_const (‖c‖ ^ 2))
  simp only [Pi.sub_apply] at h4
  rw [h4, integral_sub h1 h2, integral_const_mul, h3]
  simp
  ring

/-- Zero variance, continuity and full support give a constant. -/
theorem eq_integral_of_variance_le [μ.IsOpenPosMeasure] {m : X → ℂ} (hm : Continuous m)
    (h : ∫ i, ‖m i‖ ^ 2 ∂μ ≤ ‖∫ j, m j ∂μ‖ ^ 2) (i : X) : m i = ∫ j, m j ∂μ := by
  have hc : Continuous fun i => ‖m i - ∫ j, m j ∂μ‖ ^ 2 := by fun_prop
  have h0 : ∫ i, ‖m i - ∫ j, m j ∂μ‖ ^ 2 ∂μ = 0 :=
    le_antisymm (by rw [integral_normSq_sub μ hm]; linarith)
      (integral_nonneg fun _ => by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
    (integrable_of_continuous μ hc)).1 h0
  have := congrFun ((hc.ae_eq_iff_eq μ continuous_zero).1 hae) i
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

end Core

/-! ## Words, reflection and translation -/

/-- Time reflection. -/
def reflect (y : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then -y i else y i

/-- Translation by `t` in time. -/
def shift (t : ℝ) (y : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then y i + t else y i

def reflectAll {n : ℕ} (x : Points n) : Points n := WithLp.toLp 2 fun j => reflect (x j)
def shiftAll {n : ℕ} (t : ℝ) (x : Points n) : Points n := WithLp.toLp 2 fun j => shift t (x j)

/-- The points of `θF F_t`. -/
def pairPoints {n : ℕ} (x : Points n) (t : ℝ) : Points (n + n) :=
  WithLp.toLp 2 (Fin.append (reflectAll x).ofLp (shiftAll t x).ofLp)

@[simp] theorem time_reflect (y : Spacetime) : time (reflect y) = -time y := by
  simp [time, reflect]
@[simp] theorem time_shift (t : ℝ) (y : Spacetime) : time (shift t y) = time y + t := by
  simp [time, shift]

theorem reflect_injective : Injective reflect := fun y z h => by
  ext i
  have := congrArg (fun v : Spacetime => v i) h
  by_cases hi : i = timeAxis <;> simpa [reflect, hi] using this

theorem shift_injective (t : ℝ) : Injective (shift t) := fun y z h => by
  ext i
  have := congrArg (fun v : Spacetime => v i) h
  by_cases hi : i = timeAxis <;> simpa [shift, hi] using this

theorem reflectAll_separated {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) :
    reflectAll x ∈ WilsonFamily.separated n := reflect_injective.comp hx

theorem shiftAll_separated {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) (t : ℝ) :
    shiftAll t x ∈ WilsonFamily.separated n := (shift_injective t).comp hx

theorem pairPoints_separated {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) {t : ℝ}
    (ht : ∀ j k, -time (x j) - time (x k) < t) :
    pairPoints x t ∈ WilsonFamily.separated (n + n) := by
  have key : ∀ j k, reflect (x j) ≠ shift t (x k) := fun j k h => by
    have := congrArg time h
    rw [time_reflect, time_shift] at this
    linarith [ht j k]
  show Injective (Fin.append (reflectAll x).ofLp (shiftAll t x).ofLp)
  intro p q
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro h
  · rw [reflectAll_separated hx h]
  · exact absurd h (key j k)
  · exact absurd h.symm (key k j)
  · rw [shiftAll_separated hx t h]

theorem eventually_far {n : ℕ} (x : Points n) :
    ∀ᶠ t : ℝ in atTop, ∀ j k, -time (x j) - time (x k) < t :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_gt_atTop _

theorem eventually_pairPoints_separated {n : ℕ} {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) :
    ∀ᶠ t : ℝ in atTop, pairPoints x t ∈ WilsonFamily.separated (n + n) :=
  (eventually_far x).mono fun _ => pairPoints_separated hx

theorem pairPoints_eq_shift {n : ℕ} (x : Points n) (t : ℝ) :
    pairPoints x t = shiftAll (t / 2) (pairPoints (shiftAll (t / 2) x) 0) := by
  ext p i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p <;>
    by_cases hi : i = timeAxis <;>
    simp only [pairPoints, shiftAll, reflectAll, shift, reflect, Fin.append_left,
      Fin.append_right, hi, if_true, if_false] <;> ring

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (σ : T.Tag → T.Tag)

/-- `⟨θF F_t⟩` in the state `s`. -/
def pairCorr (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (t : ℝ) : ℂ :=
  T.correlation s (Fin.append (σ ∘ a) a) (pairPoints x t)

/-- `⟨θF⟩` in the state `s`. -/
def reflCorr (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) : ℂ :=
  T.correlation s (σ ∘ a) (reflectAll x)

/-- The connected correlation `⟨θF F_t⟩ - ⟨θF⟩⟨F⟩`. -/
def connected (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (t : ℝ) : ℂ :=
  pairCorr T σ s a x t - reflCorr T σ s a x * T.correlation s a x

/-- The word `F` decorrelates from its reflected copy in the state `s`. -/
def Clusters (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) : Prop :=
  Tendsto (connected T σ s a x) atTop (𝓝 0)

/-- `⟨θF⟩ = conj ⟨F⟩` in the state `s`. -/
def Hermitian (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n) : Prop :=
  reflCorr T σ s a x = conj (T.correlation s a x)

/-- THE EXTRA HYPOTHESIS. The mean over phases of `|⟨F⟩_i|²` is at most `Re ⟨θF F_t⟩`, up to
any error, at arbitrarily large times. `Properties` does not contain or imply it. -/
def VarianceControlled {n : ℕ} (a : Fin n → T.Tag) (x : Points n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ in atTop,
    ∫ i, ‖T.correlation (some i) a x‖ ^ 2 ∂T.phaseMeasure ≤ (pairCorr T σ none a x t).re + ε

variable {T σ}

/-! ## A single phase, one word at a time -/

/-- Uses: `mixture`, `characterContinuity`, `normalized`, `fullSupport`; clustering and
hermiticity of the *unselected* state only; and `VarianceControlled`. -/
theorem phase_eq_of_varianceControlled (hR : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag}
    {x : Points n} (hx : x ∈ WilsonFamily.separated n) (hC : Clusters T σ none a x)
    (hH : Hermitian T σ none a x) (hV : VarianceControlled T σ a x) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  haveI := hR.normalized
  haveI := hR.fullSupport
  rw [← hR.mixture a x hx]
  refine eq_integral_of_variance_le T.phaseMeasure (hR.characterContinuity a x hx) ?_ i
  rw [hR.mixture a x hx]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsmall : ∀ᶠ t in atTop, ‖connected T σ none a x t‖ < ε / 2 := by
    simpa using hC.norm.eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨t, h1, h2⟩ := ((hV (ε / 2) (half_pos hε)).and_eventually hsmall).exists
  have h3 : (pairCorr T σ none a x t).re =
      (connected T σ none a x t).re + ‖T.correlation none a x‖ ^ 2 := by
    have : pairCorr T σ none a x t =
        connected T σ none a x t + ((‖T.correlation none a x‖ ^ 2 : ℝ) : ℂ) := by
      rw [connected, show reflCorr T σ none a x = _ from hH, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      ring
    rw [this, Complex.add_re, Complex.ofReal_re]
  have h4 := (Complex.re_le_norm (connected T σ none a x t)).trans h2.le
  linarith

/-- For a clustering hermitian unselected state, the extra hypothesis is exactly the
conclusion, so nothing weaker would do. -/
theorem varianceControlled_iff (hR : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag}
    {x : Points n} (hx : x ∈ WilsonFamily.separated n) (hC : Clusters T σ none a x)
    (hH : Hermitian T σ none a x) : VarianceControlled T σ a x ↔
      ∀ i, T.correlation (some i) a x = T.correlation none a x := by
  refine ⟨phase_eq_of_varianceControlled hR hx hC hH, fun h ε hε => ?_⟩
  haveI := hR.normalized
  have hsmall : ∀ᶠ t in atTop, ‖connected T σ none a x t‖ < ε := by
    simpa using hC.norm.eventually_lt_const (by simpa using hε)
  refine (hsmall.mono fun t ht => ?_).frequently
  simp only [h, integral_const, probReal_univ, one_smul]
  have e : ((‖T.correlation none a x‖ ^ 2 : ℝ) : ℂ) =
      pairCorr T σ none a x t - connected T σ none a x t := by
    rw [connected, show reflCorr T σ none a x = _ from hH, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    ring
  have e2 := congrArg Complex.re e
  rw [Complex.ofReal_re, Complex.sub_re] at e2
  have := (abs_le.1 ((Complex.abs_re_le_norm (connected T σ none a x t)).trans ht.le)).1
  linarith

/-! ## All words: the selected phase is the unselected state -/

/-- What is asked of the unselected state and of the phases, for every separated word. -/
structure SinglePhaseInput (T : Hierarchy C) (σ : T.Tag → T.Tag) : Prop where
  clusters {n : ℕ} (a : Fin n → T.Tag) (x : Points n) :
    x ∈ WilsonFamily.separated n → Clusters T σ none a x
  hermitian {n : ℕ} (a : Fin n → T.Tag) (x : Points n) :
    x ∈ WilsonFamily.separated n → Hermitian T σ none a x
  variance {n : ℕ} (a : Fin n → T.Tag) (x : Points n) :
    x ∈ WilsonFamily.separated n → VarianceControlled T σ a x

theorem phase_eq (hR : T.Reconstructed) (h : SinglePhaseInput T σ) {n : ℕ} (a : Fin n → T.Tag)
    (x : Points n) (hx : x ∈ WilsonFamily.separated n) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x :=
  phase_eq_of_varianceControlled hR hx (h.clusters a x hx) (h.hermitian a x hx)
    (h.variance a x hx) i

theorem selected_eq_unselected (hR : T.Reconstructed) (h : SinglePhaseInput T σ) {n : ℕ}
    (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    T.correlation (some T.selected) a x = T.correlation none a x :=
  phase_eq hR h a x hx T.selected

/-- The selected phase is then itself the limit of the Wilson lattice moments. -/
theorem converges_selected {order : ℕ → ℕ} (hP : T.Properties order)
    (h : SinglePhaseInput T σ) :
    C.Converges order (fun v => T.correlation (some T.selected) (T.project ∘ v)) := by
  intro n v t
  obtain ⟨h1, row, h2, h3⟩ := hP.wilson n v t
  refine ⟨h1, row, h2, ?_⟩
  have e : ∫ x, t x * T.correlation (some T.selected) (T.project ∘ v) x =
      ∫ x, t x * T.correlation none (T.project ∘ v) x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ WilsonFamily.separated n
    · simp only [selected_eq_unselected hP.reconstruction h _ x hx]
    · have : t x = 0 := by
        by_contra hne
        exact hx (t.tsupport_subset (subset_tsupport _ hne))
      simp [this]
  simpa only [e] using h3

/-! ## Transfer of the exponential bound -/

/-- Whenever the points of `θF F_t` are distinct, every phase has the unselected connected
correlation. The equality is exact because `θF F_t` is itself a word. -/
theorem connected_eq (hR : T.Reconstructed) (h : SinglePhaseInput T σ) {n : ℕ}
    (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) {t : ℝ}
    (ht : pairPoints x t ∈ WilsonFamily.separated (n + n)) (i : T.Character) :
    connected T σ (some i) a x t = connected T σ none a x t := by
  simp only [connected, pairCorr, reflCorr, phase_eq hR h _ _ ht i,
    phase_eq hR h _ _ (reflectAll_separated hx) i, phase_eq hR h _ _ hx i]

/-- An exponential bound on the unselected connected correlation of every separated word. The
constant and the starting time may depend on the word; the rate does not. -/
def ExponentialClustering (T : Hierarchy C) (σ : T.Tag → T.Tag) (Δ : ℝ) : Prop :=
  ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
    ∃ A : ℝ, ∀ᶠ t in atTop, ‖connected T σ none a x t‖ ≤ A * Real.exp (-(Δ * t))

theorem clusters_of_bound {s : Option T.Character} {n : ℕ} {a : Fin n → T.Tag} {x : Points n}
    {Δ A : ℝ} (hΔ : 0 < Δ)
    (h : ∀ᶠ t in atTop, ‖connected T σ s a x t‖ ≤ A * Real.exp (-(Δ * t))) :
    Clusters T σ s a x := by
  refine squeeze_zero_norm' h ?_
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hΔ)).const_mul A

theorem ExponentialClustering.input {Δ : ℝ} (hΔ : 0 < Δ) (hE : ExponentialClustering T σ Δ)
    (hH : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      Hermitian T σ none a x)
    (hV : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      VarianceControlled T σ a x) : SinglePhaseInput T σ where
  clusters a x hx := by
    obtain ⟨A, hA⟩ := hE a x hx
    exact clusters_of_bound hΔ hA
  hermitian := hH
  variance := hV

/-- Same rate and same constant, at each time where the unselected bound holds. -/
theorem connected_bound (hR : T.Reconstructed) (h : SinglePhaseInput T σ) {n : ℕ}
    (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) {Δ A : ℝ}
    (hb : ∀ᶠ t in atTop, ‖connected T σ none a x t‖ ≤ A * Real.exp (-(Δ * t)))
    (i : T.Character) :
    ∀ᶠ t in atTop, ‖connected T σ (some i) a x t‖ ≤ A * Real.exp (-(Δ * t)) := by
  filter_upwards [hb, eventually_pairPoints_separated hx] with t h1 h2
  rwa [connected_eq hR h a x hx h2 i]

/-! ## Where the extra hypothesis can come from -/

theorem integrable_corr (hR : T.Reconstructed) {n : ℕ} (a : Fin n → T.Tag) {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) :
    Integrable (fun i => T.correlation (some i) a x) T.phaseMeasure := by
  haveI := hR.normalized
  exact integrable_of_continuous _ (hR.characterContinuity a x hx)

theorem integrable_normSq (hR : T.Reconstructed) {n : ℕ} (a : Fin n → T.Tag) {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) :
    Integrable (fun i => ‖T.correlation (some i) a x‖ ^ 2) T.phaseMeasure := by
  haveI := hR.normalized
  exact integrable_of_continuous _ ((hR.characterContinuity a x hx).norm.pow 2)

theorem integral_re_corr (hR : T.Reconstructed) {n : ℕ} (a : Fin n → T.Tag) {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) :
    ∫ i, (T.correlation (some i) a x).re ∂T.phaseMeasure = (T.correlation none a x).re := by
  have h := integral_re (𝕜 := ℂ) (integrable_corr hR a hx)
  simp only [RCLike.re_to_complex] at h
  rw [h, hR.mixture a x hx]

theorem hermitian_none (hR : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag} {x : Points n}
    (hx : x ∈ WilsonFamily.separated n)
    (h : ∀ᵐ i ∂T.phaseMeasure, Hermitian T σ (some i) a x) : Hermitian T σ none a x := by
  unfold Hermitian reflCorr
  rw [← hR.mixture _ _ (reflectAll_separated hx), ← hR.mixture a x hx, ← integral_conj]
  exact integral_congr_ae h

/-- Pointwise source: `|⟨F⟩_i|² ≤ Re ⟨θF F_t⟩_i + ε` for almost every phase. -/
theorem varianceControlled_of_pointwise (hR : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag}
    {x : Points n} (hx : x ∈ WilsonFamily.separated n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ in atTop, ∀ᵐ i ∂T.phaseMeasure,
      ‖T.correlation (some i) a x‖ ^ 2 ≤ (pairCorr T σ (some i) a x t).re + ε) :
    VarianceControlled T σ a x := by
  haveI := hR.normalized
  intro ε hε
  refine ((h ε hε).and_eventually (eventually_pairPoints_separated hx)).mono ?_
  rintro t ⟨h1, h2⟩
  have hi : Integrable (fun i => (pairCorr T σ (some i) a x t).re) T.phaseMeasure :=
    (integrable_corr hR _ h2).re
  refine (integral_mono_ae (integrable_normSq hR a hx) (hi.add (integrable_const ε)) h1).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const ε)]
  simp only [integral_const, probReal_univ, one_smul]
  exact (congrArg (· + ε) (integral_re_corr hR _ h2)).le

/-- The two-term part of reflection positivity for one phase, with the normalization and time
translation invariance it needs. `Properties` states none of these for a phase. -/
structure PhasePositive (T : Hierarchy C) (σ : T.Tag → T.Tag) (i : T.Character) : Prop where
  normalized (a : Fin 0 → T.Tag) (x : Points 0) : T.correlation (some i) a x = 1
  translation {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (t : ℝ) :
    x ∈ WilsonFamily.separated n →
      T.correlation (some i) a (shiftAll t x) = T.correlation (some i) a x
  /-- `⟨θ(c + F) (c + F)⟩ ≥ 0` for `F` supported at positive times. -/
  positive {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (c : ℂ) :
    x ∈ WilsonFamily.separated n → (∀ j, 0 < time (x j)) →
      let q := conj c * c * T.correlation (some i) Fin.elim0 0 +
        conj c * T.correlation (some i) a x + c * reflCorr T σ (some i) a x +
          pairCorr T σ (some i) a x 0
      0 ≤ q.re ∧ q.im = 0

/-- Linear algebra: a positive two-term form is hermitian and obeys Cauchy–Schwarz. -/
theorem two_term {m m' q : ℂ}
    (h : ∀ c : ℂ, 0 ≤ (conj c * c * 1 + conj c * m + c * m' + q).re ∧
      (conj c * c * 1 + conj c * m + c * m' + q).im = 0) :
    m' = conj m ∧ ‖m‖ ^ 2 ≤ q.re := by
  have h0 := (h 0).2
  have h1 := (h 1).2
  have h2 := (h Complex.I).2
  have h3 := (h (-m)).1
  simp at h0 h1 h2
  have hm : m' = conj m := by
    apply Complex.ext <;> simp <;> linarith
  refine ⟨hm, ?_⟩
  rw [hm] at h3
  simp at h3
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith

theorem reflectAll_shiftAll {n : ℕ} (x : Points n) (t : ℝ) :
    reflectAll x = shiftAll t (reflectAll (shiftAll t x)) := by
  ext j i
  by_cases hi : i = timeAxis <;> simp [shiftAll, reflectAll, shift, reflect, hi]

theorem PhasePositive.bound {i : T.Character} (h : PhasePositive T σ i) {n : ℕ}
    (a : Fin n → T.Tag) {x : Points n} (hx : x ∈ WilsonFamily.separated n) {t : ℝ}
    (ht : ∀ j, -2 * time (x j) < t) :
    Hermitian T σ (some i) a x ∧
      ‖T.correlation (some i) a x‖ ^ 2 ≤ (pairCorr T σ (some i) a x t).re := by
  have hy := shiftAll_separated hx (t / 2)
  have hpos : ∀ j, 0 < time (shiftAll (t / 2) x j) := fun j => by
    show 0 < time (shift (t / 2) (x j))
    rw [time_shift]; linarith [ht j]
  have hpair : pairPoints (shiftAll (t / 2) x) 0 ∈ WilsonFamily.separated (n + n) :=
    pairPoints_separated hy fun j k => by linarith [hpos j, hpos k]
  have e1 := h.translation a x (t / 2) hx
  have e2 : reflCorr T σ (some i) a (shiftAll (t / 2) x) = reflCorr T σ (some i) a x := by
    unfold reflCorr
    rw [reflectAll_shiftAll x (t / 2), h.translation _ _ _ (reflectAll_separated hy)]
  have e3 : pairCorr T σ (some i) a (shiftAll (t / 2) x) 0 = pairCorr T σ (some i) a x t := by
    unfold pairCorr
    rw [pairPoints_eq_shift x t, h.translation _ _ _ hpair]
  have key := two_term (m := T.correlation (some i) a x) (m' := reflCorr T σ (some i) a x)
    (q := pairCorr T σ (some i) a x t) fun c => by
      have := h.positive a _ c hy hpos
      simpa only [h.normalized, e1, e2, e3] using this
  exact key

/-- Phase positivity supplies both the extra hypothesis and hermiticity. -/
theorem varianceControlled_of_os (hR : T.Reconstructed)
    (h : ∀ᵐ i ∂T.phaseMeasure, PhasePositive T σ i) {n : ℕ} (a : Fin n → T.Tag) {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) :
    VarianceControlled T σ a x ∧ Hermitian T σ none a x := by
  have hfar : ∀ᶠ t : ℝ in atTop, ∀ j, -2 * time (x j) < t :=
    eventually_all.2 fun _ => eventually_gt_atTop _
  obtain ⟨t₀, ht₀⟩ := hfar.exists
  refine ⟨varianceControlled_of_pointwise hR hx fun ε hε => (hfar.mono fun t ht => ?_).frequently,
    hermitian_none hR hx (h.mono fun i hi => (hi.bound a hx ht₀).1)⟩
  filter_upwards [h] with i hi
  linarith [(hi.bound a hx ht).2]

/-- Clustering of the unselected state and positivity of almost every phase: one phase. -/
theorem SinglePhaseInput.of_positive (hR : T.Reconstructed)
    (hC : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      Clusters T σ none a x)
    (h : ∀ᵐ i ∂T.phaseMeasure, PhasePositive T σ i) : SinglePhaseInput T σ where
  clusters := hC
  hermitian a _ hx := (varianceControlled_of_os hR h a hx).2
  variance a _ hx := (varianceControlled_of_os hR h a hx).1

/-- Main result in physical form: an unselected exponential bound passes to the selected phase
when almost every phase is positive. -/
theorem selected_bound_of_positive (hR : T.Reconstructed) {Δ : ℝ} (hΔ : 0 < Δ)
    (hE : ExponentialClustering T σ Δ) (h : ∀ᵐ i ∂T.phaseMeasure, PhasePositive T σ i)
    {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    T.correlation (some T.selected) a x = T.correlation none a x ∧
    ∃ A : ℝ, ∀ᶠ t in atTop,
      ‖connected T σ none a x t‖ ≤ A * Real.exp (-(Δ * t)) ∧
      ‖connected T σ (some T.selected) a x t‖ ≤ A * Real.exp (-(Δ * t)) := by
  have hI := hE.input hΔ (fun a _ hx => (varianceControlled_of_os hR h a hx).2)
    (fun a _ hx => (varianceControlled_of_os hR h a hx).1)
  obtain ⟨A, hA⟩ := hE a x hx
  exact ⟨selected_eq_unselected hR hI a x hx, A,
    hA.and (connected_bound hR hI a x hx hA T.selected)⟩

/-- The later upstream specification states this limit (its field `trains`). It is the
integrated form of phase clustering, and here it has to be assumed. -/
theorem varianceControlled_of_tendsto {n : ℕ} {a : Fin n → T.Tag}
    {x : Points n}
    (h : Tendsto (pairCorr T σ none a x) atTop
      (𝓝 (∫ i, conj (T.correlation (some i) a x) * T.correlation (some i) a x
        ∂T.phaseMeasure))) : VarianceControlled T σ a x := by
  intro ε hε
  have e : ∫ i, conj (T.correlation (some i) a x) * T.correlation (some i) a x ∂T.phaseMeasure
      = ((∫ i, ‖T.correlation (some i) a x‖ ^ 2 ∂T.phaseMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun i => ?_)
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h2
  refine ((h2.eventually_const_lt (sub_lt_self _ hε)).mono fun t ht => ?_).frequently
  simp only [comp_apply] at ht
  linarith

/-- Clustering of almost every phase is enough if `Re ⟨θF F_t⟩_i` has a lower bound uniform in
the phase (Fatou). -/
theorem varianceControlled_of_phaseClusters (hR : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag}
    {x : Points n} (hx : x ∈ WilsonFamily.separated n)
    (hC : ∀ᵐ i ∂T.phaseMeasure, Clusters T σ (some i) a x)
    (hH : ∀ᵐ i ∂T.phaseMeasure, Hermitian T σ (some i) a x) {B : ℝ}
    (hB : ∀ᶠ t : ℝ in atTop, ∀ᵐ i ∂T.phaseMeasure, -B ≤ (pairCorr T σ (some i) a x t).re) :
    VarianceControlled T σ a x := by
  haveI := hR.normalized
  intro ε hε
  by_contra hcon
  rw [not_frequently] at hcon
  set V := ∫ i, ‖T.correlation (some i) a x‖ ^ 2 ∂T.phaseMeasure with hVdef
  have hV0 : 0 ≤ V := integral_nonneg fun _ => by positivity
  set B' := |B| + ε with hB'
  have hBB : B ≤ B' := (le_abs_self B).trans (by linarith)
  have hB0 : 0 < B' := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hcon.and hB).and (eventually_pairPoints_separated hx))
  have hs : ∀ k : ℕ, N ≤ N + (k : ℝ) := fun k => by linarith [k.cast_nonneg (α := ℝ)]
  set f : ℕ → T.Character → ENNReal := fun k i =>
    ENNReal.ofReal ((pairCorr T σ (some i) a x (N + k)).re + B') with hf
  have hcont : ∀ k : ℕ, Continuous fun i => (pairCorr T σ (some i) a x (N + k)).re + B' :=
    fun k => (Complex.continuous_re.comp (hR.characterContinuity _ _ (hN _ (hs k)).2)).add
      continuous_const
  have hlim : ∀ᵐ i ∂T.phaseMeasure, liminf (fun k => f k i) atTop =
      ENNReal.ofReal (‖T.correlation (some i) a x‖ ^ 2 + B') := by
    filter_upwards [hC, hH] with i hi1 hi2
    have h1 : Tendsto (pairCorr T σ (some i) a x) atTop
        (𝓝 ((‖T.correlation (some i) a x‖ ^ 2 : ℝ) : ℂ)) := by
      have := hi1.add_const (reflCorr T σ (some i) a x * T.correlation (some i) a x)
      rw [zero_add] at this
      simp only [connected, sub_add_cancel] at this
      rwa [show reflCorr T σ (some i) a x = _ from hi2, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq] at this
    have h2 : Tendsto (fun k : ℕ => N + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h3 := ((Complex.continuous_re.tendsto _).comp (h1.comp h2)).add_const B'
    rw [Complex.ofReal_re] at h3
    exact ((ENNReal.continuous_ofReal.tendsto _).comp h3).liminf_eq
  have hfatou := lintegral_liminf_le (μ := T.phaseMeasure) (u := atTop) (f := f) fun k =>
    ENNReal.measurable_ofReal.comp (hcont k).measurable
  have hi0 : Integrable (fun i => ‖T.correlation (some i) a x‖ ^ 2 + B') T.phaseMeasure :=
    (integrable_normSq hR a hx).add (integrable_const B')
  rw [lintegral_congr_ae hlim, ← ofReal_integral_eq_lintegral_ofReal hi0
    (Eventually.of_forall fun _ => by simp only [Pi.zero_apply]; positivity),
    integral_add (integrable_normSq hR a hx) (integrable_const B'), ← hVdef] at hfatou
  simp only [integral_const, probReal_univ, one_smul] at hfatou
  have hup : ∀ k : ℕ, ∫⁻ i, f k i ∂T.phaseMeasure ≤ ENNReal.ofReal (V - ε + B') := fun k => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hN _ (hs k)
    have hi := (integrable_corr hR (Fin.append (σ ∘ a) a) h3).re
    simp only [RCLike.re_to_complex] at hi
    rw [hf, ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous _ (hcont k))
      (h2.mono fun i hi => by simp only [Pi.zero_apply]; linarith)]
    apply ENNReal.ofReal_le_ofReal
    have e : ∫ i, ((pairCorr T σ (some i) a x (N + k)).re + B') ∂T.phaseMeasure =
        (pairCorr T σ none a x (N + k)).re + B' := by
      unfold pairCorr
      rw [integral_add hi (integrable_const B'), integral_re_corr hR _ h3]
      simp
    rw [e]
    linarith [not_le.1 h1]
  have h5 : liminf (fun k => ∫⁻ i, f k i ∂T.phaseMeasure) atTop ≤ ENNReal.ofReal (V - ε + B') :=
    (liminf_le_liminf (Eventually.of_forall hup)).trans (by simp)
  have h6 := (ENNReal.ofReal_le_ofReal_iff' ).1 (hfatou.trans h5)
  rcases h6 with h6 | h6 <;> linarith

/-! ## `Properties` does not supply the extra hypothesis

The phases of any hierarchy can be replaced by `S_selected`, `0` and `3 S - S_selected`, with
weight `1/3` each. Every clause about phases in `Properties` is linear in the correlation, so all
of them survive, and `S`, `S_selected`, the theory and the lattice limit do not change. -/

/-- Labels of the replacement phases. -/
inductive Three | sel | zero | rest
  deriving DecidableEq, Fintype

def Three.code : Three → ℕ | sel => 0 | zero => 1 | rest => 2

instance : MetricSpace Three := MetricSpace.induced Three.code
  (fun i j h => by cases i <;> cases j <;> simp_all [Three.code]) inferInstance
instance : MeasurableSpace Three := ⊤
instance : DiscreteMeasurableSpace Three := ⟨fun _ => trivial⟩

/-- The replacement phases. -/
def rephaseCorr (T : Hierarchy C) {n : ℕ} (s : Option (Three)) (a : Fin n → T.Tag)
    (x : Points n) : ℂ :=
  match s with
  | none => T.correlation none a x
  | some .sel => T.correlation (some T.selected) a x
  | some .zero => 0
  | some .rest => 3 * T.correlation none a x - T.correlation (some T.selected) a x

def uniform3 : Measure (Three) := (3 : ENNReal)⁻¹ • Measure.count

/-- `T` with its phases replaced. -/
def rephase (T : Hierarchy C) : Hierarchy C where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  toLabel := T.toLabel
  project := T.project
  Character := Three
  phaseMeasure := uniform3
  selected := .sel
  correlation := rephaseCorr T
  continuation := T.continuation
  Channel := T.Channel
  actor := T.actor
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

theorem integral_uniform3 (f : Three → ℂ) : ∫ i, f i ∂uniform3 = (f .sel + f .zero + f .rest) / 3 := by
  rw [uniform3, integral_smul_measure, integral_count]
  have : (Finset.univ : Finset Three) = {.sel, .zero, .rest} := rfl
  rw [this]
  simp [ENNReal.toReal_inv]
  ring

theorem uniform3_prob : IsProbabilityMeasure uniform3 := ⟨by
  have : Fintype.card Three = 3 := rfl
  simp [uniform3, Measure.count_univ, this, ENNReal.inv_mul_cancel]⟩

theorem uniform3_pos : uniform3.IsOpenPosMeasure := ⟨fun U _ hne => by
  simp [uniform3, Measure.count_eq_zero_iff, hne.ne_empty]⟩

theorem reconstructed_rephase (h : T.Reconstructed) : (rephase T).Reconstructed where
  axioms := h.axioms
  faithful := h.faithful
  injective := h.injective
  acts := h.acts
  covers := h.covers
  represents := h.represents
  normalized := uniform3_prob
  fullSupport := uniform3_pos
  permutation s n a x hx π := by
    have h0 := h.permutation none a x hx π
    have h1 := h.permutation (some T.selected) a x hx π
    change rephaseCorr T s _ _ = rephaseCorr T s _ _
    match s with
    | none => exact h0
    | some .sel => exact h1
    | some .zero => rfl
    | some .rest => exact congrArg₂ (fun u v : ℂ => 3 * u - v) h0 h1
  smooth s n a := by
    have h0 := h.smooth none a
    have h1 := h.smooth (some T.selected) a
    change ContDiffOn ℝ _ (rephaseCorr T s a) _
    match s with
    | none => exact h0
    | some .sel => exact h1
    | some .zero => exact contDiffOn_const
    | some .rest => exact (contDiffOn_const.mul h0).sub h1
  characterContinuity a x _ := by
    change Continuous fun i : Three => rephaseCorr T (some i) a x
    exact continuous_of_discreteTopology
  mixture a x _ := by
    change ∫ i : Three, rephaseCorr T (some i) a x ∂uniform3 = T.correlation none a x
    rw [integral_uniform3]
    simp only [rephaseCorr]
    ring
  analytic := h.analytic
  root := h.root
  boundary := h.boundary

theorem norm_combination_le {D : ℕ} {I : Fin D → Type} [∀ j, Fintype (I j)] {A B : ℂ} {P : ℝ}
    (c u v : (j : Fin D) → I j → ℂ) (hA : ‖A - ∑ j, ∑ i, c j i * u j i‖ ≤ P)
    (hB : ‖B - ∑ j, ∑ i, c j i * v j i‖ ≤ P) :
    ‖(3 * A - B) - ∑ j, ∑ i, c j i * (3 * u j i - v j i)‖ ≤ 4 * P := by
  have e : (3 * A - B) - ∑ j, ∑ i, c j i * (3 * u j i - v j i) =
      3 * (A - ∑ j, ∑ i, c j i * u j i) - (B - ∑ j, ∑ i, c j i * v j i) := by
    have : ∀ j i, c j i * (3 * u j i - v j i) = 3 * (c j i * u j i) - c j i * v j i :=
      fun _ _ => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by simp]
  linarith

theorem ope_rephase (h : T.OperatorProductExpansion) :
    (rephase T).OperatorProductExpansion where
  coefficients := h.coefficients
  remainder {I J} _ _ a b M η c ε hM hη hc hε D := by
    have hr := h.remainder a b M η c (ε / 2) hM hη hc (half_pos hε) D
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 4 * r ^ (ε / 2) ≤ 1 := by
      have h0 : Tendsto (fun r : ℝ => 4 * r ^ (ε / 2)) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr (half_pos hε).le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).const_mul 4
        simpa [Real.zero_rpow (half_pos hε).ne'] using this
      exact (h0.eventually_lt_const one_pos).mono fun _ => le_of_lt
    filter_upwards [hr, hsmall, self_mem_nhdsWithin] with r h1 h2 hr0 x o y hw hcl s
    have hr0 : 0 < r := hr0
    have b0 := h1 x o y hw hcl none
    have b1 := h1 x o y hw hcl (some T.selected)
    set P := r ^ ((D : ℝ) + 1 - T.weight a - ε / 2) with hPdef
    have hP : 4 * P ≤ r ^ ((D : ℝ) + 1 - T.weight a - ε) := by
      have e : P = r ^ ((D : ℝ) + 1 - T.weight a - ε) * r ^ (ε / 2) := by
        rw [hPdef, ← Real.rpow_add hr0]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr0.le ((D:ℝ) + 1 - T.weight a - ε))
      rw [e]; linarith
    have hP0 : 0 ≤ P := Real.rpow_nonneg hr0.le _
    change _ ≤ r ^ ((D : ℝ) + 1 - T.weight a - ε)
    match s with
    | none => exact le_trans b0 (by linarith)
    | some .sel => exact le_trans b1 (by linarith)
    | some .zero =>
      refine le_trans (le_of_eq ?_) (Real.rpow_nonneg hr0.le _)
      simp [Hierarchy.grouped, rephase, rephaseCorr]
    | some .rest => exact (norm_combination_le _ _ _ b0 b1).trans hP

theorem properties_rephase {order : ℕ → ℕ} (h : T.Properties order) :
    (rephase T).Properties order where
  wilson := h.wilson
  reconstruction := reconstructed_rephase h.reconstruction
  ope := ope_rephase h.ope
  nonfree := ⟨h.nonfree.centered, h.nonfree.amplitudePositive, h.nonfree.shortDistance,
    h.nonfree.excludes⟩

theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  have h0 : time (Hierarchy.timePair r 0) = -(r / 2) := rfl
  have h1 : time (Hierarchy.timePair r 1) = r / 2 := rfl
  show Injective (Hierarchy.timePair r).ofLp
  intro i j hij
  have ht : time (Hierarchy.timePair r i) = time (Hierarchy.timePair r j) := congrArg time hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [h0, h1] at ht; linarith)

theorem exists_traceTwo_ne_zero (h : T.TraceTest) : ∃ r : ℝ, 0 < r ∧ T.traceTwo r ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hcon r hr, smul_zero])
  exact h.amplitudePositive.ne' (Complex.ofReal_eq_zero.1 (tendsto_nhds_unique h.shortDistance h0))

/-- **`Properties` never forces a single phase.** Every hierarchy has a companion with the same
theory, unselected state and selected phase, still satisfying `Properties`, whose phases differ
on a two-point function. -/
theorem single_phase_not_forced {order : ℕ → ℕ} (h : T.Properties order) :
    (rephase T).Properties order ∧
    (∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n),
      (rephase T).correlation none a x = T.correlation none a x) ∧
    (∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n),
      (rephase T).correlation (some (rephase T).selected) a x =
        T.correlation (some T.selected) a x) ∧
    ∃ (i : (rephase T).Character) (a : Fin 2 → (rephase T).Tag) (x : Points 2),
      x ∈ WilsonFamily.separated 2 ∧
      (rephase T).correlation (some i) a x ≠
        (rephase T).correlation (some (rephase T).selected) a x := by
  obtain ⟨r, hr, hne⟩ := exists_traceTwo_ne_zero h.nonfree
  exact ⟨properties_rephase h, fun _ _ => rfl, fun _ _ => rfl, Three.zero,
    fun _ => ⟨4, T.centeredTrace⟩, Hierarchy.timePair r, timePair_separated hr, hne.symm⟩

/-- So the extra hypothesis cannot be derived: it fails for the companion on some word, even when
the unselected state clusters and is hermitian on every word. -/
theorem varianceControlled_not_forced {order : ℕ → ℕ} (h : T.Properties order)
    (hC : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      Clusters T σ none a x)
    (hH : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      Hermitian T σ none a x) :
    (rephase T).Properties order ∧
    ∃ (a : Fin 2 → (rephase T).Tag) (x : Points 2), x ∈ WilsonFamily.separated 2 ∧
      Clusters (rephase T) σ none a x ∧ Hermitian (rephase T) σ none a x ∧
      ¬ VarianceControlled (rephase T) σ a x := by
  obtain ⟨hP, -, -, i, a, x, hx, hne⟩ := single_phase_not_forced h
  refine ⟨hP, a, x, hx, hC a x hx, hH a x hx, fun hV => hne ?_⟩
  have := phase_eq_of_varianceControlled (T := rephase T) (σ := σ) hP.reconstruction hx
    (hC a x hx) (hH a x hx) hV
  rw [this i, this (rephase T).selected]

/-! ## The conjugation used in applications -/

/-- Every tag has an adjoint tag, so `σ` can be taken to implement `adjointLabel`. -/
theorem exists_adjointTag (hR : T.Reconstructed) : ∃ σ : T.Tag → T.Tag, ∀ a,
    T.toLabel (σ a).1 (σ a).2 = T.theory.adjointLabel (T.toLabel a.1 a.2) :=
  ⟨fun a => (hR.covers (T.theory.adjointLabel (T.toLabel a.1 a.2))).choose,
    fun a => (hR.covers (T.theory.adjointLabel (T.toLabel a.1 a.2))).choose_spec⟩

end YangMills.Phases

#print axioms YangMills.Phases.phase_eq_of_varianceControlled
#print axioms YangMills.Phases.varianceControlled_iff
#print axioms YangMills.Phases.selected_eq_unselected
#print axioms YangMills.Phases.converges_selected
#print axioms YangMills.Phases.connected_eq
#print axioms YangMills.Phases.connected_bound
#print axioms YangMills.Phases.varianceControlled_of_os
#print axioms YangMills.Phases.selected_bound_of_positive
#print axioms YangMills.Phases.varianceControlled_of_phaseClusters
#print axioms YangMills.Phases.varianceControlled_of_tendsto
#print axioms YangMills.Phases.single_phase_not_forced
#print axioms YangMills.Phases.varianceControlled_not_forced
