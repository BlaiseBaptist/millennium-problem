import MassGap.Goal
import MassGap.Sanity

/-! Adversarial review of `YangMillsMassGap`, the part checked in Lean.

* `trivial_satisfies_all_but_trace`: for every group, a one-dimensional theory with constant
  insertions satisfies every clause except `TraceTest`, and its energy gap is every `Δ`. So
  the whole nontriviality of the goal rests on `TraceTest`, one two-point function.
* `regularity_any_slope`: `WilsonRegularity` accepts every positive slope and every bounded
  drift of the coupling, depending on the volume too.

Neither theorem proves or refutes the goal. See `Review.md`. -/

noncomputable section
namespace YangMills.Review
open YangMills MeasureTheory Filter Set Function
open scoped Topology ContDiff InnerProductSpace
set_option autoImplicit false

/-! ## The coupling -/

/-- The same lattice family with another coupling. -/
def recouple {g : GaugeGroup} (C : WilsonFamily g) (b : ℕ → ℕ → ℝ) : WilsonFamily g :=
  { C with beta := b }

theorem tendsto_log {g : GaugeGroup} (C : WilsonFamily g) :
    Tendsto (fun N => Real.log (C.mesh N)⁻¹) atTop atTop := by
  have h : (fun N => Real.log (C.mesh N)⁻¹) =
      fun N => Real.log (((C.denominator N).val : ℕ) : ℝ) := by
    funext N; rw [WilsonFamily.mesh, inv_inv]
  rw [h]
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

/-- **The slope is free.** Any positive slope and any bounded drift, also in the volume, pass. -/
theorem regularity_any_slope {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    {s K : ℝ} (hs : 0 < s) (d : ℕ → ℕ → ℝ) (hd : ∀ N p, |d N p| ≤ K) :
    WilsonRegularity (recouple C fun N p => s * Real.log (C.mesh N)⁻¹ + d N p) where
  running := by
    refine ⟨s, hs, fun ε hε => ?_⟩
    filter_upwards [(tendsto_log C).eventually_gt_atTop (max 0 (K / ε))] with N hN p
    have h0 : 0 < Real.log (C.mesh N)⁻¹ := (le_max_left _ _).trans_lt hN
    have h1 : K / ε < Real.log (C.mesh N)⁻¹ := (le_max_right _ _).trans_lt hN
    change |(s * Real.log (C.mesh N)⁻¹ + d N p) / Real.log (C.mesh N)⁻¹ - s| < ε
    have e : (s * Real.log (C.mesh N)⁻¹ + d N p) / Real.log (C.mesh N)⁻¹ - s =
        d N p / Real.log (C.mesh N)⁻¹ := by
      rw [add_div, mul_div_cancel_right₀ _ h0.ne', add_sub_cancel_left]
    rw [e, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
    rw [div_lt_iff₀ hε] at h1
    linarith [hd N p]
  continuous := h.continuous
  invariant := h.invariant
  localSupport := h.localSupport

/-! ## The one-dimensional theory -/

abbrev H₁ : HilbertSpace := ⟨ℂ⟩
abbrev L₁ : FieldLabels := ⟨ℂ⟩

def I : TestFunction →L[ℂ] ℂ := SchwartzMap.integralCLM ℂ volume

theorem I_apply (f : TestFunction) : I f = ∫ x, f x := rfl

/-- `φ_a(f) = a ∫ f`. -/
def fields : FieldSystem H₁ L₁ where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), trivial⟩
  field := LinearMap.mk₂ ℂ (fun (a : ℂ) (f : TestFunction) =>
      (a * I f) • (LinearMap.id : (⊤ : Submodule ℂ H₁.carrier) →ₗ[ℂ] (⊤ : Submodule ℂ H₁.carrier)))
    (fun a b f => by rw [add_mul, add_smul])
    (fun c a f => by rw [smul_eq_mul, mul_assoc, mul_smul])
    (fun a f h => by rw [map_add, mul_add, add_smul])
    (fun c a f => by rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul])

theorem field_apply (a : ℂ) (f : TestFunction) (ψ : fields.domain) :
    fields.field a f ψ = (a * I f) • ψ := rfl

theorem field_coe (a : ℂ) (f : TestFunction) (ψ : fields.domain) :
    ((fields.field a f ψ).1 : ℂ) = a * I f * (ψ.1 : ℂ) := rfl

def translations : TranslationAction H₁ where
  operator _ := ContinuousLinearMap.id ℂ _
  identity := rfl
  add _ _ := rfl
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const

open Classical in
/-- All spectral mass at zero momentum. -/
def energyMomentum : EnergyMomentumMeasure H₁ where
  projection A := if (0 : Spacetime) ∈ A then ContinuousLinearMap.id ℂ _ else 0
  empty := if_neg (notMem_empty _)
  univ := if_pos (mem_univ _)
  intersection {A B} _ _ := by
    by_cases h1 : (0 : Spacetime) ∈ A <;> by_cases h2 : (0 : Spacetime) ∈ B <;> simp [h1, h2]
  selfAdjoint {A} _ := by
    by_cases h1 : (0 : Spacetime) ∈ A
    · simp only [h1, if_true]; exact ContinuousLinearMap.adjoint_id
    · simp only [h1, if_false]; exact map_zero _
  countablyAdditive R _ hd ψ := by
    by_cases h : ∃ i, (0 : Spacetime) ∈ R i
    · obtain ⟨i, hi⟩ := h
      rw [if_pos (mem_iUnion.2 ⟨i, hi⟩)]
      have := hasSum_single (f := fun j => (if (0 : Spacetime) ∈ R j then
        ContinuousLinearMap.id ℂ H₁.carrier else 0) ψ) i fun j hj => by
          have : (0 : Spacetime) ∉ R j := fun h' => disjoint_left.1 (hd hj) h' hi
          simp [this]
      simpa only [hi, if_true] using this
    · have h' : ∀ i, (0 : Spacetime) ∉ R i := fun i hi => h ⟨i, hi⟩
      rw [if_neg (by simpa using h')]
      simp only [h', if_false]
      exact hasSum_zero
  diagonal ψ := ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac 0
  finite ψ := ⟨by simp⟩
  diagonalIdentity {A} hA ψ := by
    by_cases h : (0 : Spacetime) ∈ A
    · simp only [measureReal_def, Measure.smul_apply, Measure.dirac_apply' _ hA, h, if_true,
        indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact (by push_cast; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm)
    · simp [measureReal_def, Measure.dirac_apply' _ hA, h]

instance : One PoincareCoordinates := ⟨⟨⟨1, by simp⟩, 0⟩⟩

/-- Composition of proper Lorentz maps. -/
def lorentzMul (a b : ProperLorentz) : ProperLorentz := ⟨a.1 * b.1, by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · have : ((a.1 * b.1).val).toLinearMap = a.1.val.toLinearMap * b.1.val.toLinearMap := rfl
    rw [this, map_mul, a.2.1, b.2.1, one_mul]
  · exact (a.2.2.1 _).trans (b.2.2.1 x)
  · exact (a.2.2.2 _).trans (b.2.2.2 x)⟩

abbrev poincareMul : Mul PoincareCoordinates :=
  ⟨fun g h => ⟨lorentzMul g.1 h.1, g.1.1.val h.2 + g.2⟩⟩

def inverseEquiv (a : ProperLorentz) : Spacetime ≃L[ℝ] Spacetime :=
  ContinuousLinearEquiv.unitsEquiv ℝ Spacetime a.1⁻¹

def act (g : PoincareCoordinates) (f : TestFunction) : TestFunction :=
  SchwartzMap.compSubConstCLM ℂ g.2
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (inverseEquiv g.1) f)

theorem act_apply (g : PoincareCoordinates) (f : TestFunction) (x : Spacetime) :
    act g f x = f ((g.1.1⁻¹).val (x - g.2)) := rfl

theorem I_act (g : PoincareCoordinates) (f : TestFunction) : I (act g f) = I f := by
  rw [I_apply, I_apply]
  simp only [act_apply]
  rw [integral_sub_right_eq_self (fun x => f ((g.1.1⁻¹).val x)) g.2]
  set e := inverseEquiv g.1
  have hdet : LinearMap.det (g.1.1⁻¹).val.toLinearMap = 1 := by
    have h : (g.1.1⁻¹).val.toLinearMap * g.1.1.val.toLinearMap = 1 := by
      have := g.1.1.inv_mul
      exact congrArg ContinuousLinearMap.toLinearMap this
    have h2 := congrArg LinearMap.det h
    rwa [map_mul, g.1.2.1, mul_one, map_one] at h2
  have hmap : Measure.map (g.1.1⁻¹).val.toLinearMap (volume : Measure Spacetime) = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  have hm : MeasurePreserving (fun x : Spacetime => (g.1.1⁻¹).val x) :=
    ⟨(g.1.1⁻¹).val.continuous.measurable, hmap⟩
  exact hm.integral_comp e.toHomeomorph.measurableEmbedding f

def poincare : PoincareAction H₁ L₁ :=
  letI := poincareMul
  { Symmetry := PoincareCoordinates
    onStates := fun _ => ContinuousLinearMap.id ℂ _
    onLabels := fun _ => LinearEquiv.refl ℂ _
    onTests := act
    pureTranslation := fun x => ⟨⟨1, by simp⟩, x⟩
    identity := rfl
    composition := fun _ _ => rfl
    unitary := fun _ _ => rfl
    stronglyContinuous := fun _ => continuous_const
    coordinates := Homeomorph.refl _
    identityCoordinates := ⟨rfl, rfl⟩
    productCoordinates := fun _ _ => ⟨rfl, rfl⟩
    translationCoordinates := fun _ => ⟨rfl, rfl⟩
    pullback := fun g f x => act_apply g f x
    translationZero := rfl
    translationAdd := fun x y => Prod.ext (Subtype.ext (one_mul _).symm) (add_comm x y) }

def theory : WightmanTheory H₁ L₁ where
  fields := fields
  adjointLabel := (starRingEnd ℂ).toSemilinearMap
  translations := translations
  energyMomentum := energyMomentum
  poincare := poincare
  translationCompatibility _ := rfl

theorem I_conj (f : TestFunction) : I (conjugateTest f) = star (I f) :=
  (integral_conj (f := fun x => f x))

theorem vector_eq (w : List (ℂ × TestFunction)) :
    ((fields.vector w).1 : ℂ) = (w.map fun l => l.1 * I l.2).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change l.1 * I l.2 * ((fields.vector w).1 : ℂ) = _
    rw [ih, List.map_cons, List.prod_cons]

theorem vacuumExpectation_eq {n : ℕ} (a : Fin n → ℂ) (f : Fin n → TestFunction) :
    fields.vacuumExpectation a f = ∏ i, a i * I (f i) := by
  have h : fields.vacuumExpectation a f =
      inner ℂ (1 : ℂ) ((fields.vector (List.ofFn fun i => (a i, f i))).1 : ℂ) := rfl
  rw [h, vector_eq, List.map_ofFn, List.prod_ofFn]
  simp

theorem axioms_theory : theory.Axioms where
  w0 :=
    { spectralRepresentation := fun ψ x => by
        change charFun (ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac (0 : Spacetime)) x = inner ℂ ψ ψ
        rw [charFun_apply, integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (by positivity), inner_self_eq_norm_sq_to_K]
        simp
      positiveEnergy := if_neg fun h => h (by
        change ‖spatial 0‖ ≤ time 0
        have : spatial 0 = 0 := by ext i; simp [spatial]
        rw [this, norm_zero]; simp [time])
      uniqueVacuum := fun ψ _ => ⟨(ψ : ℂ), mul_one (ψ : ℂ)⟩ }
  w1 :=
    { domain :=
        { normalizedVacuum := norm_one (α := ℂ)
          denseDomain := by
            change Dense ((⊤ : Submodule ℂ H₁.carrier) : Set H₁.carrier)
            exact dense_univ
          cyclicVacuum := by
            refine (Submodule.eq_top_iff'.2 fun ψ => ?_).symm
            have h : (1 : ℂ) ∈ Submodule.span ℂ
                (range fun w => ((fields.vector w).1 : ℂ)) := Submodule.subset_span ⟨[], rfl⟩
            have := Submodule.smul_mem _ (ψ : ℂ) h
            rwa [smul_eq_mul, mul_one] at this
          tempered := fun a ψ => by
            change Continuous fun f : TestFunction => (a : ℂ) * I f * (ψ.1 : ℂ)
            exact (continuous_const.mul I.continuous).mul continuous_const }
      adjoint := fun a f x y => by
        change inner ℂ ((a : ℂ) * I f * (x.1 : ℂ)) (y.1 : ℂ) =
          inner ℂ (x.1 : ℂ) (star (a : ℂ) * I (conjugateTest f) * (y.1 : ℂ))
        rw [I_conj]
        simp only [RCLike.inner_apply, map_mul, RCLike.star_def]
        ring }
  w2 :=
    { labelIdentity := fun _ => rfl
      labelComposition := fun _ _ _ => rfl
      domainInvariant := fun _ _ h => h
      vacuumInvariant := fun _ => rfl
      fieldCovariance := fun g a f ψ => by
        change (a : ℂ) * I f * (ψ.1 : ℂ) = (a : ℂ) * I (act g f) * (ψ.1 : ℂ)
        rw [I_act] }
  w3 := ⟨fun a b f h _ ψ => Subtype.ext (by
      change (a : ℂ) * I f * ((b : ℂ) * I h * (ψ.1 : ℂ)) = b * I h * (a * I f * (ψ.1 : ℂ))
      ring)⟩

theorem exists_I_ne : ∃ f : TestFunction, I f ≠ 0 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  have hF : ContDiff ℝ ∞ fun x : Spacetime => ((b x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport fun x : Spacetime => ((b x : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  refine ⟨hs.toSchwartzMap hF, ?_⟩
  have h : I (hs.toSchwartzMap hF) = ((∫ x, b x : ℝ) : ℂ) := by
    rw [I_apply, ← integral_complex_ofReal]; rfl
  rw [h]
  exact_mod_cast (b.integral_pos (μ := volume)).ne'

/-- Every `Δ` is an energy gap: there is no excitation at all. -/
theorem energyGap (Δ : ℝ) : theory.EnergyGap Δ :=
  if_neg fun h => lt_irrefl (0 : ℝ) (by simpa [time] using h.1)

/-! ## Constant insertions -/

variable (g : GaugeGroup)

/-- Tokens are numbers with a nominal dimension; the insertion does not look at the field. -/
def family : WilsonFamily g :=
  { Sanity.plainFamily g with
    Token := Σ _ : ℕ, ℂ
    insertion := fun _ _ v _ _ => v.2 }

theorem family_regular : WilsonRegularity (family g) where
  running := ⟨1, one_pos, Sanity.plainFamily_running g⟩
  continuous _ _ _ _ := continuous_const
  invariant _ _ _ _ _ _ := rfl
  localSupport _ := ⟨∅, fun _ _ _ _ _ _ => rfl⟩

def hierarchy : Hierarchy (family g) where
  H := H₁
  labels := L₁
  theory := theory
  Field _ := ℂ
  toLabel _ := LinearMap.id
  project := id
  Character := Unit
  phaseMeasure := Measure.dirac ()
  selected := ()
  correlation _ a _ := ∏ i, (a i).2
  continuation a _ _ := ∏ i, (a i).2
  Channel j := PLift (j = 0)
  actor _ _ := (1 : ℂ)
  coefficient a _ _ _ _ := ∏ i, (a i).2
  centeredTrace := (0 : ℂ)

theorem grouped_eq {I J : Type} [Fintype I] [Fintype J] (s) (a : I → (hierarchy g).Tag)
    (x : I → Spacetime) (b : J → (hierarchy g).Tag) (y : J → Spacetime) :
    (hierarchy g).grouped s a x b y = (∏ i, ((a i).2 : ℂ)) * ∏ j, ((b j).2 : ℂ) := by
  change ∏ i, (((Sum.elim a b) ((Fintype.equivFin (I ⊕ J)).symm i)).2 : ℂ) = _
  rw [Equiv.prod_comp (Fintype.equivFin (I ⊕ J)).symm fun s => ((Sum.elim a b s).2 : ℂ),
    Fintype.prod_sum_type]
  rfl

theorem ope : (hierarchy g).OperatorProductExpansion where
  coefficients {ι} _ a M η ε _ _ hε j i := by
    have hj : j = 0 := i.down
    have hw : 0 ≤ (hierarchy g).weight a := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    have hneg : 0 < (hierarchy g).weight a + ε := by linarith
    have ht := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hneg)
    filter_upwards [ht.eventually_ge_atTop ‖∏ i, ((a i).2 : ℂ)‖] with r hr x o _
    have e : (j : ℝ) - (hierarchy g).weight a - ε = -((hierarchy g).weight a + ε) := by
      rw [hj]; push_cast; ring
    rw [e]
    exact hr
  remainder {ι κ} _ _ a b M η c ε _ _ _ _ D := by
    filter_upwards [self_mem_nhdsWithin] with r hr x o y _ _ s
    have h0 : (0 : ℝ) ≤ r ^ ((D : ℝ) + 1 - (hierarchy g).weight a - ε) :=
      Real.rpow_nonneg (le_of_lt hr) _
    refine le_trans (le_of_eq ?_) h0
    rw [norm_eq_zero, sub_eq_zero]
    refine (grouped_eq g s a x b y).trans ?_
    refine (Sanity.sum_plift D _).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· * ·) rfl ?_
    refine Eq.trans ?_ (grouped_eq g s _ _ b y).symm
    simp [hierarchy]

theorem measurePreserving_curry (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Axis) => ℝ) := by
  have h : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Axis) => ℝ).symm := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
    have e : (MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Axis) => ℝ).symm ⁻¹' (univ.pi s) =
        univ.pi fun i => univ.pi fun a => s ⟨i, a⟩ := by
      ext z
      simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun h i a => h ⟨i, a⟩, fun h ⟨i, a⟩ => h i a⟩
    rw [e, volume_pi_pi, Fintype.prod_sigma]
    simp only [volume_pi_pi]
  exact h.symm

/-- Fubini for a product test. -/
theorem integral_tensorTest {n : ℕ} (f : Fin n → TestFunction) :
    ∫ x : Points n, Hierarchy.tensorTest f x = ∏ i, I (f i) := by
  have key : ∀ (m : ℕ) (h : Fin m → Spacetime → ℂ),
      ∫ x : Points m, ∏ i, h i (x i) =
        ∏ i, ∫ y : Axis → ℝ, h i (WithLp.toLp 2 y) := by
    intro m h
    rw [← Sanity.integral_flat]
    have hc := (measurePreserving_curry m).integral_comp
      (MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Axis) => ℝ).measurableEmbedding
      (fun z : Fin m → Axis → ℝ => ∏ i, h i (WithLp.toLp 2 (z i)))
    refine Eq.trans ?_ (hc.trans (integral_fintype_prod_volume_eq_prod
      fun i (y : Axis → ℝ) => h i (WithLp.toLp 2 y)))
    rfl
  refine (key n fun i => f i).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (PiLp.volume_preserving_toLp Axis).integral_comp
    (MeasurableEquiv.toLp 2 (Axis → ℝ)).measurableEmbedding (f i)

theorem boundary {n : ℕ} (v : Fin n → (hierarchy g).Tag) (height : Fin n → ℝ)
    (tests : Fin n → TestFunction) :
    Tendsto (fun r => ∫ x : Points n, (hierarchy g).continuation v
        (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest tests x) (𝓝[>] 0)
      (𝓝 (theory.fields.vacuumExpectation (fun i => (hierarchy g).toLabel (v i).1 (v i).2)
        tests)) := by
  have h : theory.fields.vacuumExpectation (fun i => (hierarchy g).toLabel (v i).1 (v i).2)
      tests = (∏ i, ((v i).2 : ℂ)) * ∏ i, I (tests i) :=
    (vacuumExpectation_eq _ _).trans Finset.prod_mul_distrib
  rw [h, ← integral_tensorTest, ← integral_const_mul]
  exact tendsto_const_nhds

theorem scalar_ne {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b * 1 ≠ 0 := by
  rw [mul_one]; exact mul_ne_zero ha hb

theorem reconstructed : (hierarchy g).Reconstructed where
  axioms := axioms_theory
  faithful a ha := by
    obtain ⟨f, hf⟩ := exists_I_ne
    refine ⟨f, fun h => ?_⟩
    have h1 := congrArg (fun T : fields.domain →ₗ[ℂ] fields.domain =>
      ((T ⟨(1 : ℂ), trivial⟩).1 : ℂ)) h
    exact scalar_ne ha hf h1
  injective _ := injective_id
  acts := by
    obtain ⟨f, hf⟩ := exists_I_ne
    refine ⟨⟨0, (1 : ℂ)⟩, f, fun h => hf ?_⟩
    have h1 := congrArg (fun T : fields.domain →ₗ[ℂ] fields.domain =>
      ((T ⟨(1 : ℂ), trivial⟩).1 : ℂ)) h
    have h2 : (1 : ℂ) * I f * 1 = 0 := h1
    simpa using h2
  covers a := ⟨⟨0, a⟩, rfl⟩
  represents := surjective_id
  normalized := Measure.dirac.isProbabilityMeasure
  fullSupport := by
    refine ⟨fun U _ hne h0 => ?_⟩
    have hU : U = univ := by
      obtain ⟨u, hu⟩ := hne
      exact eq_univ_of_forall fun v => hu
    rw [hU] at h0
    haveI : IsProbabilityMeasure (Measure.dirac ()) := Measure.dirac.isProbabilityMeasure
    exact one_ne_zero ((measure_univ (μ := Measure.dirac ())).symm.trans h0)
  permutation _ _ a _ _ π := Equiv.prod_comp π fun i => ((a i).2 : ℂ)
  smooth _ _ _ := contDiffOn_const
  characterContinuity _ _ _ := continuous_const
  mixture a x _ := by
    haveI : IsProbabilityMeasure (Measure.dirac ()) := Measure.dirac.isProbabilityMeasure
    change ∫ _i, (∏ i, ((a i).2 : ℂ)) ∂Measure.dirac () = _
    rw [integral_const, probReal_univ, one_smul]
    rfl
  analytic _ _ := differentiableOn_const _
  root _ _ _ := rfl
  boundary v height _ tests := boundary g v height tests

theorem laws : Nonempty (hierarchy g).ConstructionLaws := by
  have phase : (hierarchy g).PhaseContinuation () theory (hierarchy g).continuation :=
    { axioms := axioms_theory
      commonAdjoint := rfl
      continuous := fun _ => continuousOn_const
      holomorphic := fun _ _ => differentiableOn_const _
      euclidean := fun _ _ _ => rfl
      growth := fun v => ⟨0, ‖∏ i, ((v i).2 : ℂ)‖, norm_nonneg _, fun _ _ _ _ _ => by
        rw [pow_zero, mul_one]; exact le_rfl⟩
      boundary := fun v height _ tests => boundary g v height tests }
  exact ⟨{
    star := fun v => ⟨v.1, star v.2⟩
    tokens := ⟨fun _ => .of_forall fun _ _ _ _ _ => rfl, fun _ => .of_forall fun _ _ _ _ => rfl⟩
    adjoint := fun _ => rfl
    phases := fun _ => ⟨H₁, theory, _, phase⟩
    selected := phase
    uniform := fun _ a _ _ _ => ⟨‖∏ i, ((a i).2 : ℂ)‖, fun _ _ _ => le_rfl⟩ }⟩

theorem converges {order : ℕ → ℕ} (ho : StrictMono order) :
    (family g).Converges order
      (fun v => (hierarchy g).correlation none ((hierarchy g).project ∘ v)) := by
  intro n v t
  refine ⟨Sanity.eventually_suitable (family g) order ho t,
    fun _ => ∫ x, t x * ∏ i, (v i).2, fun p hp => ?_, tendsto_const_nhds⟩
  have hm : ∀ N x, (family g).finiteMoment N p v x = ∏ i, (v i).2 := by
    intro N x
    haveI := (family g).probability
    haveI := Sanity.wilsonLaw_isProbability (g := g)
      ((family g).period p * (family g).denominator N) ((family g).beta N p) (family g).haar
    change ∫ _U, ∏ i, (v i).2 ∂wilsonLaw g ((family g).period p * (family g).denominator N)
      ((family g).beta N p) (family g).haar = _
    simp
  have hl := (Sanity.riemann (family g) p t hp).mul_const (∏ i, (v i).2)
  rw [← integral_mul_const] at hl
  refine hl.congr fun N => ?_
  simp only [WilsonFamily.smear, hm, ← Finset.sum_mul, mul_assoc]

/-- **Only `TraceTest` excludes the trivial theory.** For every group there are constant
insertions, along every volume sequence, with every clause of the goal except `TraceTest`
(and the finiteness of the gap, which follows from it): the Hilbert space is `ℂ`. -/
theorem trivial_satisfies_all_but_trace : ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ T : Hierarchy C,
      C.Converges p (fun v => T.correlation none (T.project ∘ v)) ∧ T.Reconstructed ∧
      T.OperatorProductExpansion ∧ Nonempty T.ConstructionLaws ∧
      (∀ Δ, T.theory.EnergyGap Δ) ∧ ¬ T.TraceTest := by
  refine ⟨family g, family_regular g, fun p hp => ⟨hierarchy g, converges g hp,
    reconstructed g, ope g, laws g, energyGap, fun h => h.excludes [] (.of_forall fun r => ?_)⟩⟩
  change ∏ _i : Fin 2, (0 : ℂ) = _
  simp [Hierarchy.wickProfile]

end YangMills.Review

#print axioms YangMills.Review.regularity_any_slope
#print axioms YangMills.Review.trivial_satisfies_all_but_trace
