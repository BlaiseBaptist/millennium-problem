import MassGap.FluxBridgeGood
import MassGap.FluxReachRare
import MassGap.FluxSeedGap

/-! # Long lines of large plaquettes are rare on every torus with even sides

**The mass gap is not proved.** This is the analytic half of `ClassBridge` (`FluxSeedGap.lean`). The four sides may differ. `Big`, `Good` and `badW` are from `FluxBridgeGood.lean`.

A set of sites is `Thin M r` if for every `ℓ ≤ r` a chain in it with steps at most `ℓ` ends at distance at most `ℓ * M`.

* `large_field_box`: the bound for a set of large plaquettes, with constants that do not depend on the sides;
* `chain_prob`: the probability of a chain with `m` steps of length at most `ℓ`, at fixed coupling;
* `rare_lines`: for each `k` there is one number `M` such that `Big t U` is `Thin M (c (log₂ D)²)` except with probability `D ^ (-k)`, for all even sides up to `P D` at once. `M` does not depend on the
  spacing, because each step costs a power of the spacing;
* `good_rare`: **the clause that the proof of `ClassBridge` asks for.** The radii depend on the spacing only, and the weight of the other configurations is below every power of the spacing;
* `rare_long`: a chain of neighbours longer than `(log₂ D)²` near large plaquettes has probability below every power of the spacing.

The threshold `t` is any positive number and the gauge group is any group, so nothing here depends on a cover. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare
open MeasureTheory Filter Finset Function BoxBridge
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.LocalBox (act continuous_act pow_exp_le log_window)
open YangMills.FluxBridge (cd Nr St Ch Tame Nb nb_nb nb_mono Big Good badW)
open YangMills.FluxBridge.Cochain (Pt)
open YangMills.FluxSeed (lineLength)
open scoped Topology ENNReal

/-! ## Chains -/

section Chains
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]

/-- **A long chain contains a path of distinct sites.** -/
theorem exists_chain {ℓ m : ℕ} {S : Set (Pt n)} (h : ¬ Tame ℓ (ℓ * m) S) :
    ∃ f : ℕ → Pt n, (∀ i ≤ m, f i ∈ S) ∧ (∀ i < m, Nr ℓ (f i) (f (i + 1))) ∧ Set.InjOn f {i | i ≤ m} := by
  classical
  unfold Tame at h
  push Not at h
  obtain ⟨a, b, hc, hn⟩ := h
  let G : SimpleGraph (Pt n) := SimpleGraph.fromRel (St ℓ S)
  have adj : ∀ {x y}, G.Adj x y → x ∈ S ∧ y ∈ S ∧ Nr ℓ x y := fun {x y} h => by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
    · exact h
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
  have re : G.Reachable a b := by
    clear hn
    induction hc with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ h ih =>
      by_cases e : x = y
      · exact e ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl h⟩))
  obtain ⟨p, hp⟩ := re.exists_isPath
  have near : ∀ k ≤ p.length, Nr (ℓ * k) a (p.getVert k) := fun k => by
    induction k with
    | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]; exact Nr.refl _ _
    | succ k ih => intro hk; exact (ih (by omega)).trans (adj (p.adj_getVert_succ (by omega))).2.2
  have len : m < p.length := by
    by_contra hl
    have := near p.length le_rfl
    rw [SimpleGraph.Walk.getVert_length] at this
    exact hn (this.mono (Nat.mul_le_mul_left _ (not_lt.1 hl)))
  exact ⟨p.getVert, fun i hi => (adj (p.adj_getVert_succ (by omega))).1, fun i hi => (adj (p.adj_getVert_succ (by omega))).2.2,
    fun i hi j hj e => hp.getVert_injOn (le_trans hi len.le : i ≤ p.length) (le_trans hj len.le : j ≤ p.length) e⟩

/-- One step, given by four numbers. -/
def stp (ℓ : ℕ) (δ : ι → Fin (2 * ℓ + 1)) : Pt n := fun i => (((δ i : ℕ) : ℤ) - ℓ : ℤ)

/-- The path with the given steps. -/
def pth {ℓ m : ℕ} (x : Pt n) (δ : Fin m → ι → Fin (2 * ℓ + 1)) : ℕ → Pt n
  | 0 => x
  | i + 1 => if h : i < m then pth x δ i + stp ℓ (δ ⟨i, h⟩) else pth x δ i

theorem exists_pth {ℓ m : ℕ} {f : ℕ → Pt n} (h : ∀ i < m, Nr ℓ (f i) (f (i + 1))) :
    ∃ δ : Fin m → ι → Fin (2 * ℓ + 1), ∀ i ≤ m, f i = pth (f 0) δ i := by
  have key : ∀ i : Fin m, ∀ k : ι, ∃ e : Fin (2 * ℓ + 1), f (i + 1) k = f i k + ((((e : ℕ) : ℤ) - ℓ : ℤ) : ZMod (n k)) := fun i k => by
    obtain ⟨z, hz⟩ : ∃ z, z = (f (i + 1) k - f i k).valMinAbs := ⟨_, rfl⟩
    have h1 : z.natAbs ≤ ℓ := hz ▸ (h i i.2).symm k
    refine ⟨⟨(z + ℓ).toNat, by omega⟩, ?_⟩
    have h2 : (((z + ℓ).toNat : ℕ) : ℤ) - ℓ = z := by omega
    show _ = _ + (((((z + ℓ).toNat : ℕ) : ℤ) - ℓ : ℤ) : ZMod (n k))
    rw [h2, hz, ZMod.coe_valMinAbs]; ring
  choose δ hδ using key
  refine ⟨δ, fun i => ?_⟩
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hi' : i < m := hi
    rw [pth, dif_pos hi', ← ih hi'.le]
    funext k
    exact hδ ⟨i, hi'⟩ k

/-- For every `ℓ ≤ r`, a chain with steps at most `ℓ` ends at distance at most `ℓ * M`. -/
def Thin (M r : ℕ) (S : Set (Pt n)) : Prop := ∀ ℓ ≤ r, Tame ℓ (ℓ * M) S

theorem Thin.nb {M r : ℕ} {S : Set (Pt n)} (h : Thin M r S) {j ℓ : ℕ} (hj : 2 * j + ℓ ≤ r) : Tame ℓ ((2 * j + ℓ) * M + 2 * j) (Nb j S) := (h _ hj).nb

end Chains

/-! ## The Wilson law on a torus with four sides -/

variable {g : GaugeGroup} {L : Axis → ℕ+}

/-- The action of one plaquette. -/
def bterm (U : BoxConfiguration g L) (p : BoxSite L × Directions) : ℝ := act (boxPlaquette U p.1 p.2.val.1 p.2.val.2)

/-- The Wilson law. For equal sides it is `wilsonLaw`. -/
def boxLaw (haar : Measure g.image) (β : ℝ) (L : Axis → ℕ+) : Measure (BoxConfiguration g L) :=
  (Measure.pi fun _ => haar).withDensity fun U => ENNReal.ofReal (Real.exp (-β * boxEnergy U) / partitionFunction g haar β L)

theorem boxLaw_const (haar : Measure g.image) (β : ℝ) (l : ℕ+) : boxLaw haar β (fun _ => l) = wilsonLaw g l β haar := rfl

theorem bterm_eq (U : BoxConfiguration g L) (p : BoxSite L × Directions) : plaqTerm (configE g L U) ((plaqEquiv (Torus L)).symm p) = bterm U p := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hhol : plaquetteHolonomy (configE g L U) ((plaqEquiv (Torus L)).symm (x, ⟨(i, j), hij⟩)) = imageEquiv g (boxPlaquette U x i j) := by
    simp only [plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, configE_apply, shift_eq, boxPlaquette, map_mul, map_inv, mul_assoc]
  unfold plaqTerm
  rw [hhol]; rfl

theorem boltz_eq (β : ℝ) (U : BoxConfiguration g L) : Real.exp (-β * boxEnergy U) = boltz β (configE g L U) := by
  rw [boltz, wilsonAction, ← boxEnergy_eq, neg_mul]

theorem partition_eq (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) :
    partitionFunction g haar β L = partitionG (toUGroup g) (Site := Torus L) β := by
  unfold partitionFunction
  simp only [boltz_eq]; exact (measurePreserving_configE g L haar).integral_comp' (boltz β)

theorem partition_pos' (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) (L : Axis → ℕ+) :
    0 < partitionFunction g haar β L := by
  haveI : ∀ i : Fin 4, NeZero ((fun i : Fin 4 => (L i).val) i) := fun i => ⟨(L i).ne_zero⟩
  rw [partition_eq]; exact partition_pos (G := toUGroup g) (Site := Torus L) hβ

theorem boxLaw_real (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    {E : Set (GaugeConfig (toUGroup g) (Torus L))} (hE : MeasurableSet E) :
    (boxLaw haar β L).real (configE g L ⁻¹' E) = (ymMeasureG (toUGroup g) (Site := Torus L) β).real E := by
  have mp := measurePreserving_configE g L haar
  have hZ0 := partition_pos' haar hβ L
  have hE' : MeasurableSet (configE g L ⁻¹' E) := (configE g L).measurable hE
  unfold Measure.real boxLaw ymMeasureG
  congr 1
  rw [Measure.smul_apply, smul_eq_mul]
  erw [withDensity_apply _ hE']
  rw [withDensity_apply _ hE, ← partition_eq haar, ← lintegral_const_mul' _ _ (by simpa using hZ0),
    ← mp.setLIntegral_comp_preimage_emb (configE g L).measurableEmbedding]
  refine lintegral_congr fun U => ?_
  rw [boltz_eq β U, ENNReal.ofReal_div_of_pos hZ0, ENNReal.div_eq_inv_mul]

theorem measurable_bterm (p : BoxSite L × Directions) : Measurable fun U : BoxConfiguration g L => bterm U p := by
  haveI := Transfer.secondCountable_image g
  haveI := compactSpace_image g
  have h : Continuous fun U : BoxConfiguration g L => boxPlaquette U p.1 p.2.val.1 p.2.val.2 := by unfold boxPlaquette; fun_prop
  exact (continuous_act.comp h).measurable

theorem measurable_boxEnergy : Measurable fun U : BoxConfiguration g L => boxEnergy U := Finset.measurable_sum _ fun p _ => measurable_bterm p

/-- Every event about the set of large plaquettes is measurable. -/
theorem measurable_pattern (t : ℝ) (Φ : Set (BoxSite L × Directions) → Prop) : MeasurableSet {U : BoxConfiguration g L | Φ {p | t ≤ bterm U p}} := by
  classical
  have : {U : BoxConfiguration g L | Φ {p | t ≤ bterm U p}} = ⋃ A : Set (BoxSite L × Directions), ⋃ (_ : Φ A), ⋂ p, {U | t ≤ bterm U p ↔ p ∈ A} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    refine ⟨fun h => ⟨_, h, fun p => Iff.rfl⟩, fun ⟨A, h, e⟩ => ?_⟩
    have : {p | t ≤ bterm U p} = A := Set.ext e
    rwa [this]
  rw [this]
  refine MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun p => ?_
  have m : MeasurableSet {U : BoxConfiguration g L | t ≤ bterm U p} := measurableSet_le measurable_const (measurable_bterm p)
  by_cases h : p ∈ A
  · simpa [h] using m
  · rw [show {U : BoxConfiguration g L | t ≤ bterm U p ↔ p ∈ A} = {U | t ≤ bterm U p}ᶜ by ext U; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, h, iff_false]]
    exact m.compl

theorem measurable_big (t : ℝ) (Φ : Set (BoxSite L) → Prop) : MeasurableSet {U : BoxConfiguration g L | Φ (Big t U)} :=
  measurable_pattern t fun A => Φ {x | ∃ d, (x, d) ∈ A}

theorem integrable_weight (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun U : BoxConfiguration g L => Real.exp (-β * boxEnergy U)) (Measure.pi fun _ => haar) := by
  refine Integrable.of_bound (Real.measurable_exp.comp (measurable_boxEnergy.const_mul (-β))).aestronglyMeasurable 1 (Eventually.of_forall fun U => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ boxEnergy U := by
    rw [boxEnergy_eq]; exact Finset.sum_nonneg fun p _ => plaqTerm_nonneg _ p
  nlinarith

theorem isProbability_boxLaw (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) (L : Axis → ℕ+) :
    IsProbabilityMeasure (boxLaw haar β L) := by
  have Z := partition_pos' haar hβ L
  constructor
  rw [boxLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((integrable_weight haar hβ).div_const _)
    (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le Z.le), integral_div]
  show ENNReal.ofReal (partitionFunction g haar β L / _) = 1
  rw [div_self Z.ne', ENNReal.ofReal_one]

/-- The weight of an event, in the form that `classZ` uses. -/
theorem weight_eq (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {E : Set (BoxConfiguration g L)} (hE : MeasurableSet E) :
    ∫ U, E.indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar) = (boxLaw haar β L).real E * partitionFunction g haar β L := by
  have Z := partition_pos' haar hβ L
  rw [integral_indicator hE, Measure.real, boxLaw, withDensity_apply _ hE, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_weight haar hβ).div_const _).integrableOn (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le Z.le), integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun U => (Real.exp_pos _).le) Z.le), div_mul_cancel₀ _ Z.ne']

/-- **Large plaquettes are rare**, for all even sides with the same constants. -/
theorem large_field_box (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : Axis → ℕ+, (∀ i, Even (L i).val) → ∀ (S : Finset (BoxSite L × Directions)) (t : ℝ),
      (boxLaw haar β L).real {U : BoxConfiguration g L | ∀ p ∈ S, t ≤ bterm U p} ≤ (A * β ^ k * Real.exp (-(β * t))) ^ #S := by
  classical
  obtain ⟨A, k, hA, h⟩ := FluxChess.large_field_all (toUGroup g)
  refine ⟨A, k, hA, fun β hβ L hL S t => ?_⟩
  haveI : ∀ i : Fin 4, NeZero ((fun i : Fin 4 => (L i).val) i) := fun i => ⟨(L i).ne_zero⟩
  have h1 := h β hβ (fun i => (L i).val) hL (S.map (plaqEquiv (Torus L)).symm.toEmbedding) t
  rw [card_map] at h1
  refine le_trans (le_of_eq ?_) h1
  have hE : MeasurableSet {V : GaugeConfig (toUGroup g) (Torus L) | ∀ p ∈ S.map (plaqEquiv (Torus L)).symm.toEmbedding, t ≤ plaqTerm V p} := by
    have : {V : GaugeConfig (toUGroup g) (Torus L) | ∀ p ∈ S.map (plaqEquiv (Torus L)).symm.toEmbedding, t ≤ plaqTerm V p} =
        ⋂ p ∈ S.map (plaqEquiv (Torus L)).symm.toEmbedding, {V | t ≤ plaqTerm V p} := by ext; simp
    rw [this]
    exact (isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_plaqTerm p)).measurableSet
  refine Eq.trans ?_ (boxLaw_real haar (by linarith) hE)
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Finset.mem_map_equiv, Equiv.symm_symm]
  constructor
  · intro hU p hp
    have := hU _ hp
    rw [← bterm_eq] at this
    simpa using this
  · intro hU p hp
    rw [← bterm_eq]
    exact hU _ (by simpa using hp)

/-! ## The probability of a chain -/

/-- **One chain**, at fixed coupling. The constants do not depend on the sides, on the length of a step or on the number of steps. -/
theorem chain_prob (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : Axis → ℕ+, (∀ i, Even (L i).val) → ∀ (t : ℝ) (ℓ m : ℕ),
      (boxLaw haar β L).real {U : BoxConfiguration g L | ¬ Tame ℓ (ℓ * m) (Big t U)} ≤
        (∏ i, ((L i : ℕ) : ℝ)) * (6 * (2 * ℓ + 1) ^ 4 * (A * β ^ k * Real.exp (-(β * t)))) ^ (m + 1) := by
  classical
  obtain ⟨A, k, hA, h⟩ := large_field_box (g := g) haar
  refine ⟨A, k, hA, fun β hβ L hL t ℓ m => ?_⟩
  haveI := isProbability_boxLaw haar (by linarith : 0 ≤ β) L
  set q := A * β ^ k * Real.exp (-(β * t)) with hq
  have q0 : 0 ≤ q := by positivity
  let I := BoxSite L × (Fin m → Axis → Fin (2 * ℓ + 1)) × (Fin (m + 1) → Directions)
  let pl : I → Fin (m + 1) → BoxSite L × Directions := fun c i => (pth c.1 c.2.1 i, c.2.2 i)
  let E : I → Set (BoxConfiguration g L) := fun c => {U | Injective (pl c) ∧ ∀ i, t ≤ bterm U (pl c i)}
  have sub : {U : BoxConfiguration g L | ¬ Tame ℓ (ℓ * m) (Big t U)} ⊆ ⋃ c ∈ (univ : Finset I), E c := fun U hU => by
    obtain ⟨f, f1, f2, f3⟩ := exists_chain hU
    obtain ⟨δ, hδ⟩ := exists_pth f2
    choose e he using fun i : Fin (m + 1) => f1 i (Nat.lt_succ_iff.1 i.2)
    refine Set.mem_iUnion₂.2 ⟨(f 0, δ, e), mem_univ _, fun i j hij => ?_, fun i => ?_⟩
    · have := congrArg Prod.fst hij
      simp only [pl, ← hδ _ (Nat.lt_succ_iff.1 i.2), ← hδ _ (Nat.lt_succ_iff.1 j.2)] at this
      exact Fin.ext (f3 (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) this)
    · have := he i
      rwa [hδ _ (Nat.lt_succ_iff.1 i.2)] at this
  have one : ∀ c ∈ (univ : Finset I), (boxLaw haar β L).real (E c) ≤ q ^ (m + 1) := fun c _ => by
    by_cases hc : Injective (pl c)
    · refine (measureReal_mono (fun U hU => ?_) (measure_ne_top _ _)).trans ((h β hβ L hL (univ.image (pl c)) t).trans (le_of_eq ?_))
      · intro p hp
        obtain ⟨i, -, rfl⟩ := mem_image.1 hp
        exact hU.2 i
      · rw [card_image_of_injective _ hc, card_univ, Fintype.card_fin]
    · have : E c = ∅ := Set.eq_empty_of_forall_notMem fun U hU => hc hU.1
      rw [this, measureReal_empty]; positivity
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum one).trans ?_))
  have cd6 : Fintype.card Directions = 6 := by decide
  have cs : Fintype.card (BoxSite L) = ∏ i, (L i : ℕ) := by
    rw [Fintype.card_pi]; exact prod_congr rfl fun i _ => ZMod.card _
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod, cs, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, cd6]
  simp only [Fintype.card_fin]
  have pw : 1 ≤ ((2 * (ℓ : ℝ) + 1) ^ 4) := one_le_pow₀ (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)])
  have e : (∏ i, ((L i : ℕ) : ℝ)) * (6 * (2 * ℓ + 1) ^ 4 * q) ^ (m + 1) =
      (∏ i, ((L i : ℕ) : ℝ)) * ((((2 * (ℓ : ℝ) + 1) ^ 4) ^ m * (2 * (ℓ : ℝ) + 1) ^ 4) * 6 ^ (m + 1)) * q ^ (m + 1) := by
    rw [mul_pow, mul_pow, pow_succ ((2 * (ℓ : ℝ) + 1) ^ 4)]; ring
  rw [e]
  push_cast
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
  exact le_mul_of_one_le_right (by positivity) pw

/-! ## All spacings -/

/-- Each step of a chain costs a fixed power of the spacing. -/
theorem step_cost {A t s a : ℝ} (k : ℕ) (hA : 0 < A) (ht : 0 < t) (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ (β : ℝ) (ℓ : ℕ), s * x ≤ β → (ℓ : ℝ) ≤ a * x ^ 2 →
      6 * (2 * ℓ + 1) ^ 4 * (A * β ^ k * Real.exp (-(β * t))) ≤ Real.exp (-(s * t / 4 * x)) := by
  obtain ⟨B, hB, hb⟩ := pow_exp_le k ht
  have g0 : 0 < s * t / 4 := by positivity
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 8) g0).bound (show 0 < 1 / (6 * (2 * a + 1) ^ 4 * A * B) by positivity)
  filter_upwards [o, eventually_ge_atTop 1] with x ho x1 β ℓ h1 h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at ho
  have β0 : 0 ≤ β := le_trans (by positivity) h1
  have a1 : (2 * (ℓ : ℝ) + 1) ^ 4 ≤ (2 * a + 1) ^ 4 * x ^ 8 := by
    have : 2 * (ℓ : ℝ) + 1 ≤ (2 * a + 1) * x ^ 2 := by nlinarith
    calc _ ≤ ((2 * a + 1) * x ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = _ := by ring
  have a2 : β ^ k * Real.exp (-(β * t)) ≤ B * (Real.exp (-(s * t / 4 * x)) * Real.exp (-(s * t / 4 * x))) := by
    refine (hb β β0).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 ht.le]
  have a3 : Real.exp (s * t / 4 * x) * Real.exp (-(s * t / 4 * x)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have E := Real.exp_pos (-(s * t / 4 * x))
  calc _ = 6 * A * ((2 * (ℓ : ℝ) + 1) ^ 4 * (β ^ k * Real.exp (-(β * t)))) := by ring
    _ ≤ 6 * A * (((2 * a + 1) ^ 4 * x ^ 8) * (B * (Real.exp (-(s * t / 4 * x)) * Real.exp (-(s * t / 4 * x))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by positivity) (by positivity)) (by positivity)
    _ = (x ^ 8 * (6 * (2 * a + 1) ^ 4 * A * B)) * Real.exp (-(s * t / 4 * x)) * Real.exp (-(s * t / 4 * x)) := by ring
    _ ≤ Real.exp (s * t / 4 * x) * Real.exp (-(s * t / 4 * x)) * Real.exp (-(s * t / 4 * x)) := by gcongr
    _ = _ := by rw [a3, one_mul]

/-- **Long lines are rare on every torus with even sides.** For each power `k` there is one number `M`, for all periods, spacings and sides: chains of large plaquettes with steps at most `ℓ` end
at distance at most `ℓ * M`, for all `ℓ` up to `c (log₂ D)²` at once, except with probability `D ^ (-k)`. -/
theorem rare_lines {C : WilsonFamily g} (reg : WilsonRegularity C) {t : ℝ} (ht : 0 < t) (c k : ℕ) :
    ∃ M : ℕ, ∀ p, ∀ᶠ N in atTop, 1 ≤ C.beta N p ∧ ∀ L : Axis → ℕ+, (∀ i, Even (L i).val) → (∀ i, (L i : ℕ) ≤ C.period p * C.denominator N) →
      (boxLaw C.haar (C.beta N p) L).real {U : BoxConfiguration g L | ¬ Thin M (c * lineLength C N) (Big t U)} ≤ (((C.denominator N : ℕ) : ℝ) ^ k)⁻¹ := by
  classical
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨A, j, hA, hb⟩ := chain_prob (g := g) C.haar
  obtain ⟨s, hs, hrun⟩ := reg.running
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = s / 2 * t / 4 := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (((k + 6 : ℕ) : ℝ) / γ)
  rw [div_le_iff₀ γ0] at hM
  refine ⟨M, fun p => ?_⟩
  have hD : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hlog := Real.tendsto_log_atTop.comp hD
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 2) one_pos).bound (show (0 : ℝ) < 1 / (4 * c + 1) by positivity)
  filter_upwards [hlog.eventually (step_cost (s := s / 2) (a := 4 * c + 1) j hA ht (by positivity) (by positivity)), hlog.eventually o, hrun (s / 2) (by positivity), hlog.eventually_ge_atTop (2 / s),
    hlog.eventually_ge_atTop 1, hD.eventually_ge_atTop 8, hD.eventually_ge_atTop (((C.period p : ℕ) : ℝ) ^ 4)] with N h1 h2 h3 h4 h5 h6 h7
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = ((C.denominator N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log D := ⟨_, rfl⟩
  simp only [comp_apply, ← hDd, ← hx] at h1 h2 h3 h4 h5 h6 h7 ⊢
  have D0 : 0 < D := by linarith
  have ex : Real.exp x = D := by rw [hx, Real.exp_log D0]
  have hβ : s / 2 * x ≤ C.beta N p := by
    have h := h3 p
    have hm : (C.mesh N)⁻¹ = D := by rw [hDd]; exact inv_inv _
    rw [hm, ← hx] at h
    have := (abs_lt.1 h).1
    exact ((lt_div_iff₀ (by linarith)).1 (by linarith : s / 2 < C.beta N p / x)).le
  have hβ1 : 1 ≤ C.beta N p := by
    refine le_trans ?_ hβ
    rw [div_le_iff₀ hs] at h4; linarith
  refine ⟨hβ1, fun L ev hL => ?_⟩
  haveI := isProbability_boxLaw C.haar (by linarith : 0 ≤ C.beta N p) L
  have D8 : 8 ≤ (C.denominator N : ℕ) := by rw [hDd] at h6; exact_mod_cast h6
  have hw := (log_window D8).2
  rw [← hDd, ← hx] at hw
  have sub : {U : BoxConfiguration g L | ¬ Thin M (c * lineLength C N) (Big t U)} ⊆
      ⋃ ℓ ∈ range (c * lineLength C N + 1), {U : BoxConfiguration g L | ¬ Tame ℓ (ℓ * M) (Big t U)} := fun U hU => by
    simp only [Thin, Set.mem_setOf_eq, not_forall] at hU
    obtain ⟨ℓ, hl, h⟩ := hU
    exact Set.mem_iUnion₂.2 ⟨ℓ, mem_range.2 (Nat.lt_succ_of_le hl), h⟩
  have pr : ∏ i, ((L i : ℕ) : ℝ) ≤ D ^ 5 := by
    calc ∏ i, ((L i : ℕ) : ℝ) ≤ ∏ _i : Axis, (((C.period p : ℕ) : ℝ) * D) := prod_le_prod (fun i _ => by positivity) fun i _ => by
          rw [hDd]; exact_mod_cast hL i
      _ = ((C.period p : ℕ) : ℝ) ^ 4 * D ^ 4 := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]
      _ ≤ D * D ^ 4 := by gcongr
      _ = _ := by ring
  have hw' : ((c * lineLength C N : ℕ) : ℝ) ≤ 4 * c * x ^ 2 := by
    have : ((lineLength C N : ℕ) : ℝ) ≤ 4 * x ^ 2 := hw
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) c)]
  have one : ∀ ℓ ∈ range (c * lineLength C N + 1), (boxLaw C.haar (C.beta N p) L).real {U : BoxConfiguration g L | ¬ Tame ℓ (ℓ * M) (Big t U)} ≤ (D ^ (k + 1))⁻¹ := fun ℓ hl => by
    have hl' : (ℓ : ℝ) ≤ (4 * c + 1) * x ^ 2 := by
      have : (ℓ : ℝ) ≤ ((c * lineLength C N : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
      nlinarith [sq_nonneg x]
    refine (hb _ hβ1 L ev t ℓ M).trans ?_
    have c1 := pow_le_pow_left₀ (by positivity) (h1 _ ℓ hβ hl') (M + 1)
    rw [← hγ] at c1
    have c2 : Real.exp (-(γ * x)) ^ (M + 1) ≤ (D ^ (k + 6))⁻¹ := by
      rw [← Real.exp_nat_mul, ← ex, ← Real.exp_nat_mul, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ x)
      push_cast at this ⊢
      nlinarith [mul_pos γ0 (by linarith : 0 < x)]
    refine (mul_le_mul pr (c1.trans c2) (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [show k + 6 = 5 + (k + 1) by ring, pow_add D 5, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum one).trans ?_))
  rw [sum_const, card_range, nsmul_eq_mul]
  have cnt : (((c * lineLength C N + 1 : ℕ)) : ℝ) ≤ D := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, ex, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
    rw [Nat.cast_succ]
    nlinarith
  refine (mul_le_mul_of_nonneg_right cnt (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ', mul_inv, mul_inv_cancel_left₀ D0.ne']

theorem Thin.mono_right {M M' r r' : ℕ} {S : Set (BoxSite L)} (h : Thin M r S) (hM : M ≤ M') (hr : r' ≤ r) : Thin M' r' S := fun ℓ hl =>
  (h ℓ (hl.trans hr)).mono subset_rfl le_rfl (Nat.mul_le_mul_left _ hM)

theorem tendsto_line (C : WilsonFamily g) : Tendsto (fun N => lineLength C N) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp ((Filter.tendsto_atTop.2 fun b => by
    filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop (2 ^ b)] with N hN
    exact (Nat.le_log_iff_pow_le one_lt_two (C.denominator N).ne_zero).2 hN : Tendsto (fun N => Nat.log 2 (C.denominator N : ℕ)) atTop atTop))

/-- **With the fixed length `(log₂ D)²` the probability is below every power of the spacing.** Neighbouring sites, in any fixed neighbourhood of the large plaquettes. -/
theorem rare_long {C : WilsonFamily g} (reg : WilsonRegularity C) {t : ℝ} (ht : 0 < t) (j k p : ℕ) :
    ∀ᶠ N in atTop, ∀ L : Axis → ℕ+, (∀ i, Even (L i).val) → (∀ i, (L i : ℕ) ≤ C.period p * C.denominator N) →
      (boxLaw C.haar (C.beta N p) L).real {U : BoxConfiguration g L | ¬ Tame 1 (lineLength C N) (Nb j (Big t U))} ≤ (((C.denominator N : ℕ) : ℝ) ^ k)⁻¹ := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨M, h⟩ := rare_lines reg ht 1 k
  filter_upwards [h p, (tendsto_line C).eventually_ge_atTop ((2 * j + 1) * M + 2 * j), (tendsto_line C).eventually_ge_atTop (2 * j + 1)] with N hN l1 l2 L ev hi
  haveI := isProbability_boxLaw C.haar (by linarith [hN.1] : 0 ≤ C.beta N p) L
  refine (measureReal_mono (fun U hU => ?_) (measure_ne_top _ _)).trans (hN.2 L ev hi)
  exact fun T => hU ((T.nb (j := j) (ℓ := 1) (by omega)).mono subset_rfl le_rfl l1)

/-! ## The five scales -/

def r₁ (M : ℕ) : ℕ := 3 * M + 2
def r₂ (M : ℕ) : ℕ := (2 * (r₁ M + 2) + 2) * M + 2 * (r₁ M + 2)
def r₃ (M : ℕ) : ℕ := (2 * (r₂ M + 2) + 2) * M + 2 * (r₂ M + 2)
def r₅ (r M : ℕ) : ℕ := (2 * (r + r₂ M + r₃ M + 4) + 1) * M + 2 * (r + r₂ M + r₃ M + 4)

theorem scales {M r : ℕ} (hM : 1 ≤ M) (h : 653 * M ^ 4 ≤ r) : r₁ M ≤ r ∧ r₂ M ≤ r ∧ r₃ M ≤ r ∧ (2 * (r₂ M + r₃ M + 3) + 1) * M + 2 * (r₂ M + r₃ M + 3) ≤ r ∧
    2 * (r + r₂ M + r₃ M + 4) + 1 ≤ 15 * r ∧ r₅ r M ≤ 29 * r ^ 2 := by
  have p2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
  have p3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have p4 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
  have e2 : r₂ M = 6 * M ^ 2 + 16 * M + 8 := by unfold r₂ r₁; ring
  have e3 : r₃ M = 12 * M ^ 3 + 44 * M ^ 2 + 54 * M + 20 := by unfold r₃; rw [e2]; ring
  have e4 : (2 * (r₂ M + r₃ M + 3) + 1) * M + 2 * (r₂ M + r₃ M + 3) = 24 * M ^ 4 + 124 * M ^ 3 + 240 * M ^ 2 + 203 * M + 62 := by rw [e2, e3]; ring
  have b5 : 2 * (r + r₂ M + r₃ M + 4) + 1 ≤ 15 * r := by rw [e2, e3]; omega
  refine ⟨by unfold r₁; omega, by omega, by omega, by omega, b5, ?_⟩
  have Mr : M ≤ r := by omega
  have r1 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
  calc r₅ r M ≤ 15 * r * M + 15 * r := by unfold r₅; exact add_le_add (Nat.mul_le_mul_right _ b5) (by omega)
    _ ≤ 15 * r * M + 15 * r := le_rfl
    _ ≤ 29 * r ^ 2 := by nlinarith

/-- One statement about `Big t U` gives all five clauses. -/
theorem good_of_thin {t : ℝ} {M r : ℕ} (hM : 1 ≤ M) (h : 653 * M ^ 4 ≤ r) {U : BoxConfiguration g L} (T : Thin M (15 * r) (Big t U)) :
    Good t (r₁ M) (r₂ M) (r₃ M) r (r₅ r M) U := by
  obtain ⟨-, -, -, s4, s5, -⟩ := scales hM h
  exact ⟨(T.nb (j := 1) (ℓ := 1) (by omega)).mono subset_rfl le_rfl (by unfold r₁; omega),
    T.nb (j := r₁ M + 2) (ℓ := 2) (by unfold r₂ at s5; omega), T.nb (j := r₂ M + 2) (ℓ := 2) (by omega),
    (T.nb (j := r₂ M + r₃ M + 3) (ℓ := 1) (by omega)).mono subset_rfl le_rfl s4, T.nb (j := r + r₂ M + r₃ M + 4) (ℓ := 1) s5⟩

/-- **The configurations with long lines have a weight below every power of the spacing**, on every torus with sides `2 s i`, uniformly in `s`. The radii depend on `N` only: not on the power, and not
on the period. -/
theorem good_rare_uniform {C : WilsonFamily g} (reg : WilsonRegularity C) {t : ℝ} (ht : 0 < t) :
    ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, ∀ (p K : ℕ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∀ s : Axis → ℕ,
      (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
      (∀ i, 2 * ρ₁ N + 2 < 2 * s i ∧ 2 * ρ₃ N + 2 < 2 * s i ∧ 2 * lineLength C N + 2 < 2 * s i ∧ 2 * ρ₅ N + 2 < 2 * s i) ∧
      badW C.haar (C.beta N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun i => Nat.toPNat' (2 * s i)) * ((C.denominator N : ℕ) : ℝ) ^ K ≤
        η * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i)) := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun N => Nat.log 2 (lineLength C N) := ⟨_, rfl⟩
  have MT : Tendsto M atTop atTop := by
    rw [hM]
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_line C).eventually_ge_atTop (2 ^ b)] with N hN
    exact (Nat.le_log_iff_pow_le one_lt_two (by have := Nat.one_le_two_pow (n := b); omega)).2 hN
  have pw : ∀ᶠ m : ℕ in atTop, 653 * m ^ 4 ≤ 2 ^ m := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two (α := ℝ))).eventually_le_const (show (0 : ℝ) < 1 / 653 by norm_num)
    filter_upwards [h] with m hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hm
    have : (653 * m ^ 4 : ℝ) ≤ 2 ^ m := by linarith
    exact_mod_cast this
  have hD : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hlog := Real.tendsto_log_atTop.comp hD
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 4) one_pos).bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨fun N => r₁ (M N), fun N => r₂ (M N), fun N => r₃ (M N), fun N => r₅ (lineLength C N) (M N), fun p K η hη => ?_⟩
  obtain ⟨M₀, h⟩ := rare_lines reg ht 15 (K + 1)
  filter_upwards [h p, MT.eventually pw, MT.eventually_ge_atTop (max 1 M₀), (tendsto_line C).eventually_ge_atTop 1, hlog.eventually o, hD.eventually_ge_atTop 8,
    hD.eventually_ge_atTop (1 / η)] with N hN h1 h2 h3 h4 h5 h6 s hs
  have M1 : 1 ≤ M N := (le_max_left _ _).trans h2
  have big : 653 * M N ^ 4 ≤ lineLength C N := h1.trans (by rw [hM]; exact Nat.pow_log_le_self 2 (by omega))
  obtain ⟨s1, s2, s3, -, -, s5⟩ := scales M1 big
  have D8 : 8 ≤ (C.denominator N : ℕ) := by exact_mod_cast h5
  have rD : 29 * lineLength C N ^ 2 + 1 < (C.denominator N : ℕ) := by
    have hw : ((lineLength C N : ℕ) : ℝ) ≤ 4 * Real.log (C.denominator N : ℕ) ^ 2 := (log_window D8).2
    simp only [comp_apply] at h4
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_log (by linarith)] at h4
    have hw2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2
    have : (29 * lineLength C N ^ 2 + 1 : ℝ) < ((C.denominator N : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  have rr : lineLength C N ≤ lineLength C N ^ 2 := Nat.le_self_pow two_ne_zero _
  refine ⟨fun i => ?_, ?_⟩
  · have := (hs i).1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨L, hL⟩ : ∃ L : Axis → ℕ+, L = fun i => Nat.toPNat' (2 * s i) := ⟨_, rfl⟩
  have Lv : ∀ i, (L i : ℕ) = 2 * s i := fun i => by
    have : 0 < 2 * s i := by have := (hs i).1; omega
    rw [hL]; simp only [Nat.toPNat'_coe, if_pos this]
  rw [← hL]
  have hβ : 0 ≤ C.beta N p := by linarith [hN.1]
  haveI := isProbability_boxLaw C.haar hβ L
  have Z := partition_pos' C.haar hβ L
  have law := hN.2 L (fun i => by show Even ((L i : ℕ)); rw [Lv]; exact even_two_mul _) fun i => by
    rw [Lv]
    calc 2 * s i ≤ 2 * ((C.period p : ℕ) / 2 * C.denominator N) := Nat.mul_le_mul_left _ (hs i).2
      _ = 2 * ((C.period p : ℕ) / 2) * C.denominator N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have m : MeasurableSet {U : BoxConfiguration g L | ¬ Good t (r₁ (M N)) (r₂ (M N)) (r₃ (M N)) (lineLength C N) (r₅ (lineLength C N) (M N)) U} := by
    have := measurable_big (g := g) (L := L) t fun S => ¬ (Tame 1 (r₁ (M N)) (Nb 1 S) ∧ Tame 2 (r₂ (M N)) (Nb (r₁ (M N) + 2) S) ∧ Tame 2 (r₃ (M N)) (Nb (r₂ (M N) + 2) S) ∧
      Tame 1 (lineLength C N) (Nb (r₂ (M N) + r₃ (M N) + 3) S) ∧ Tame 1 (r₅ (lineLength C N) (M N)) (Nb (lineLength C N + r₂ (M N) + r₃ (M N) + 4) S))
    convert this using 3
    exact not_congr ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  have sub : {U : BoxConfiguration g L | ¬ Good t (r₁ (M N)) (r₂ (M N)) (r₃ (M N)) (lineLength C N) (r₅ (lineLength C N) (M N)) U} ⊆
      {U | ¬ Thin M₀ (15 * lineLength C N) (Big t U)} := fun U hU T => hU (good_of_thin M1 big (T.mono_right ((le_max_right _ _).trans h2) le_rfl))
  have le := (measureReal_mono sub (measure_ne_top _ _)).trans law
  unfold badW
  rw [weight_eq C.haar hβ m]
  have D0 : (0 : ℝ) < ((C.denominator N : ℕ) : ℝ) := by linarith
  calc _ ≤ (((C.denominator N : ℕ) : ℝ) ^ (K + 1))⁻¹ * partitionFunction g C.haar (C.beta N p) L * ((C.denominator N : ℕ) : ℝ) ^ K := by gcongr
    _ = (((C.denominator N : ℕ) : ℝ))⁻¹ * partitionFunction g C.haar (C.beta N p) L := by rw [pow_succ]; field_simp
    _ ≤ η * partitionFunction g C.haar (C.beta N p) L := by
      refine mul_le_mul_of_nonneg_right ?_ Z.le
      rw [inv_le_comm₀ D0 hη, ← one_div]; exact h6

/-- **The clause of `FluxBridge.md`**, section 0. -/
theorem good_rare {C : WilsonFamily g} (reg : WilsonRegularity C) {t : ℝ} (ht : 0 < t) (p : ℕ) :
    ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, ∀ (K : ℕ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∀ s : Axis → ℕ,
      (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
      (∀ i, 2 * ρ₁ N + 2 < 2 * s i ∧ 2 * ρ₃ N + 2 < 2 * s i ∧ 2 * lineLength C N + 2 < 2 * s i ∧ 2 * ρ₅ N + 2 < 2 * s i) ∧
      badW C.haar (C.beta N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun i => Nat.toPNat' (2 * s i)) * ((C.denominator N : ℕ) : ℝ) ^ K ≤
        η * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i)) := by
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h⟩ := good_rare_uniform reg ht
  exact ⟨ρ₁, ρ₂, ρ₃, ρ₅, h p⟩

end YangMills.FluxRare

#print axioms YangMills.FluxRare.chain_prob
#print axioms YangMills.FluxRare.rare_lines
#print axioms YangMills.FluxRare.rare_long
#print axioms YangMills.FluxRare.good_rare
