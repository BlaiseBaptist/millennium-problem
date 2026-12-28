import MassGap.OneCellGap

/-! # Second reading of the one-cell clause: `Joins` is false for the Wilson family

**The mass gap is not proved, and nothing here refutes it.** What is refuted is the open clause `PathCore`, so also `FluxPaths` and `CoverPaths`.

A link `e` in the first layer of a cell lies in a plaquette whose three other links lie in other cells. A change of one cell that keeps this plaquette
small moves `e` only a little. A path has at most `A` steps, and `A` is fixed **before** the spacing. The configurations on the path have density at most
`A`, so at small spacing the plaquette is small all along the path. So the path cannot join two independent configurations, whose links at `e` are far
apart.

* `joins_bound`: the abstract inequality;
* `not_joins_of_conserved`: `Joins` fails if a quantity seen in `Z` is conserved by allowed one-cell changes;
* `not_joins_tied`: an example;
* `steps_separate`: in `StepsDown` the charge of a pair is at least `1 / τ` if a box next to the changed cell can tell the two configurations apart;
* `not_pathCore`: `PathCore` is false for every infinite gauge group, for all sectors, cores with rare complement, and labels;
* `not_fluxPaths`, `not_coverPaths`: the clauses of `OneCellGap.lean` are false for the published families. The last three are in
  `OneCellRefereeWilson.lean`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell.Referee
open MeasureTheory Filter Finset
open YangMills.LocalBox
open scoped Topology

/-! ## The abstract inequality -/

section Abstract
variable {T Q X : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {cell : T → Q} {w : Weight T μ} {Z : Set T} {c : (T → X) → (T → X) → ℝ} {K M τ : ℝ}

theorem ind_rough {B : Set (T → X)} (mB : MeasurableSet B) : Rough (B.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator mB, Set.indicator_nonneg fun _ _ => zero_le_one, 1, Set.indicator_le_self' fun _ _ => zero_le_one⟩

/-- **A path of few short steps joins only near configurations.** `D` is a distance seen in `Z`, `B` the set where a step may be long. `κ` bounds the
probability that an independent configuration is near a given one. -/
theorem joins_bound {D : (T → X) → (T → X) → ℝ} (mD : Measurable fun q : (T → X) × (T → X) => D q.1 q.2)
    (tri : ∀ U V W, D U W ≤ D U V + D V W) (same : ∀ U V, (∀ e ∈ Z, U e = V e) → D U V ≤ 0)
    {B : Set (T → X)} (mB : MeasurableSet B) {ε κ : ℝ} (hε : 0 ≤ ε)
    (short : ∀ U V, Near cell w.toFun U V → U ∉ B → V ∉ B → D U V ≤ ε)
    (spread : ∀ V, ‖w.mean ({U | D U V ≤ M * ε}.indicator fun _ => (1 : ℂ))‖ ≤ κ) (J : Joins cell w Z c K M τ) :
    1 ≤ τ + M * w.meanR (B.indicator fun _ => 1) + κ := by
  classical
  obtain ⟨γ, ℓ, bad, W, law, fin⟩ := J
  haveI := W.prob
  have m0 : Measurable fun p : (ℕ → T → X) × (T → X) => (p.1 0, p.2) := (W.meas 0).prodMk measurable_snd
  set S : Set ((T → X) × (T → X)) := {q | D q.1 q.2 ≤ M * ε} with hS
  have mS : MeasurableSet S := measurableSet_le mD measurable_const
  set S' := (fun p : (ℕ → T → X) × (T → X) => (p.1 0, p.2)) ⁻¹' S with hS'
  have mS' : MeasurableSet S' := m0 mS
  -- near pairs
  have near : γ.real S' ≤ κ := by
    have h := law (fun U V => S.indicator (fun _ => (1 : ℂ)) (U, V)) ⟨measurable_const.indicator mS, fun U V => by
      by_cases h : (U, V) ∈ S <;> simp [h]⟩
    have e : ∫ p, S.indicator (fun _ => (1 : ℂ)) (p.1 0, p.2) ∂γ = ((γ.real S' : ℝ) : ℂ) := by
      rw [show (fun p : (ℕ → T → X) × (T → X) => S.indicator (fun _ => (1 : ℂ)) (p.1 0, p.2)) = S'.indicator fun _ => 1 from rfl,
        integral_indicator mS', setIntegral_const]; simp
    rw [e] at h
    have h2 := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h2
    rw [h2]
    exact w.norm_mean_le fun V _ => spread V
  -- the path is short
  have len : (ℓ : ℝ) + 1 ≤ M := by
    have h := W.typical (fun _ => 1) ⟨measurable_const, fun _ => zero_le_one, 1, fun _ => le_rfl⟩
    have e : w.meanR (fun _ => 1) = 1 := by simp [Weight.meanR, w.mean_const 1]
    simpa [e] using h
  have rB := ind_rough mB
  have i2 : ∀ j, Integrable (fun p : (ℕ → T → X) × (T → X) => B.indicator (fun _ => (1 : ℝ)) (p.1 j)) γ := fun j =>
    Integrable.of_bound (rB.meas.comp (W.meas j)).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      by_cases h : p.1 j ∈ B <;> simp [h])
  have i3 : Integrable (bad.indicator fun _ => (1 : ℝ)) γ := (integrable_const _).indicator W.bad_meas
  have far : γ.real S'ᶜ ≤ τ + M * w.meanR (B.indicator fun _ => 1) := by
    have i4 := i3.add (integrable_finsetSum (range (ℓ + 1)) fun j _ => i2 j)
    have h : ∫ p, S'ᶜ.indicator (fun _ => (1 : ℝ)) p ∂γ ≤
        ∫ p, (bad.indicator (fun _ => (1 : ℝ)) p + ∑ j ∈ range (ℓ + 1), B.indicator (fun _ => (1 : ℝ)) (p.1 j)) ∂γ := by
      refine integral_mono_ae ((integrable_const _).indicator mS'.compl) i4 ?_
      filter_upwards [W.step, fin] with p st fi
      have s0 : 0 ≤ ∑ j ∈ range (ℓ + 1), B.indicator (fun _ => (1 : ℝ)) (p.1 j) := sum_nonneg fun j _ => rB.nonneg _
      by_cases hp : p ∈ S'
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp)]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p) s0
      rw [Set.indicator_of_mem (Set.mem_compl hp)]
      by_cases hb : p ∈ bad
      · rw [Set.indicator_of_mem hb]; linarith
      rw [Set.indicator_of_notMem hb, zero_add]
      by_contra hn
      have all : ∀ j ≤ ℓ, p.1 j ∉ B := fun j hj hB => hn (by
        have := single_le_sum (f := fun j => B.indicator (fun _ => (1 : ℝ)) (p.1 j)) (fun j _ => rB.nonneg _) (mem_range.2 (Nat.lt_succ_of_le hj))
        simpa [hB] using this)
      have key : ∀ k ≤ ℓ, D (p.1 0) (p.1 k) ≤ k * ε := fun k => by
        induction k with
        | zero => intro _; simpa using same (p.1 0) (p.1 0) fun _ _ => rfl
        | succ k ih =>
          intro hk
          have h1 := tri (p.1 0) (p.1 k) (p.1 (k + 1))
          have h2 := short _ _ (st hb k (by omega)) (all k (by omega)) (all (k + 1) hk)
          have h3 := ih (by omega)
          push_cast; linarith
      have h1 := tri (p.1 0) (p.1 ℓ) p.2
      have h2 := key ℓ le_rfl
      have h3 := same _ _ (fi hb)
      have h4 : (ℓ : ℝ) * ε ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith) hε
      exact hp (show D (p.1 0) p.2 ≤ M * ε by linarith)
    rw [integral_indicator mS'.compl, setIntegral_const, integral_add i3 (integrable_finsetSum _ fun j _ => i2 j), integral_indicator W.bad_meas,
      setIntegral_const] at h
    simp only [smul_eq_mul, mul_one] at h
    linarith [W.typical _ rB, W.bad_le]
  have tot := measureReal_add_measureReal_compl (μ := γ) mS'
  rw [probReal_univ] at tot
  linarith

/-- **A conserved quantity makes `Joins` fail**, as it must. `f` is seen in `Z` and no allowed one-cell change alters it. Example: independent rings with a
conserved value, `κ = 1 / 2`. -/
theorem not_joins_of_conserved {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] {f : (T → X) → E}
    (mf : Measurable f) (seen : ∀ U V, (∀ e ∈ Z, U e = V e) → f U = f V) (cons : ∀ U V, Near cell w.toFun U V → f U = f V) {κ : ℝ}
    (spread : ∀ a, ‖w.mean ({U | f U = a}.indicator fun _ => (1 : ℂ))‖ ≤ κ) (small : τ + κ < 1) : ¬ Joins cell w Z c K M τ := by
  classical
  intro J
  have m2 : MeasurableSet {q : (T → X) × (T → X) | f q.1 = f q.2} := by
    have : {q : (T → X) × (T → X) | f q.1 = f q.2} = ⋃ a, (f ⁻¹' {a}) ×ˢ (f ⁻¹' {a}) := by
      ext q; simp [eq_comm]
    rw [this]
    exact MeasurableSet.iUnion fun a => (mf (measurableSet_singleton a)).prod (mf (measurableSet_singleton a))
  have h := joins_bound (B := ∅) (D := fun U V => if f U = f V then 0 else 1) (ε := 0) (κ := κ) (Measurable.ite m2 measurable_const measurable_const)
    (fun U V W => by
      by_cases h1 : f U = f V <;> by_cases h2 : f V = f W
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [← h2, h1]
      · simp only [h1, h2, if_false]; split_ifs <;> norm_num) (fun U V h => by simp [seen U V h]) MeasurableSet.empty le_rfl
    (fun U V n _ _ => by simp [cons U V n]) (fun V => by
      refine le_of_eq_of_le (congrArg (fun s : Set (T → X) => ‖w.mean (s.indicator fun _ => (1 : ℂ))‖) ?_) (spread (f V))
      ext U
      by_cases h : f U = f V <;> simp [h]) J
  have z : w.meanR (fun _ => 0) = 0 := by simp [Weight.meanR, w.mean_const 0]
  simp only [Set.indicator_empty, z, mul_zero, add_zero] at h
  linarith

end Abstract

/-! ## What `StepsDown` asks of the charge -/

section Separate
variable {ι T Q X : Type*} [Fintype ι] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {cell : T → Q} {w : Weight T μ}

theorem heat_congr (v : (T → X) → ℝ) (D : Finset Q) {f f' : (T → X) → ℂ} {U : T → X} (h : ∀ W, (∀ e, cell e ∉ D → W e = U e) → f W = f' W) :
    heat μ cell v D f U = heat μ cell v D f' U := by
  classical
  have h1 : ∀ V, f (glue cell D U V) = f' (glue cell D U V) := fun V => h _ fun e he => by simp [glue, he]
  unfold heat
  simp_rw [h1, h U fun _ _ => rfl]

theorem heat_one (v : (T → X) → ℝ) (D : Finset Q) (U : T → X) : heat μ cell v D (fun _ => (1 : ℂ)) U = 1 := by
  classical
  unfold heat
  split_ifs with h
  · rfl
  · simp_rw [one_mul]
    rw [integral_complex_ofReal, div_self (Complex.ofReal_ne_zero.2 h)]

/-- **A box that sees the changed cell from outside makes the charge large.** The path must pass from the outside of `U` to the outside of `V` in one step,
and in this step the inside does not change. So if `B`, an event inside the box, is improbable after `U` and its complement is improbable after `V`,
then `c U V` is about `1 / τ`. -/
theorem steps_separate [MeasurableSingletonClass X] {Λ : ι → Finset Q} {G : Set (T → X)} {c : (T → X) → (T → X) → ℝ} {δ M τ : ℝ}
    (h : StepsDown μ cell w.toFun Λ G c δ M τ) {U V : T → X} (hU : U ∈ G) (hV : V ∈ G) (n : Near cell w.toFun U V) (i : ι)
    (out : ∃ e, cell e ∉ Λ i ∧ U e ≠ V e) {B : Set (T → X)} (mB : MeasurableSet B)
    (loc : ∀ W W' : T → X, (∀ e, cell e ∈ Λ i → W e = W' e) → (W ∈ B ↔ W' ∈ B)) :
    1 ≤ τ * c U V + M * (heatR μ cell w.toFun (Λ i) (B.indicator fun _ => 1) U + heatR μ cell w.toFun (Λ i) (Bᶜ.indicator fun _ => 1) V) := by
  classical
  obtain ⟨d, hd, neq⟩ := out
  obtain ⟨a, -, W⟩ := h U V hU hV (fun e => neq (congrFun e d)) n
  obtain ⟨γ, ℓ, bad, W, e0, e1⟩ := W i
  haveI := W.prob
  let E : (T → X) → Set (T → X) := fun U => {W | ∀ e, cell e ∉ Λ i → W e = U e}
  have mE : ∀ U, MeasurableSet (E U) := fun U => by
    have : E U = ⋂ e, ⋂ (_ : cell e ∉ Λ i), {W | W e = U e} := by ext; simp [E]
    rw [this]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => (measurable_pi_apply e) (measurableSet_singleton _)
  have dj : ∀ W, W ∈ E U → W ∉ E V := fun W h1 h2 => neq ((h1 d hd).symm.trans (h2 d hd))
  have hc : ∀ (S : Set (T → X)) W, (((S.indicator (fun _ => (1 : ℝ)) W : ℝ)) : ℂ) = S.indicator (fun _ => (1 : ℂ)) W := fun S W => by
    by_cases h : W ∈ S <;> simp [h]
  have mem : ∀ {S : Set (T → X)}, MeasurableSet S → S.indicator (fun _ => (1 : ℂ)) ∈ bounded T X := fun {S} mS =>
    ⟨measurable_const.indicator mS, 1, fun W => by by_cases h : W ∈ S <;> simp [h]⟩
  -- the ends have the right outside
  have full : ∀ {S : Set (T → X)} (j : ℕ), MeasurableSet S → ∫ p, S.indicator (fun _ => (1 : ℂ)) (p j) ∂γ = 1 → ∀ᵐ p ∂γ, p j ∈ S := fun {S} j mS h => by
    have mj : MeasurableSet ((fun p : ℕ → T → X => p j) ⁻¹' S) := (measurable_pi_apply j) mS
    rw [show (fun p : ℕ → T → X => S.indicator (fun _ => (1 : ℂ)) (p j)) = ((fun p : ℕ → T → X => p j) ⁻¹' S).indicator fun _ => 1 from rfl,
      integral_indicator mj, setIntegral_const] at h
    have h : γ.real ((fun p : ℕ → T → X => p j) ⁻¹' S) = 1 := by
      have h := congrArg Complex.re h
      simpa using h
    have h2 : γ ((fun p : ℕ → T → X => p j) ⁻¹' S) = 1 := by
      rw [← ENNReal.ofReal_one, ← h, ofReal_measureReal]
    exact (mem_ae_iff_prob_eq_one mj).2 h2
  have start := full 0 (mE U) (by
    rw [e0 _ (mem (mE U)), heat_congr (f' := fun _ => 1) _ _ fun W hW => Set.indicator_of_mem (show W ∈ E U from hW) _, heat_one])
  have stop := full ℓ (mE V) (by
    rw [e1 _ (mem (mE V)), heat_congr (f' := fun _ => 1) _ _ fun W hW => Set.indicator_of_mem (show W ∈ E V from hW) _, heat_one])
  -- all configurations have one of the two outsides
  have mO : MeasurableSet (E U ∪ E V)ᶜ := ((mE U).union (mE V)).compl
  have zero : ∀ U', (∀ W ∈ E U', W ∈ E U ∪ E V) → heatR μ cell w.toFun (Λ i) ((E U ∪ E V)ᶜ.indicator fun _ => 1) U' = 0 := fun U' hU' => by
    unfold heatR
    rw [heat_congr (f' := fun _ => (0 : ℂ) * 1) _ _ fun W hW => by rw [hc, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hU' W hW)), zero_mul]]
    unfold heat
    split_ifs <;> simp
  have rO := ind_rough mO
  have tO := W.typical _ rO
  rw [zero U fun W h => Or.inl h, zero V fun W h => Or.inr h, add_zero, mul_zero] at tO
  have int : ∀ {S : Set (T → X)}, MeasurableSet S → Integrable (fun p : ℕ → T → X => ∑ j ∈ range (ℓ + 1), S.indicator (fun _ => (1 : ℝ)) (p j)) γ :=
    fun {S} mS => integrable_finsetSum _ fun j _ => Integrable.of_bound ((ind_rough mS).meas.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by by_cases h : p j ∈ S <;> simp [h])
  have s0 : ∀ (S : Set (T → X)) (p : ℕ → T → X), 0 ≤ ∑ j ∈ range (ℓ + 1), S.indicator (fun _ => (1 : ℝ)) (p j) := fun S p =>
    sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have onlyO := (integral_eq_zero_iff_of_nonneg (s0 _) (int mO)).1 (le_antisymm tO (integral_nonneg (s0 _)))
  -- the step where the outside changes
  set S := (E U ∩ B) ∪ (E V ∩ Bᶜ) with hS
  have mS : MeasurableSet S := ((mE U).inter mB).union ((mE V).inter mB.compl)
  have i3 : Integrable (bad.indicator fun _ => (1 : ℝ)) γ := (integrable_const _).indicator W.bad_meas
  have key : ∫ _, (1 : ℝ) ∂γ ≤ ∫ p, (bad.indicator (fun _ => (1 : ℝ)) p + ∑ j ∈ range (ℓ + 1), S.indicator (fun _ => (1 : ℝ)) (p j)) ∂γ := by
    refine integral_mono_ae (integrable_const _) (i3.add (int mS)) ?_
    filter_upwards [W.step, start, stop, onlyO] with p st p0 p1 pO
    have pO : ∑ j ∈ range (ℓ + 1), (E U ∪ E V)ᶜ.indicator (fun _ => (1 : ℝ)) (p j) = 0 := pO
    have two : ∀ j ≤ ℓ, p j ∈ E U ∪ E V := fun j hj => by
      by_contra hn
      have := (sum_eq_zero_iff_of_nonneg fun j _ => rO.nonneg (p j)).1 pO j (mem_range.2 (Nat.lt_succ_of_le hj))
      rw [Set.indicator_of_mem (Set.mem_compl hn)] at this
      exact one_ne_zero this
    by_cases hb : p ∈ bad
    · rw [Set.indicator_of_mem hb]; linarith [s0 S p]
    rw [Set.indicator_of_notMem hb, zero_add]
    obtain ⟨j, hj, a1, a2⟩ : ∃ j < ℓ, p j ∈ E U ∧ p (j + 1) ∉ E U := by
      by_contra hn
      push Not at hn
      have all : ∀ j ≤ ℓ, p j ∈ E U := fun j => by
        induction j with
        | zero => exact fun _ => p0
        | succ j ih => exact fun h => hn j (by omega) (ih (by omega))
      exact dj _ (all ℓ le_rfl) p1
    have a3 : p (j + 1) ∈ E V := (two _ (by omega)).resolve_left a2
    obtain ⟨-, -, y, hy⟩ := st hb j hj
    have yd : cell d = y := by
      by_contra hn
      exact neq ((a1 d hd).symm.trans ((hy d hn).trans (a3 d hd)))
    have same := loc (p j) (p (j + 1)) fun e he => hy e fun h => hd (yd.trans h.symm ▸ he)
    obtain ⟨k, hk, hkS⟩ : ∃ k ≤ ℓ, p k ∈ S := by
      by_cases hB : p j ∈ B
      · exact ⟨j, hj.le, Or.inl ⟨a1, hB⟩⟩
      · exact ⟨j + 1, hj, Or.inr ⟨a3, fun h => hB (same.2 h)⟩⟩
    have := single_le_sum (f := fun j => S.indicator (fun _ => (1 : ℝ)) (p j)) (fun j _ => (ind_rough mS).nonneg _) (mem_range.2 (Nat.lt_succ_of_le hk))
    simpa [hkS] using this
  have hU' : heatR μ cell w.toFun (Λ i) (S.indicator fun _ => 1) U = heatR μ cell w.toFun (Λ i) (B.indicator fun _ => 1) U := by
    unfold heatR
    rw [heat_congr _ _ fun W hW => ?_]
    have hW : W ∈ E U := hW
    by_cases h : W ∈ B <;> simp [hS, h, hW, dj W hW]
  have hV' : heatR μ cell w.toFun (Λ i) (S.indicator fun _ => 1) V = heatR μ cell w.toFun (Λ i) (Bᶜ.indicator fun _ => 1) V := by
    unfold heatR
    rw [heat_congr _ _ fun W hW => ?_]
    have hW : W ∈ E V := hW
    have hW' : W ∉ E U := fun h => dj W h hW
    by_cases h : W ∈ B <;> simp [hS, h, hW, hW']
  have t := W.typical _ (ind_rough mS)
  rw [hU', hV'] at t
  rw [integral_add i3 (int mS), integral_indicator W.bad_meas, setIntegral_const] at key
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at key
  linarith [W.bad_le]

end Separate

/-! ## A conserved value: two cells tied together -/

/-- A fair coin. -/
def fair : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fair := ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

theorem fair_one (b : Bool) : fair.real {b} = 1 / 2 := by
  cases b <;> simp [fair, Measure.real]

theorem fair_sum (F : (Bool → Bool) → ℝ) : ∫ U, F U ∂(Measure.pi fun _ : Bool => fair) = (∑ U, F U) / 4 := by
  rw [integral_fintype (Integrable.of_finite), sum_div]
  refine sum_congr rfl fun U _ => ?_
  have : (Measure.pi fun _ : Bool => fair).real {U} = 1 / 4 := by
    unfold Measure.real
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    show ∏ b, fair.real {U b} = _
    simp_rw [fair_one]; norm_num
  rw [this, smul_eq_mul]; ring

theorem sum_conf (F : (Bool → Bool) → ℝ) : ∑ U, F U = F (fun _ => true) + F (fun _ => false) + F id + F not := by
  have : (univ : Finset (Bool → Bool)) = {fun _ => true, fun _ => false, id, not} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- The two tied cells as a weight. The common value is conserved. -/
def tiedW : Weight Bool fair where
  toFun := tied
  meas := measurable_of_finite _
  nonneg U := by unfold tied; split_ifs <;> norm_num
  bdd := ⟨1, fun U => by unfold tied; split_ifs <;> norm_num⟩
  pos := by rw [fair_sum, sum_conf]; norm_num [tied]

/-- **`Joins` fails where it must**: the clause `StepsDown` holds in this model (`steps_tied`), but the two values are not joined, for every charge and
all constants with `τ < 1 / 2`. -/
theorem not_joins_tied (c : (Bool → Bool) → (Bool → Bool) → ℝ) {K M τ : ℝ} (hτ : τ < 1 / 2) :
    ¬ Joins (fun e : Bool => e) tiedW Set.univ c K M τ := by
  refine not_joins_of_conserved (f := fun U : Bool → Bool => U true) (κ := 1 / 2) (measurable_of_finite _) (fun U V h => h true trivial) ?_ ?_ (by linarith)
  · rintro U V ⟨hU, hV, y, hy⟩
    have h1 : U false = U true := by by_contra h; simp [tiedW, tied, h] at hU
    have h2 : V false = V true := by by_contra h; simp [tiedW, tied, h] at hV
    cases y
    · exact hy true (by simp)
    · show U true = V true
      rw [← h1, ← h2]; exact hy false (by simp)
  · intro a
    have e : tiedW.mean ({U | U true = a}.indicator fun _ => (1 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      have h : ∀ U : Bool → Bool, {U : Bool → Bool | U true = a}.indicator (fun _ => (1 : ℂ)) U * (tiedW.toFun U : ℂ) =
          (((if U true = a then 1 else 0) * tied U : ℝ) : ℂ) := fun U => by
        by_cases h : U true = a <;> simp [h, tiedW]
      unfold Weight.mean
      simp_rw [h]
      rw [integral_complex_ofReal, ← Complex.ofReal_div]
      congr 1
      show _ / (∫ U, tied U ∂_) = _
      rw [fair_sum, fair_sum, sum_conf, sum_conf]
      cases a <;> norm_num [tied]
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

end YangMills.OneCell.Referee
#print axioms YangMills.OneCell.Referee.joins_bound
#print axioms YangMills.OneCell.Referee.not_joins_of_conserved
#print axioms YangMills.OneCell.Referee.steps_separate
#print axioms YangMills.OneCell.Referee.not_joins_tied
