import MassGap.AveragedCoreSetGap
import MassGap.Rough

/-! # Contraction cannot hold across flux classes

**The mass gap is not proved, and nothing here refutes it.** What is refuted is one form of the open clause.

An update of a box that does not wind keeps the flux class. So the indicator of a class is fixed by every heat bath. If boxes contract and
heal for all pairs of allowed boundary conditions, every fixed observable is constant (`fixed_const`). So there is only one class.

* `fixed_osc`: with exceptional boundary conditions, a fixed observable oscillates at most by the error of `rare_osc` and the drift;
* `not_ruleGraded`: `RuleGraded` fails for every rule with two classes, on every torus and for every roughness;
* `not_ruleGradedCore`, `not_ruleRoughCondition`: `RuleGradedCore C κ` and `RuleRoughCondition C κ` are **false** for every group with a
  double cover, `SO(3)` among them. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open scoped Topology

/-! ## Fixed observables -/

section Fixed
variable {ι T Q X : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' : ι → Finset Q}

/-- `f` does not change when one block changes between configurations of positive weight. -/
def Invariant (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q) (f : (T → X) → ℂ) : Prop :=
  ∀ i U V, 0 < w U → 0 < w V → (∀ e, cell e ∉ Λ i → U e = V e) → f U = f V

theorem Split.bath_of_eq {D D' : Finset Q} (s : Split cell w.toFun D D') {U : T → X} (hU : 0 < w.toFun U) {c : ℂ} {f : (T → X) → ℂ}
    (h : ∀ V, 0 < w.toFun V → (∀ e, cell e ∉ D → U e = V e) → f V = c) : s.bath μ f U = c := by
  classical
  unfold Split.bath
  split_ifs with h0
  · exact h U hU fun _ _ => rfl
  have hc : (s.Z μ U : ℂ) ≠ 0 := by exact_mod_cast h0
  rw [div_eq_iff hc]
  have outer : 0 < s.outer U := by
    refine lt_of_le_of_ne (s.outer_nonneg U) fun h => ?_
    rw [s.eq, ← h, mul_zero] at hU; exact lt_irrefl _ hU
  unfold Split.num Split.Z
  rw [← integral_complex_ofReal, ← integral_const_mul]
  congr 1; funext V
  rcases (s.inner_nonneg (glue cell D U V)).eq_or_lt with hi | hi
  · rw [← hi]; simp
  · rw [h _ (by rw [s.eq, s.outer_glue]; exact mul_pos hi outer) fun e he => by simp [glue, he]]

theorem fixed_iter [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (f : Obs w) (inv : Invariant cell w.toFun Λ f) (m : ℕ) :
    ∀ U, 0 < w.toFun U → ((avg fun i => (s i).map w) ^ m) f U = f U := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction m with
  | zero => intro U _; simp
  | succ m ih =>
    intro U hU
    rw [pow_succ', Module.End.mul_apply, avg_eq s _ hU]
    have e : ∀ i, heat μ cell w.toFun (Λ i) (((avg fun i => (s i).map w) ^ m) f).1 U = f U := fun i => by
      rw [(s i).heat_eq _ hU]
      exact (s i).bath_of_eq hU fun V hV hUV => (ih V hV).trans (inv i U V hU hV hUV).symm
    rw [sum_congr rfl fun i _ => e i, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end Fixed

section Torus
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- **A fixed observable is nearly constant**, if boxes contract and heal for boundary conditions in `G`. -/
theorem fixed_osc [MeasurableEq X] {w : Weight T μ} {h : Site P → (T → X) → ℝ} {G : Set (T → X)} (hG : MeasurableSet G)
    {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ)) (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (g1 : ContractsOn μ cell w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : HealsOn μ cell w.toFun G (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    (f : Obs w) (hf : ∀ U, ‖f U‖ ≤ 1) (inv : Invariant cell w.toFun (fun i : Site P => ball i R) f) (m : ℕ)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) :
    ‖f U - f V‖ ≤ 2 * Fintype.card (Site P) * Real.exp (-(healRate δ c₀ / Fintype.card (Site P))) ^ m *
      (1 + (∑ y, h y U + ∑ y, h y V) / B) + (drift s G m U + drift s G m V) := by
  classical
  obtain ⟨c1, c2, c3, c4⟩ := front_small hP hc hc1 hB hφ small
  have ne : ∀ y : Site P, (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  obtain ⟨a, β, -, β0, osc, ha, hb⟩ := rare_osc (front P R hP hc hc1) hG s (fun i U hU => (s i).Z_pos (pos i U hU)) rough
    hB hδ hc hc1 (fun y i hi W W' hW => near y W W' fun d hd => hW d fun hd' => hi (mem_ball.2 fun a => by
      have := ball_near (mem_ball_comm.1 hd') (mem_ball_comm.1 hd) a
      omega)) g1 g2 (fun z => ⟨z, mem_ball.2 fun a => by simp [cdist]⟩) ne c1 c2 c3 c4 f hf m
  set E := 2 * (Fintype.card (Site P) : ℝ) * Real.exp (-(healRate δ c₀ / Fintype.card (Site P))) ^ m with hE
  have key := osc U V hU hV
  rw [fixed_iter s f inv m U hU, fixed_iter s f inv m V hV] at key
  have h0 : ∀ W y, 0 ≤ h y W := fun W y => (rough y).nonneg W
  have S0 : 0 ≤ ∑ y, h y U + ∑ y, h y V := add_nonneg (sum_nonneg fun y _ => h0 U y) (sum_nonneg fun y _ => h0 V y)
  have b1 : ∑ y, β y * (h y U + h y V) ≤ (∑ y, β y) * (∑ y, h y U + ∑ y, h y V) := by
    rw [← sum_add_distrib, sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (single_le_sum (f := fun y => h y U + h y V)
      (fun y _ => add_nonneg (h0 U y) (h0 V y)) (mem_univ y)) (β0 y)
  have b2 : ∑ y, β y ≤ E / B := by rw [le_div_iff₀ hB]; linarith
  have b3 := mul_le_mul_of_nonneg_right b2 S0
  have b4 : E / B * (∑ y, h y U + ∑ y, h y V) = E * ((∑ y, h y U + ∑ y, h y V) / B) := by ring
  rw [mul_add, mul_one]
  linarith

theorem drift_univ {w : Weight T μ} {ι : Type*} [Fintype ι] {Λ Λ' : ι → Finset (Site P)} (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (m : ℕ) :
    ∀ U, drift s Set.univ m U = 0 := by
  induction m with
  | zero => intro U; rfl
  | succ m ih =>
    intro U
    have e : drift s Set.univ m = fun _ => 0 := funext ih
    have : ∀ i, bathR s i (fun _ => 0) U = 0 := fun i => by
      unfold bathR Split.bath Split.num; simp
    show (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (drift s Set.univ m) U + Set.indicator Set.univᶜ (fun _ => 2) U = 0
    rw [e, sum_eq_zero fun i _ => this i]; simp

/-- **Without exceptions a fixed observable is constant.** No assumption on the size of the roughness. -/
theorem fixed_const [MeasurableEq X] {w : Weight T μ} {h : Site P → (T → X) → ℝ}
    {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ)) (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (g1 : GradedContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    (f : Obs w) (hf : ∀ U, ‖f U‖ ≤ 1) (inv : Invariant cell w.toFun (fun i : Site P => ball i R) f)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) : f U = f V := by
  have g1' : ContractsOn μ cell w.toFun Set.univ (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ := by
    obtain ⟨k, φ, k0, φ0, k1, k2⟩ := g1
    exact ⟨k, φ, k0, φ0, fun i U V _ _ => k1 i U V, k2⟩
  have g2' : HealsOn μ cell w.toFun Set.univ (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀ := by
    obtain ⟨c, c0, c1, c2, c3⟩ := g2
    exact ⟨c, c0, c1, c2, fun y U _ => c3 y U⟩
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := 1 + (∑ y, h y U + ∑ y, h y V) / B with hK
  set r : ℝ := Real.exp (-(healRate δ c₀ / Fintype.card (Site P))) with hr
  have r1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]; exact neg_lt_zero.2 (div_pos (healRate_pos hδ hc1) hn)
  have key : ∀ m : ℕ, ‖f U - f V‖ ≤ 2 * Fintype.card (Site P) * r ^ m * K := fun m => by
    have := fixed_osc MeasurableSet.univ hP s pos rough near hδ hc hc1 hB hφ small g1' g2' f hf inv m hU hV
    rwa [drift_univ, drift_univ, add_zero, add_zero] at this
  have lim : Tendsto (fun m : ℕ => 2 * (Fintype.card (Site P) : ℝ) * r ^ m * K) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le r1).const_mul (2 * (Fintype.card (Site P) : ℝ))).mul_const K
    rwa [mul_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' lim key))

end Torus

/-! ## The rule as one weight -/

section Rule
open YangMills.Transfer YangMills.FluxReach.RefereeGraded
variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N))

/-- All allowed configurations together have the Markov property. -/
def CellRule.goodSplit (c : Site (C.period p)) (r : ℕ) :
    Split (linkCell (C.period p) (C.denominator N)) (R.good.indicator fun _ => (1 : ℝ)) (ball c r) (thick (ball c r)) where
  inner := (R.inside c r).indicator fun _ => 1
  outer := {U | ∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b}.indicator fun _ => 1
  inner_meas := haveI := borel_configuration (g := g) (side C N p)
    measurable_const.indicator (R.isOpen_inside c r).measurableSet
  outer_meas := haveI := borel_configuration (g := g) (side C N p)
    measurable_const.indicator (by
      have : {U : Configuration g (side C N p) | ∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b} =
          ⋂ b, ⋂ (_ : ¬ CellRule.Meets c r b), R.ok b := by ext; simp
      rw [this]
      exact (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => R.isOpen b).measurableSet)
  inner_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  outer_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  inner_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  outer_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  eq U := by
    classical
    have : U ∈ R.good ↔ U ∈ R.inside c r ∧ U ∈ {U | ∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b} :=
      ⟨fun h => ⟨fun b _ => h b, fun b _ => h b⟩, fun h b => by
        by_cases hb : CellRule.Meets c r b
        exacts [h.1 b hb, h.2 b hb]⟩
    simp only [Set.indicator, this]
    by_cases h1 : U ∈ R.inside c r <;> by_cases h2 : U ∈ {U | ∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b} <;> simp [h1, h2]
  inner_local U V h := by
    classical
    have key : ∀ U V : Configuration g (side C N p), (∀ e, linkCell (C.period p) (C.denominator N) e ∈ thick (ball c r) → U e = V e) →
        U ∈ R.inside c r → V ∈ R.inside c r := fun U V h hU b hb => by
      obtain ⟨y, hy, hyb⟩ := hb
      exact R.loc b U V (fun e he => h e (mem_thick.2 ⟨y, hy, window_close hyb he⟩)) (hU b ⟨y, hy, hyb⟩)
    have : U ∈ R.inside c r ↔ V ∈ R.inside c r := ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp [Set.indicator, this]
  outer_local U V h := by
    classical
    have key : ∀ U V : Configuration g (side C N p), (∀ e, linkCell (C.period p) (C.denominator N) e ∉ ball c r → U e = V e) →
        (∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b) → ∀ b, ¬ CellRule.Meets c r b → V ∈ R.ok b := fun U V h hU b hb =>
      R.loc b U V (fun e he => h e fun hy => hb ⟨_, hy, he⟩) (hU b hb)
    have : (∀ b, ¬ CellRule.Meets c r b → U ∈ R.ok b) ↔ ∀ b, ¬ CellRule.Meets c r b → V ∈ R.ok b :=
      ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp only [Set.indicator, Set.mem_setOf_eq, this]

theorem ruleDensity_pos_iff {U : Configuration g (side C N p)} : 0 < ruleDensity R U ↔ U ∈ R.good := by
  classical
  unfold ruleDensity
  by_cases h : U ∈ R.good <;> simp [h, boltzmann, Real.exp_pos]

/-- The Boltzmann weight on the allowed configurations. -/
def CellRule.weight (_h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) : Weight (Site (side C N p) × Axis) C.haar where
  toFun := ruleDensity R
  meas := haveI := borel_configuration (g := g) (side C N p)
    (measurable_const.indicator R.isOpen_good.measurableSet).mul (measurable_boltzmann _)
  nonneg U := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) U) (Real.exp_pos _).le
  bdd := by
    obtain ⟨M, hM⟩ := (wholeSector C N p).weight.bdd
    refine ⟨M, fun U => le_trans ?_ (hM U)⟩
    exact mul_le_mul_of_nonneg_right (Set.indicator_le_self' (fun _ _ => zero_le_one) U) (Real.exp_pos _).le
  pos := by
    classical
    haveI := C.probability; haveI := C.invariantHaar
    haveI := borel_configuration (g := g) (side C N p)
    haveI := Transfer.secondCountable_image g
    obtain ⟨U, hU⟩ := ne
    obtain ⟨M, hM⟩ := (wholeSector C N p).weight.bdd
    have n0 : ∀ W, 0 ≤ ruleDensity R W := fun W => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) W) (Real.exp_pos _).le
    have ms : Measurable (ruleDensity R) := (measurable_const.indicator R.isOpen_good.measurableSet).mul (measurable_boltzmann _)
    rw [integral_pos_iff_support_of_nonneg n0 (Integrable.of_bound ms.aestronglyMeasurable M (Eventually.of_forall fun W => by
      rw [Real.norm_of_nonneg (n0 W)]
      exact (mul_le_mul_of_nonneg_right (Set.indicator_le_self' (fun _ _ => zero_le_one) W) (Real.exp_pos _).le).trans (hM W)))]
    exact (R.isOpen_good.measure_pos _ ⟨U, hU⟩).trans_le (measure_mono fun W hW => ((ruleDensity_pos_iff R).2 hW).ne')

def CellRule.splits (h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) (r : ℕ) (c : Site (C.period p)) :
    Split (linkCell (C.period p) (C.denominator N)) (R.weight h4 ne).toFun (ball c r) (thick (ball c r)) :=
  (R.goodSplit c r).mul (splitWilson (C.period p) (C.denominator N) (C.beta N p) (ball c r))

theorem CellRule.boxes_pos (h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) (r : ℕ) (c : Site (C.period p))
    (U : Configuration g (side C N p)) (hU : 0 < (R.weight h4 ne).toFun U) :
    0 < ∫ W, (R.weight h4 ne).toFun (glue (linkCell (C.period p) (C.denominator N)) (ball c r) U W) ∂(Measure.pi fun _ => C.haar) := by
  classical
  haveI := C.probability; haveI := C.invariantHaar
  haveI := Transfer.secondCountable_image g
  haveI := borel_configuration (g := g) (side C N p)
  set w := R.weight h4 ne with hw
  let Γ : Configuration g (side C N p) → Configuration g (side C N p) := fun W => glue (linkCell (C.period p) (C.denominator N)) (ball c r) U W
  have cΓ : Continuous Γ := continuous_pi fun e => by
    by_cases he : linkCell (C.period p) (C.denominator N) e ∈ ball c r
    · simpa [Γ, glue, he] using continuous_apply e
    · simpa [Γ, glue, he] using continuous_const
  have n0 : ∀ W, 0 ≤ w.toFun (Γ W) := fun W => w.nonneg _
  have int : Integrable (fun W => w.toFun (Γ W)) (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    obtain ⟨M, hM⟩ := w.bdd
    exact Integrable.of_bound (w.meas.comp cΓ.measurable).aestronglyMeasurable M (Eventually.of_forall fun W => by
      rw [Real.norm_of_nonneg (n0 W)]; exact hM _)
  show 0 < ∫ W, w.toFun (Γ W) ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)
  rw [integral_pos_iff_support_of_nonneg n0 int]
  refine ((R.isOpen_good.preimage cΓ).measure_pos _ ⟨U, ?_⟩).trans_le (measure_mono fun W hW => ((ruleDensity_pos_iff R).2 hW).ne')
  show Γ U ∈ R.good
  have : Γ U = U := by funext e; simp [Γ, glue]
  rw [this]; exact (ruleDensity_pos_iff R).1 hU

/-- The indicator of a class. -/
def CellRule.label (h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) (q : Quot R.Step) : Obs (R.weight h4 ne) :=
  ⟨(R.cls q).indicator fun _ => 1, haveI := borel_configuration (g := g) (side C N p)
    measurable_const.indicator (R.isOpen_cls h4 q).measurableSet, 1, fun U => by
      classical
      by_cases h : U ∈ R.cls q <;> simp [h]⟩

theorem CellRule.label_le (h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) (q : Quot R.Step) (U) : ‖R.label h4 ne q U‖ ≤ 1 := by
  classical
  show ‖(R.cls q).indicator (fun _ => (1 : ℂ)) U‖ ≤ 1
  by_cases h : U ∈ R.cls q <;> simp [h]

theorem CellRule.label_inv (h4 : 4 ≤ (C.period p : ℕ)) (ne : R.good.Nonempty) (q : Quot R.Step) {r : ℕ} (hr : 2 * r + 4 ≤ (C.period p : ℕ)) :
    Invariant (linkCell (C.period p) (C.denominator N)) (R.weight h4 ne).toFun (fun i : Site (C.period p) => ball i r) (R.label h4 ne q) := by
  classical
  intro i U V hU hV h
  have gU := (ruleDensity_pos_iff R).1 hU
  have gV := (ruleDensity_pos_iff R).1 hV
  have e : Quot.mk R.Step U = Quot.mk R.Step V := Quot.sound ⟨gU, gV, i, r, hr, h⟩
  have : U ∈ R.cls q ↔ V ∈ R.cls q := ⟨fun h => ⟨gV, e ▸ h.2⟩, fun h => ⟨gU, e.symm ▸ h.2⟩⟩
  show (R.cls q).indicator (fun _ => (1 : ℂ)) U = (R.cls q).indicator (fun _ => 1) V
  simp only [Set.indicator, this]

/-- **The graded criterion for a rule leaves one class.** -/
theorem one_class_of_ruleGraded {r : ℕ} (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify r c₀ * B * φ₀ ≤ δ) {h : Site (C.period p) → Configuration g (side C N p) → ℝ}
    (gr : RuleGraded R r δ c₀ B φ₀ h) {U V : Configuration g (side C N p)} (hU : U ∈ R.good) (hV : V ∈ R.good) :
    Quot.mk R.Step U = Quot.mk R.Step V := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  have h4 : 4 ≤ (C.period p : ℕ) := by omega
  have ne : R.good.Nonempty := ⟨U, hU⟩
  obtain ⟨rough, near, h1, h2⟩ := gr
  have key := fixed_const (w := R.weight h4 ne) (by omega) (R.splits h4 ne r) (R.boxes_pos h4 ne r) rough near hδ hc hc1 hB hφ small h1 h2
    (R.label h4 ne (Quot.mk _ U)) (R.label_le h4 ne _) (R.label_inv h4 ne _ hr) ((ruleDensity_pos_iff R).2 hU) ((ruleDensity_pos_iff R).2 hV)
  have key : (R.cls (Quot.mk _ U)).indicator (fun _ => (1 : ℂ)) U = (R.cls (Quot.mk _ U)).indicator (fun _ => 1) V := key
  rw [Set.indicator_of_mem (show U ∈ R.cls (Quot.mk _ U) from ⟨hU, rfl⟩)] at key
  by_contra hne
  rw [Set.indicator_of_notMem fun h => hne h.2.symm] at key
  exact one_ne_zero key

/-- **The graded criterion fails for every rule with two classes**, for every roughness. -/
theorem not_ruleGraded {r : ℕ} (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify r c₀ * B * φ₀ ≤ δ) (h : Site (C.period p) → Configuration g (side C N p) → ℝ)
    {U V : Configuration g (side C N p)} (hU : U ∈ R.good) (hV : V ∈ R.good) (ne : Quot.mk R.Step U ≠ Quot.mk R.Step V) :
    ¬ RuleGraded R r δ c₀ B φ₀ h := fun gr => ne (one_class_of_ruleGraded R hr hδ hc hc1 hB hφ small gr hU hV)

end Rule
end YangMills.LocalBox

/-! ## The double covers -/

namespace YangMills.FluxReach
open MeasureTheory Filter Finset
open YangMills.Transfer YangMills.LocalBox YangMills.FluxReach.RefereeGraded

variable {g : GaugeGroup}

/-- Two allowed configurations of different flux, at every small spacing. -/
theorem exists_two_classes (κ : DoubleCover g) : ∃ D₀ : ℕ, ∀ P D : ℕ+, 4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) →
    ∃ U V, U ∈ (lineRule κ.toCover P D (D / 2)).good ∧ V ∈ (lineRule κ.toCover P D (D / 2)).good ∧
      Quot.mk (lineRule κ.toCover P D (D / 2)).Step U ≠ Quot.mk _ V := by
  obtain ⟨ε, hε, hcl⟩ := clean_of_near κ
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / ε)
  refine ⟨24 + M, fun P D hP hD => ?_⟩
  have hl2 : 2 ≤ (P * D : ℕ+).val := by rw [show (P * D : ℕ+).val = (P : ℕ) * D from rfl]; nlinarith
  have hD1 : (1 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hr : Real.pi / ((D : ℕ) : ℝ) ^ 2 < ε := by
    have h1 : (M : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ (D : ℕ))
    rw [div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hε).1 (hM.trans_le h1)
    have h3 : ((D : ℕ) : ℝ) * ε ≤ ((D : ℕ) : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε.le
    linarith
  have cl : ∀ φ c, sconf κ P D φ ∈ clean κ.toCover c := fun φ c =>
    hcl _ hl2 _ (sref P D φ) (fun _ => rfl) c fun q _ => ⟨_, (sref_small hP φ q.1 q.2).trans_lt hr⟩
  have good : ∀ φ, sconf κ P D φ ∈ (lineRule κ.toCover P D (D / 2)).good := fun φ b A hA => by
    obtain ⟨c, hc, -⟩ := hA.2.2
    exact ⟨c, hc, cl φ c⟩
  refine ⟨_, _, good 0, good 1, fun h => ?_⟩
  have fl := congrArg (Quot.lift (fun U : Configuration g (P * D) => flux κ U {(0 : Axis), (1 : Axis)})
    fun U V h => flux_step κ (by omega) h _) h
  let q : Directions := ⟨((0 : Axis), (1 : Axis)), by decide⟩
  have fl : flux κ (sconf κ P D 0) {q.val.1, q.val.2} = flux κ (sconf κ P D 1) {q.val.1, q.val.2} := fl
  rw [sref_flux κ hP (by omega) 0 (cl 0) q, sref_flux κ hP (by omega) 1 (cl 1) q] at fl
  exact zero_ne_one fl

/-- **`RuleGradedCore` is false** for every group with a double cover by `SU(2)`. -/
theorem not_ruleGradedCore (C : WilsonFamily g) (κ : DoubleCover g) : ¬ RuleGradedCore C κ := by
  rintro ⟨r, δ, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, box⟩
  obtain ⟨D₀, H⟩ := exists_two_classes κ
  have dl : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  obtain ⟨p, hp, hP⟩ := (box.and (C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * r + 4))).exists
  have hP : 2 * r + 4 ≤ (C.period p : ℕ) := hP
  obtain ⟨N, ⟨h, gr, -⟩, hD⟩ := (hp.and_eventually (dl.eventually_ge_atTop D₀)).exists
  obtain ⟨U, V, hU, hV, ne⟩ := H (C.period p) (C.denominator N) (by omega) hD
  exact not_ruleGraded (fluxRule C κ.toCover N p) hP h1 h2 h3 h4 h5 h6 h hU hV ne gr

/-- **`RuleRoughCondition` is false** too. -/
theorem not_ruleRoughCondition (C : WilsonFamily g) (κ : DoubleCover g) : ¬ Roughness.RuleRoughCondition C κ := fun h =>
  not_ruleGradedCore C κ (Roughness.ruleGradedCore_of_rough κ h)

end YangMills.FluxReach

#print axioms YangMills.LocalBox.fixed_osc
#print axioms YangMills.LocalBox.fixed_const
#print axioms YangMills.LocalBox.not_ruleGraded
#print axioms YangMills.FluxReach.not_ruleGradedCore
#print axioms YangMills.FluxReach.not_ruleRoughCondition
