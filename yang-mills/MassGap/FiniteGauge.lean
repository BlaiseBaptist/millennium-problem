import MassGap.FiniteLocal

/-! # Exceptional boundaries block by block, up to a gauge transformation

`ContractsAt` counts the cells in which two configurations differ. Here a symmetry group acts link by link and leaves the weight alone, and
only observables that are invariant under it are compared. So after each update one of the two configurations may be moved by a
symmetry, which may depend on both. This costs nothing, and only the differences that are left are counted.

* `Sym`: a group that acts link by link, preserves the reference measure and the weight;
* `CoupledUpTo`: a joint law that has the right marginals **on invariant observables**. This is how "coupled up to gauge" composes;
* `ContractsUpTo`: contraction of blocks in this sense. The cost outside the block is counted too, since a gauge transformation may reach there;
* `contractsUpTo_of_contractsAt`: it is weaker than `ContractsAt`;
* `invariant_osc`, `joint_invariant`, `slabs_invariant`: the conclusions of `FiniteLocal.lean` for invariant observables, with the same numbers.

The good sets `G i` need not be invariant. The proof averages over the group, and the average of the exceptional set is as small as the set. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Finset YangMills.LocalBox
open scoped InnerProductSpace ComplexConjugate

theorem integral_shift {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ν : Measure α} {f : α → α} (h : MeasurePreserving f ν ν) {F : α → E} (mF : Measurable F) :
    ∫ x, F (f x) ∂ν = ∫ x, F x ∂ν := by
  rw [← integral_map (f := F) h.measurable.aemeasurable mF.aestronglyMeasurable, h.map_eq]

/-! ## A symmetry that acts link by link -/

/-- A group that acts on each link separately and preserves the measure of a link and the weight. `ρ` is its right invariant probability. -/
structure Sym (Γ : Type*) {T X : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableSpace X] (ρ : Measure Γ) (μ : Measure X)
    (w : (T → X) → ℝ) where
  act : Γ → T → X → X
  act_mul : ∀ g h e x, act (g * h) e x = act g e (act h e x)
  inj : ∀ g e, Function.Injective (act g e)
  meas : ∀ e, Measurable fun p : Γ × X => act p.1 e p.2
  pres : ∀ g e, MeasurePreserving (act g e) μ μ
  weight : ∀ g (U : T → X), w (fun e => act g e (U e)) = w U
  right : ∀ h, MeasurePreserving (fun g => g * h) ρ ρ

section Abstract
variable {Γ T X Q ι : Type*} [Group Γ] [MeasurableSpace Γ] [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι]
  [MeasurableSpace X] {ρ : Measure Γ} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ}
  {Λ Λ' : ι → Finset Q} {G : ι → Set (T → X)}

namespace Sym
variable {v : (T → X) → ℝ} (σ : Sym Γ ρ μ v)

/-- The moved configuration. -/
def move (g : Γ) (U : T → X) : T → X := fun e => σ.act g e (U e)

/-- Invariant functions. -/
def Inv {β : Type*} (f : (T → X) → β) : Prop := ∀ g U, f (σ.move g U) = f U

theorem move_mul (g h : Γ) (U : T → X) : σ.move (g * h) U = σ.move g (σ.move h U) := funext fun e => σ.act_mul g h e (U e)

theorem measurable_move : Measurable fun p : Γ × (T → X) => σ.move p.1 p.2 := measurable_pi_lambda _ fun e =>
  (σ.meas e).comp (measurable_fst.prodMk ((measurable_pi_apply e).comp measurable_snd))

theorem measurable_move' (g : Γ) : Measurable (σ.move g) := σ.measurable_move.comp measurable_prodMk_left

theorem preserving (g : Γ) : MeasurePreserving (σ.move g) (Measure.pi fun _ : T => μ) (Measure.pi fun _ : T => μ) :=
  measurePreserving_pi _ _ fun e => σ.pres g e

theorem dis_move (g : Γ) (z : Q) (U V : T → X) : dis cell z (σ.move g U) (σ.move g V) = dis cell z U V := by
  unfold dis
  congr 1
  exact propext (exists_congr fun e => and_congr_right fun _ => (σ.inj g e).ne_iff)

theorem glue_move (g : Γ) (D : Finset Q) (U V : T → X) : glue cell D (σ.move g U) (σ.move g V) = σ.move g (glue cell D U V) := by
  funext e; by_cases h : cell e ∈ D <;> simp [glue, move, h]

/-- **The heat bath is covariant.** So it maps invariant functions to invariant functions. -/
theorem heat_inv (mv : Measurable v) (D : Finset Q) {f : (T → X) → ℂ} (mf : Measurable f) (hf : σ.Inv f) : σ.Inv (heat μ cell v D f) := by
  intro g U
  have mg : ∀ W : T → X, Measurable (glue cell D W) := fun W => Split.meas_glue W
  have e1 : ∫ V, v (glue cell D (σ.move g U) V) ∂(Measure.pi fun _ : T => μ) = ∫ V, v (glue cell D U V) ∂(Measure.pi fun _ : T => μ) := by
    rw [← integral_shift (σ.preserving g) (F := fun V => v (glue cell D (σ.move g U) V)) (mv.comp (mg _))]
    congr 1; funext V
    show v (glue cell D (σ.move g U) (σ.move g V)) = _
    rw [σ.glue_move]; exact σ.weight g _
  have e2 : ∫ V, f (glue cell D (σ.move g U) V) * (v (glue cell D (σ.move g U) V) : ℂ) ∂(Measure.pi fun _ : T => μ) =
      ∫ V, f (glue cell D U V) * (v (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ) := by
    rw [← integral_shift (σ.preserving g) (F := fun V => f (glue cell D (σ.move g U) V) * (v (glue cell D (σ.move g U) V) : ℂ))
      ((mf.comp (mg _)).mul (Complex.measurable_ofReal.comp (mv.comp (mg _))))]
    congr 1; funext V
    rw [σ.glue_move, hf]
    congr 2; exact σ.weight g _
  unfold heat
  rw [e1, e2, hf]

end Sym

/-! ## Contraction up to the symmetry -/

/-- A joint law that has the two heat baths as marginals **for invariant observables**. If `(q₁, q₂)` is an ordinary coupling and `g` a
symmetry that depends on `(q₁, q₂)`, then the law of `(q₁, g q₂)` is of this kind. -/
structure CoupledUpTo {v : (T → X) → ℝ} (σ : Sym Γ ρ μ v) (cell : T → Q) (D : Finset Q) (U V : T → X)
    (γ : Measure ((T → X) × (T → X))) : Prop where
  prob : IsProbabilityMeasure γ
  left : ∀ f ∈ bounded T X, σ.Inv f → ∫ q, f q.1 ∂γ = heat μ cell v D f U
  right : ∀ f ∈ bounded T X, σ.Inv f → ∫ q, f q.2 ∂γ = heat μ cell v D f V

/-- An ordinary coupling, moved by a symmetry that depends on the pair. -/
theorem CoupledUpTo.of_moved {v : (T → X) → ℝ} (σ : Sym Γ ρ μ v) {D : Finset Q} {U V : T → X} {γ : Measure ((T → X) × (T → X))}
    (c : Coupling μ cell v D U V γ) {g : (T → X) × (T → X) → Γ} (mg : Measurable g) :
    CoupledUpTo σ cell D U V (γ.map fun q => (q.1, σ.move (g q) q.2)) := by
  haveI := c.prob
  have m : Measurable fun q : (T → X) × (T → X) => (q.1, σ.move (g q) q.2) :=
    measurable_fst.prodMk (σ.measurable_move.comp (mg.prodMk measurable_snd))
  refine ⟨Measure.isProbabilityMeasure_map m.aemeasurable, fun f hf hi => ?_, fun f hf hi => ?_⟩
  · rw [← c.left f hf]
    exact integral_map (f := fun q : (T → X) × (T → X) => f q.1) m.aemeasurable (hf.1.comp measurable_fst).aestronglyMeasurable
  · rw [← c.right f hf]
    refine (integral_map (f := fun q : (T → X) × (T → X) => f q.2) m.aemeasurable (hf.1.comp measurable_snd).aestronglyMeasurable).trans ?_
    congr 1; funext q; exact hi _ _

/-- **Every block contracts up to the symmetry**, between any two configurations that are good for it. `k i y z` bounds what a difference in
the cell `y` costs in the cell `z`, inside the block or not. -/
def ContractsUpTo {v : (T → X) → ℝ} (σ : Sym Γ ρ μ v) (cell : T → Q) (G : ι → Set (T → X)) (Λ : ι → Finset Q) (δ : ℝ) : Prop :=
  ∃ k : ι → Q → Q → ℝ, (∀ i y z, 0 ≤ k i y z) ∧
    (∀ i U V, U ∈ G i → V ∈ G i → ∃ γ, CoupledUpTo σ cell (Λ i) U V γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) ∧
    ∀ z, ∑ i, ∑ y, k i y z ≤ Fintype.card ι - δ * #{i | z ∈ Λ i}

/-- **It is weaker than `ContractsAt`.** -/
theorem contractsUpTo_of_contractsAt [MeasurableEq X] (σ : Sym Γ ρ μ w.toFun) (hw : ∀ U, 0 < w.toFun U)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < (s i).Z μ U) {δ : ℝ} (h : ContractsAt μ cell w.toFun G Λ Λ' δ) :
    ContractsUpTo σ cell G Λ δ := by
  obtain ⟨k, k0, k1, k2⟩ := h
  let K : ι → Q → Q → ℝ := fun i y z => if z ∈ Λ i then k i y z else if y = z then 1 else 0
  have K0 : ∀ i y z, 0 ≤ K i y z := fun i y z => by
    dsimp only [K]; split_ifs
    exacts [k0 i y z, zero_le_one, le_rfl]
  refine ⟨K, K0, fun i U V gU gV => ?_, fun z => ?_⟩
  · have go : ∀ γ, Coupling μ cell w.toFun (Λ i) U V γ → (∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) →
        ∃ γ, CoupledUpTo σ cell (Λ i) U V γ ∧ ∀ z, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, K i y z * dis cell y U V := fun γ c hγ => by
      haveI := c.prob
      refine ⟨γ, ⟨c.prob, fun f hf _ => c.left f hf, fun f hf _ => c.right f hf⟩, fun z => ?_⟩
      by_cases hz : z ∈ Λ i
      · simpa only [K, if_pos hz] using hγ z hz
      · have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = dis cell z U V := by
          filter_upwards [c.left_out, c.right_out] with q h1 h2
          exact dis_congr (fun e he => h1 e (he ▸ hz)) fun e he => h2 e (he ▸ hz)
        rw [integral_congr_ae this]
        simp [K, hz]
    by_cases same : ∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d
    · obtain ⟨γ, c, hγ⟩ := k1 i U V gU gV (hw U) (hw V) same
      exact go γ c hγ
    · push Not at same
      obtain ⟨γ, c, hγ⟩ := (s i).coupling_diag (hw U) (hw V) w.meas (hZ i U) (hZ i V) same
      refine go γ c fun z hz => ?_
      have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
        filter_upwards [hγ] with q h1
        exact dis_eq_zero (cell := cell) fun d hd => h1 d (hd ▸ hz)
      rw [integral_congr_ae this]
      simp only [integral_zero]
      exact sum_nonneg fun x _ => mul_nonneg (k0 _ _ _) dis_nonneg
  · have e : ∀ i, ∑ y, K i y z = (if z ∈ Λ i then ∑ y, k i y z else 0) + (1 - if z ∈ Λ i then 1 else 0) := fun i => by
      by_cases hz : z ∈ Λ i <;> simp [K, hz]
    simp_rw [e]
    rw [sum_add_distrib, ← sum_filter, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
    linarith [k2 z]

/-! ## The drift -/

/-- One update, plus the cost `b i` at block `i`, iterated. -/
def driftB (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (b : ι → (T → X) → ℝ) : ℕ → (T → X) → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftB s b m) U + b i U)

variable {b : ι → (T → X) → ℝ}

theorem driftB_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hb : ∀ i, Rough (b i)) (m : ℕ) : Rough (driftB s b m) := by
  induction m with
  | zero => exact ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  | succ m ih => exact Rough.avg (fun i => (bathR_rough s i ih).add' (hb i)) (by positivity)

theorem meanR_driftB [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hb : ∀ i, Rough (b i))
    {q : ℝ} (hq : ∀ i, w.meanR (b i) ≤ 2 * q) (m : ℕ) : w.meanR (driftB s b m) ≤ 2 * m * q := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction m with
  | zero => simp [driftB, Weight.meanR, w.mean_const 0]
  | succ m ih =>
    have R := driftB_rough s hb m
    have r2 : ∀ i, Rough fun U => bathR s i (driftB s b m) U + b i U := fun i => (bathR_rough s i R).add' (hb i)
    have rs : Rough fun U => ∑ i, (bathR s i (driftB s b m) U + b i U) := by simpa using Rough.avg r2 zero_le_one
    have one : ∀ i, w.meanR (fun U => bathR s i (driftB s b m) U + b i U) ≤ 2 * m * q + 2 * q := fun i => by
      have e := w.meanR_lin (bathR_rough s i R) (hb i) 1
      simp only [one_mul] at e
      have e3 : w.meanR (bathR s i (driftB s b m)) = w.meanR (driftB s b m) := (meanR_bath s hsub i R).2
      rw [e, e3]
      linarith [hq i]
    show w.meanR (fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftB s b m) U + b i U)) ≤ _
    rw [meanR_smul _ rs, w.meanR_sum univ r2, inv_mul_le_iff₀ hn]
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast; ring

/-- The average over the symmetry of the cost `2` on the exceptional set. -/
def badAvg (σ : Sym Γ ρ μ w.toFun) (G : ι → Set (T → X)) (i : ι) (U : T → X) : ℝ := ∫ g, (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move g U) ∂ρ

section Bad
variable (σ : Sym Γ ρ μ w.toFun) (hG : ∀ i, MeasurableSet (G i)) (i : ι)
include hG

theorem measurable_bad : Measurable fun p : Γ × (T → X) => (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move p.1 p.2) :=
  (measurable_const.indicator (hG i).compl).comp σ.measurable_move

theorem abs_bad (U : T → X) : ‖(G i)ᶜ.indicator (fun _ => (2 : ℝ)) U‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_two) U)]
  exact Set.indicator_le_self' (fun _ _ => zero_le_two) U

theorem integrable_bad (U : T → X) : Integrable (fun g => (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move g U)) ρ :=
  Integrable.of_bound ((measurable_bad σ hG i).comp measurable_prodMk_right).aestronglyMeasurable 2 (.of_forall fun _ => abs_bad hG i _)

theorem badAvg_rough : Rough (badAvg σ G i) := by
  refine ⟨?_, fun U => integral_nonneg fun g => Set.indicator_nonneg (fun _ _ => zero_le_two) _, 2, fun U => ?_⟩
  · exact ((measurable_bad σ hG i).stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable
  · refine (integral_mono (integrable_bad σ hG i U) (integrable_const 2) fun g => ?_).trans (by simp)
    exact Set.indicator_le_self' (fun _ _ => zero_le_two) _

theorem badAvg_inv : σ.Inv (badAvg σ G i) := fun h U => by
  have m : Measurable fun g => (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move g U) := (measurable_bad σ hG i).comp measurable_prodMk_right
  unfold badAvg
  simp_rw [← σ.move_mul]
  exact integral_shift (σ.right h) m

/-- **Averaging over the symmetry costs nothing in probability.** -/
theorem meanR_badAvg {q : ℝ} (hq : w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) : w.meanR (badAvg σ G i) ≤ 2 * q := by
  let I : (T → X) → ℝ := (G i)ᶜ.indicator fun _ => 2
  obtain ⟨M, hM⟩ := w.bdd
  have mI : Measurable I := measurable_const.indicator (hG i).compl
  have key : ∫ U, badAvg σ G i U * w.toFun U ∂(Measure.pi fun _ : T => μ) = ∫ U, I U * w.toFun U ∂(Measure.pi fun _ : T => μ) := by
    have int : Integrable (fun p : (T → X) × Γ => I (σ.move p.2 p.1) * w.toFun p.1) ((Measure.pi fun _ : T => μ).prod ρ) := by
      refine Integrable.of_bound (((measurable_bad σ hG i).comp measurable_swap).mul (w.meas.comp measurable_fst)).aestronglyMeasurable (2 * M)
        (.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (w.nonneg p.1)]
      exact mul_le_mul (abs_bad hG i _) (hM _) (w.nonneg _) zero_le_two
    calc _ = ∫ U, ∫ g, I (σ.move g U) * w.toFun U ∂ρ ∂(Measure.pi fun _ : T => μ) := by
          congr 1; funext U; exact (integral_mul_const _ _).symm
      _ = ∫ g, ∫ U, I (σ.move g U) * w.toFun U ∂(Measure.pi fun _ : T => μ) ∂ρ := integral_integral_swap int
      _ = ∫ _g : Γ, ∫ U, I U * w.toFun U ∂(Measure.pi fun _ : T => μ) ∂ρ := by
          congr 1; funext g
          rw [← integral_shift (σ.preserving g) (F := fun U => I U * w.toFun U) (mI.mul w.meas)]
          congr 1; funext U
          rw [show w.toFun (σ.move g U) = w.toFun U from σ.weight g U]
      _ = _ := by simp
  rw [w.meanR_eq, key, ← w.meanR_eq]
  have e4 : w.meanR I = 2 * w.meanR ((G i)ᶜ.indicator fun _ => 1) := by
    rw [← meanR_smul 2 (rough_bad hG i 1 zero_le_one)]
    congr 1; funext U
    by_cases hU : U ∈ (G i)ᶜ <;> simp [I, hU]
  rw [e4]; linarith

end Bad

/-! ## The bound for a pair -/

section Osc
variable (σ : Sym Γ ρ μ w.toFun) (hw : ∀ U, 0 < w.toFun U) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
include hw

theorem bathR_eq (i : ι) (f : (T → X) → ℝ) (U : T → X) : bathR s i f U = heatR μ cell w.toFun (Λ i) f U := by
  unfold heatR bathR; rw [(s i).heat_eq _ (hw U)]

theorem driftB_inv (hb : ∀ i, Rough (b i)) (ib : ∀ i, σ.Inv (b i)) (m : ℕ) : σ.Inv (driftB s b m) := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro g U
    show (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftB s b m) _ + b i _) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftB s b m) U + b i U)
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [bathR_eq hw, bathR_eq hw, ib i g U]
    unfold heatR
    rw [σ.heat_inv w.meas (Λ i) (driftB_rough s hb m).mem.1 (fun g U => congrArg _ (ih g U)) g U]

theorem pow_inv [Nonempty ι] (f : Obs w) (hf : σ.Inv f.1) (m : ℕ) : σ.Inv (((avg fun i => (s i).map w) ^ m) f).1 := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro g U
    show ((avg fun i => (s i).map w) ^ (m + 1)) f (σ.move g U) = ((avg fun i => (s i).map w) ^ (m + 1)) f U
    rw [pow_succ', Module.End.mul_apply, avg_eq s _ (hw _), avg_eq s _ (hw _)]
    congr 1
    exact sum_congr rfl fun i _ => σ.heat_inv w.meas (Λ i) (((avg fun i => (s i).map w) ^ m) f).2.1 ih g U

/-- **The bound for a pair and an invariant observable**, after `m` steps. The left side does not change if one of the two configurations is
moved by a symmetry. So the bound holds with the least number of differences over all symmetries. -/
theorem invariant_osc [MeasurableEq X] [Nonempty ι] (hG : ∀ i, MeasurableSet (G i)) {δ c : ℝ} (hδ : 0 ≤ δ) (h : ContractsUpTo σ cell G Λ δ)
    (cov : ∀ z, c ≤ #{i | z ∈ Λ i}) (f : Obs w) (hf : ∀ U, ‖f U‖ ≤ 1) (inv : σ.Inv f.1) (m : ℕ) : ∃ a : Q → ℝ, (∀ z, 0 ≤ a z) ∧
      (∀ U V, ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
          ∑ z, a z * dis cell z U V + (driftB s (badAvg σ G) m U + driftB s (badAvg σ G) m V)) ∧
      ∑ z, a z ≤ 2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ m := by
  obtain ⟨k, k0, k1, k2⟩ := h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  induction m with
  | zero =>
    refine ⟨fun _ => 2, fun _ => by positivity, fun U V => ?_, by simp [mul_comm]⟩
    unfold driftB
    simp only [add_zero, pow_zero, Module.End.one_apply]
    by_cases hUV : U = V
    · rw [hUV, sub_self, norm_zero]
      exact sum_nonneg fun z _ => mul_nonneg (by positivity) dis_nonneg
    · obtain ⟨d, hd⟩ := Function.ne_iff.1 hUV
      have a1 := single_le_sum (f := fun z => 2 * dis cell z U V)
        (fun z _ => mul_nonneg (by positivity) dis_nonneg) (mem_univ (cell d))
      simp only [dis_eq_one hd, mul_one] at a1
      refine le_trans ((norm_sub_le _ _).trans ?_) a1
      linarith [hf U, hf V]
  | succ m ih =>
    obtain ⟨a, a0, osc, tot⟩ := ih
    set g : Obs w := ((avg fun i => (s i).map w) ^ m) f with hg
    have g1 : ∀ U, ‖g U‖ ≤ 1 := pow_avg_le s m f hf
    have gi : σ.Inv g.1 := pow_inv σ hw s f inv m
    have rb := badAvg_rough σ hG
    have R := driftB_rough s rb m
    set r := driftB s (badAvg σ G) m with hr
    have ri : σ.Inv r := driftB_inv σ hw s rb (badAvg_inv σ hG) m
    have rh : ∀ i, σ.Inv (heatR μ cell w.toFun (Λ i) r) := fun i x U => by
      unfold heatR; rw [σ.heat_inv w.meas (Λ i) R.mem.1 (fun g U => congrArg _ (ri g U)) x U]
    let A : Q → ℝ := fun x => ∑ i, ∑ z, a z * k i x z
    have A0 : ∀ x, 0 ≤ A x := fun x => sum_nonneg fun i _ => sum_nonneg fun z _ => mul_nonneg (a0 z) (k0 i x z)
    refine ⟨fun x => n⁻¹ * A x, fun x => mul_nonneg (inv_nonneg.2 hn.le) (A0 x), fun U V => ?_, ?_⟩
    · let B : ι → ℝ := fun i => ∑ z, a z * ∑ y, k i y z * dis cell y U V
      have B0 : ∀ i, 0 ≤ B i := fun i => sum_nonneg fun z _ => mul_nonneg (a0 z) (sum_nonneg fun y _ => mul_nonneg (k0 _ _ _) dis_nonneg)
      -- one block, after a common symmetry `x`
      have moved : ∀ i (x : Γ), ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤
          (B i + heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) +
            ((G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x U) + (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x V)) := fun i x => by
        have i0 : ∀ W, 0 ≤ (G i)ᶜ.indicator (fun _ => (2 : ℝ)) W := Set.indicator_nonneg fun _ _ => zero_le_two
        have h0 : ∀ W, 0 ≤ heatR μ cell w.toFun (Λ i) r W := fun W => by rw [← bathR_eq hw s]; exact (bathR_rough s i R).nonneg W
        by_cases good : σ.move x U ∈ G i ∧ σ.move x V ∈ G i
        · obtain ⟨γ, c, hγ⟩ := k1 i _ _ good.1 good.2
          haveI := c.prob
          simp_rw [σ.dis_move] at hγ
          have i1 : ∀ z, Integrable (fun q : (T → X) × (T → X) => dis cell z q.1 q.2) γ := fun z =>
            Integrable.of_bound measurable_dis.aestronglyMeasurable 1 (.of_forall fun q => by
              rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
          obtain ⟨K, hK⟩ := R.abs_le
          have j1 : Integrable (fun q : (T → X) × (T → X) => r q.1) γ := Integrable.of_bound (R.meas.comp measurable_fst).aestronglyMeasurable K
            (.of_forall fun q => hK _)
          have j2 : Integrable (fun q : (T → X) × (T → X) => r q.2) γ := Integrable.of_bound (R.meas.comp measurable_snd).aestronglyMeasurable K
            (.of_forall fun q => hK _)
          have l1 : Integrable (fun q : (T → X) × (T → X) => g.1 q.1) γ := Integrable.of_bound
            (g.2.1.comp measurable_fst).aestronglyMeasurable 1 (.of_forall fun q => g1 _)
          have l2 : Integrable (fun q : (T → X) × (T → X) => g.1 q.2) γ := Integrable.of_bound
            (g.2.1.comp measurable_snd).aestronglyMeasurable 1 (.of_forall fun q => g1 _)
          have rc : σ.Inv fun W => (r W : ℂ) := fun g U => congrArg _ (ri g U)
          have e1 : ∫ q, r q.1 ∂γ = heatR μ cell w.toFun (Λ i) r U := by
            rw [← rh i x U]; unfold heatR; rw [← c.left _ R.mem rc, integral_complex_ofReal, Complex.ofReal_re]
          have e2 : ∫ q, r q.2 ∂γ = heatR μ cell w.toFun (Λ i) r V := by
            rw [← rh i x V]; unfold heatR; rw [← c.right _ R.mem rc, integral_complex_ofReal, Complex.ofReal_re]
          have is : Integrable (fun q : (T → X) × (T → X) => ∑ z, a z * dis cell z q.1 q.2) γ :=
            integrable_finsetSum _ fun z _ => (i1 z).const_mul _
          have j12 : Integrable (fun q : (T → X) × (T → X) => r q.1 + r q.2) γ := j1.add j2
          have t : ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤
              B i + (heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) := by
            rw [← σ.heat_inv w.meas (Λ i) g.2.1 gi x U, ← σ.heat_inv w.meas (Λ i) g.2.1 gi x V, ← c.left _ g.2 gi, ← c.right _ g.2 gi,
              ← integral_sub l1 l2, ← e1, ← e2, ← integral_add j1 j2]
            refine (norm_integral_le_of_norm_le (is.add j12) (.of_forall fun q => osc q.1 q.2)).trans ?_
            simp only [Pi.add_apply]
            rw [integral_add is j12, integral_finsetSum _ fun z _ => (i1 z).const_mul _]
            refine add_le_add_left (sum_le_sum fun z _ => ?_) _
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hγ z) (a0 z)
          linarith [i0 (σ.move x U), i0 (σ.move x V)]
        · have t : ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤ 2 := by
            rw [(s i).heat_eq _ (hw U), (s i).heat_eq _ (hw V)]
            refine (norm_sub_le _ _).trans ?_
            linarith [(s i).bath_le (μ := μ) g1 U, (s i).bath_le (μ := μ) g1 V]
          have key : 2 ≤ (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x U) + (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x V) := by
            by_cases u : σ.move x U ∈ G i
            · have v : σ.move x V ∈ (G i)ᶜ := fun v => good ⟨u, v⟩
              rw [Set.indicator_of_mem v]; linarith [i0 (σ.move x U)]
            · rw [Set.indicator_of_mem (show σ.move x U ∈ (G i)ᶜ from u)]; linarith [i0 (σ.move x V)]
          linarith [B0 i, h0 U, h0 V]
      have block : ∀ i, ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤
          B i + ((bathR s i r U + badAvg σ G i U) + (bathR s i r V + badAvg σ G i V)) := fun i => by
        have iU := integrable_bad σ hG i U
        have iV := integrable_bad σ hG i V
        have iUV : Integrable (fun x => (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x U) + (G i)ᶜ.indicator (fun _ => (2 : ℝ)) (σ.move x V)) ρ :=
          iU.add iV
        have t := integral_mono (μ := ρ) (integrable_const _) ((integrable_const _).add iUV) (moved i)
        simp only [Pi.add_apply] at t
        rw [integral_add (integrable_const _) iUV, integral_add iU iV, integral_const, integral_const, probReal_univ, one_smul,
          one_smul] at t
        rw [bathR_eq hw, bathR_eq hw]
        unfold badAvg
        linarith
      have sumB : ∑ i, B i = ∑ x, A x * dis cell x U V := by
        simp only [B, A, sum_mul, mul_sum]
        rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
        rw [sum_comm]
        rw [sum_comm (s := univ) (t := univ) (f := fun x i => ∑ z, a z * k i x z * dis cell x U V)]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [pow_succ', Module.End.mul_apply, ← hg, avg_eq s g (hw U), avg_eq s g (hw V), ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => block i)) (inv_nonneg.2 hn.le)).trans (le_of_eq ?_)
      rw [sum_add_distrib, sumB, sum_add_distrib, mul_add, mul_add, mul_sum]
      show _ = ∑ z, n⁻¹ * A z * dis cell z U V + (n⁻¹ * _ + n⁻¹ * _)
      congr 1
      exact sum_congr rfl fun z _ => by ring
    · have sA : ∑ x, A x ≤ (n - δ * c) * ∑ z, a z := by
        have e : ∑ x, A x = ∑ z, a z * ∑ i, ∑ x, k i x z := by
          simp only [A, mul_sum]
          rw [sum_comm]
          simp_rw [fun i => sum_comm (s := (univ : Finset Q)) (t := (univ : Finset Q)) (f := fun x z => a z * k i x z)]
          rw [sum_comm]
        rw [e, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (k2 z) (a0 z)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cov z) hδ) (a0 z)
        linarith
      have E : n - δ * c ≤ n * Real.exp (-(δ * c / n)) := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(δ * c / n))) hn.le
        have e1 : n * (-(δ * c / n) + 1) = n - δ * c := by field_simp; ring
        linarith
      rw [← mul_sum]
      calc _ ≤ n⁻¹ * (n * Real.exp (-(δ * c / n)) * ∑ z, a z) := mul_le_mul_of_nonneg_left
            (sA.trans (mul_le_mul_of_nonneg_right E (sum_nonneg fun z _ => a0 z))) (inv_nonneg.2 hn.le)
        _ = Real.exp (-(δ * c / n)) * ∑ z, a z := by field_simp
        _ ≤ Real.exp (-(δ * c / n)) * _ := mul_le_mul_of_nonneg_left tot (Real.exp_pos _).le
        _ = _ := by ring

include s
/-- **Two far regions are nearly independent for joint observables that are invariant in the second argument.** `ψ` is the weight of `block_cone`, and the blocks
in `S` cover the region of the second argument. -/
theorem joint_invariant [MeasurableEq X] [Nonempty ι] (hG : ∀ i, MeasurableSet (G i)) (hsub : ∀ i, Λ i ⊆ Λ' i)
    {δ c q : ℝ} (hδ : 0 ≤ δ)
    (h : ContractsUpTo σ cell G Λ δ) (cov : ∀ z, c ≤ #{i | z ∈ Λ i})
    (hq : ∀ i, w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) {ψ : ι → ℝ} (hψ : ∀ i, 0 ≤ ψ i) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ j, ∑ i with ¬ Disjoint (Λ' j) (Λ i), ψ i ≤ L * ψ j) {A : Finset Q} {S : Finset ι}
    (h1 : ∀ i, ¬ Disjoint A (Λ i) → 1 ≤ ψ i)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H) (inv : ∀ U, σ.Inv (H U))
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ S.biUnion Λ' → V e = V' e) → H U V = H U V') (k : ℕ) :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤
      2 * (∑ i ∈ S, ψ i) * (1 + L / Fintype.card ι) ^ k +
        2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ k + 4 * k * q := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have q1 := block_cone hsub s hψ hL hstep h1 k S j hA hY
  have S0 : 0 ≤ ∑ i ∈ S, ψ i := sum_nonneg fun z _ => hψ z
  let I := Joint.iter s k j
  have D := driftB_rough s (badAvg_rough σ hG) k
  set E := 2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ k with hE
  set u := w.meanR (driftB s (badAvg σ G) k) with hu
  have hu2 : u ≤ 2 * k * q := meanR_driftB s hsub (badAvg_rough σ hG) (fun i => meanR_badAvg σ hG i (hq i)) k
  obtain ⟨K, hK⟩ := D.abs_le
  have ptw : ∀ U, 0 < w.toFun U → ‖w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤ 1 * driftB s (badAvg σ G) k U + (E + u) := fun U hU => by
    obtain ⟨a, a0, osc, tot⟩ := invariant_osc σ hw s hG hδ h cov (j.obs w U) (j.le U) (inv U) k
    have m1 : w.mean (H U) = w.mean (((avg fun i => (s i).map w) ^ k) (j.obs w U)) := ((mean_pow_avg s hsub (j.obs w U) k).2).symm
    have R : Rough fun _ : T → X => E + driftB s (badAvg σ G) k U := by
      have : 0 ≤ E + driftB s (badAvg σ G) k U := add_nonneg (by positivity) (D.nonneg U)
      exact ⟨measurable_const, fun _ => this, _, fun _ => le_rfl⟩
    have R1 := (⟨D.meas.const_mul 1, fun V => by have := D.nonneg V; positivity, K, fun V => by
      rw [one_mul]; exact (le_abs_self _).trans (hK V)⟩ : Rough fun V => 1 * driftB s (badAvg σ G) k V).add' R
    obtain ⟨K', hK'⟩ := R1.abs_le
    rw [m1, ← w.mean_sub_const (((avg fun i => (s i).map w) ^ k) (j.obs w U)).2]
    refine (w.norm_mean_le_meanR (w.intR R1.meas hK') fun V hV => (osc V U).trans ?_).trans (le_of_eq ?_)
    · have : ∑ z, a z * dis cell z V U ≤ E := (sum_le_sum fun z _ => mul_le_of_le_one_right (a0 z) dis_le_one).trans tot
      linarith
    · have mc : w.meanR (fun _ => E + driftB s (badAvg σ G) k U) = E + driftB s (badAvg σ G) k U := by simp [Weight.meanR, w.mean_const]
      rw [w.meanR_lin D R, mc, ← hu]; ring
  have mM : (fun U => w.mean (H U)) ∈ bounded T X := by
    refine ⟨?_, 1, fun U => w.norm_mean_le fun V _ => j.le U V⟩
    have : Measurable fun q : (T → X) × (T → X) => H q.1 q.2 * (w.toFun q.2 : ℂ) :=
      j.meas.mul (Complex.measurable_ofReal.comp (w.meas.comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : T => μ)).measurable.div_const _
  have u0 : 0 ≤ u := by
    rw [hu, w.meanR_eq]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg (D.nonneg U) (w.nonneg U)) w.pos.le
  have Rc : Rough fun _ : T → X => E + u := by
    have : 0 ≤ E + u := by positivity
    exact ⟨measurable_const, fun _ => this, _, fun _ => le_rfl⟩
  have R1 := (⟨D.meas.const_mul 1, fun V => by have := D.nonneg V; positivity, K, fun V => by
    rw [one_mul]; exact (le_abs_self _).trans (hK V)⟩ : Rough fun V => 1 * driftB s (badAvg σ G) k V).add' Rc
  have q2 : ‖(w.mean fun U => w.mean (H U)) - w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤ E + 2 * u := by
    have e : (w.mean fun U => w.mean (H U)) - (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) =
        w.mean fun U => w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U := by
      have := w.mean_add mM ((bounded T X).smul_mem (-1) I.diag_mem)
      have h3 := w.mean_smul (-1) fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← h3]
      refine Eq.trans (Eq.trans ?_ this.symm) (by congr 1; funext U; ring)
      rfl
    rw [e]
    obtain ⟨K', hK'⟩ := R1.abs_le
    refine (w.norm_mean_le_meanR (w.intR R1.meas hK') ptw).trans (le_of_eq ?_)
    have mc : w.meanR (fun _ => E + u) = E + u := by simp [Weight.meanR, w.mean_const]
    rw [w.meanR_lin D Rc, mc, ← hu]; ring
  have fin := norm_sub_le_norm_sub_add_norm_sub (w.mean fun U => H U U)
    (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))
  rw [norm_sub_rev (w.mean fun U => H U U) (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U),
    norm_sub_rev (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))] at fin
  have q1' : 2 * (∑ i ∈ S, ψ i) * ((1 + L / Fintype.card ι) ^ k - 1) ≤ 2 * (∑ i ∈ S, ψ i) * (1 + L / Fintype.card ι) ^ k :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end Osc
end Abstract

/-! ## The torus of cells -/

section Torus
variable {Γ T X : Type*} [Group Γ] [MeasurableSpace Γ] {ρ : Measure Γ} [IsProbabilityMeasure ρ] [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- **Two opposite time slices of cells are nearly independent for invariant observables**, with the numbers of `slabs_local`. -/
theorem slabs_invariant [MeasurableEq X] {w : Weight T μ} (σ : Sym Γ ρ μ w.toFun) (hw : ∀ U, 0 < w.toFun U) {G : Site P → Set (T → X)} (hG : ∀ i, MeasurableSet (G i)) {R s : ℕ}
    (hP : (P : ℕ) = 2 * s) (hR : 2 * R + 1 ≤ (P : ℕ)) (sp : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    {δ q : ℝ} (hδ : 0 ≤ δ)
    (h : ContractsUpTo σ cell G (fun i : Site P => ball i R) δ)
    (hq : ∀ i, w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) {H : (T → X) → (T → X) → ℂ} (j : Joint H) (inv : ∀ U, σ.Inv (H U))
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ timeSlab P 0 0 → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ timeSlab P s 0 → V e = V' e) → H U V = H U V') (k : ℕ) :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤ localError s R δ q k := by
  have W0 : (0 : ℝ) < 2 * R + 1 := by positivity
  let ψ : Site P → ℝ := fun z => Real.exp ((1 / 2 : ℝ) - ((cdist (z timeAxis) 0 : ℕ) : ℝ) / (2 * R + 1))
  have hψ : ∀ z, 0 ≤ ψ z := fun z => (Real.exp_pos _).le
  have L0 : 0 ≤ spreadRate R := by unfold spreadRate; positivity
  have ov : ∀ z : Site P, ({i | z ∈ ball i R} : Finset (Site P)) = ball z R := fun z => by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_ball]
    exact forall_congr' fun a => by rw [cdist_comm]
  have hstep : ∀ j : Site P, ∑ i with ¬ Disjoint (thick (ball j R)) (ball i R), ψ i ≤ spreadRate R * ψ j := fun j => by
    have hit : ∀ i, ¬ Disjoint (thick (ball j R)) (ball i R) → i ∈ ball j (2 * R + 1) := fun i hi => by
      obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hi
      refine mem_ball.2 fun a => ?_
      have a1 := mem_ball.1 (thick_ball j R hz1) a
      have a2 := mem_ball.1 hz2 a
      have a3 := cdist_triangle (i a) (z a) (j a)
      rw [cdist_comm (i a) (z a)] at a3
      omega
    have one : ∀ i ∈ ball j (2 * R + 1), ψ i ≤ Real.exp 1 * ψ j := fun i hi => by
      have a1 := mem_ball.1 hi timeAxis
      have a3 := cdist_triangle (j timeAxis) (i timeAxis) 0
      rw [cdist_comm (j timeAxis) (i timeAxis)] at a3
      have a5 : (cdist (j timeAxis) 0 : ℝ) ≤ 2 * R + 1 + cdist (i timeAxis) 0 := by
        exact_mod_cast (by omega : cdist (j timeAxis) 0 ≤ 2 * R + 1 + cdist (i timeAxis) 0)
      have a6 := div_le_div_of_nonneg_right a5 W0.le
      rw [add_div, div_self W0.ne'] at a6
      show Real.exp _ ≤ Real.exp 1 * Real.exp _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ∑ i ∈ ball j (2 * R + 1), ψ i := sum_le_sum_of_subset_of_nonneg
            (fun i hi => hit i (mem_filter.1 hi).2) fun i _ _ => hψ i
      _ ≤ ∑ _i ∈ ball j (2 * R + 1), Real.exp 1 * ψ j := sum_le_sum one
      _ = #(ball j (2 * R + 1)) * (Real.exp 1 * ψ j) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (4 * R + 3) ^ 4 * (Real.exp 1 * ψ j) := mul_le_mul_of_nonneg_right
          (card_ball' j (2 * R + 1) _ (by push_cast; ring)) (by have := hψ j; positivity)
      _ = _ := by unfold spreadRate; ring
  have h1 : ∀ i : Site P, ¬ Disjoint (timeSlab P 0 0) (ball i R) → 1 ≤ ψ i := fun i hi => Real.one_le_exp (by
    obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hi
    have a1 : cdist (z timeAxis) 0 = 0 := by simpa using mem_timeSlab.1 hz1
    have a2 := mem_ball.1 hz2 timeAxis
    have a3 := cdist_triangle (i timeAxis) (z timeAxis) 0
    rw [cdist_comm (i timeAxis) (z timeAxis)] at a3
    have a4 : (cdist (i timeAxis) 0 : ℝ) ≤ R := by exact_mod_cast (by omega : cdist (i timeAxis) 0 ≤ R)
    rw [sub_nonneg, div_le_div_iff₀ W0 two_pos]
    linarith)
  have cov : timeSlab P s 0 ⊆ (timeSlab P s 0).biUnion fun i => thick (ball i R) := fun z hz =>
    mem_biUnion.2 ⟨z, hz, subset_thick _ (mem_ball.2 fun a => by simp [cdist])⟩
  have hcard : (Fintype.card (Site P) : ℝ) = (2 * (s : ℝ)) ^ 4 := by rw [cells_card, hP]; push_cast; rfl
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ z ∈ timeSlab P s 0, ψ z ≤ (Fintype.card (Site P) : ℝ) * Real.exp (1 / 2 - s / (2 * R + 1)) := by
    have h2 : ∀ z ∈ timeSlab P s 0, ψ z ≤ Real.exp (1 / 2 - s / (2 * R + 1)) := fun z hz => Real.exp_le_exp.2 (by
      have h' : (s : ℝ) ≤ cdist (z timeAxis) 0 := by exact_mod_cast (by simpa using far_of_timeSlab (by omega) hz)
      linarith [div_le_div_of_nonneg_right h' W0.le])
    calc _ ≤ ∑ _z ∈ timeSlab P s 0, Real.exp (1 / 2 - (s : ℝ) / (2 * R + 1)) := sum_le_sum h2
      _ = #(timeSlab P s 0) * Real.exp (1 / 2 - (s : ℝ) / (2 * R + 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (Real.exp_pos _).le
  have key := joint_invariant σ hw sp (c := (2 * (R : ℝ) + 1) ^ 4) hG (fun i => subset_thick _) hδ h
    (fun z => by rw [ov]; exact_mod_cast card_ball_ge z R hR) hq hψ L0 hstep h1 j inv hA
    (fun U V V' he => hY U V V' fun e h => he e (cov h)) k
  refine key.trans ?_
  have p1 : (1 + spreadRate R / Fintype.card (Site P)) ^ k ≤ Real.exp (spreadRate R * (k / Fintype.card (Site P))) := by
    calc _ ≤ Real.exp (spreadRate R / Fintype.card (Site P)) ^ k := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (spreadRate R / Fintype.card (Site P))]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have p2 : Real.exp (-(δ * (2 * (R : ℝ) + 1) ^ 4 / Fintype.card (Site P))) ^ k =
      Real.exp (-(δ * (2 * R + 1) ^ 4 * (k / Fintype.card (Site P)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have p3 : 2 * (∑ z ∈ timeSlab P s 0, ψ z) * (1 + spreadRate R / Fintype.card (Site P)) ^ k ≤
      2 * Fintype.card (Site P) * Real.exp (spreadRate R * (k / Fintype.card (Site P)) + 1 / 2 - s / (2 * R + 1)) := by
    calc _ ≤ 2 * ((Fintype.card (Site P) : ℝ) * Real.exp (1 / 2 - s / (2 * R + 1))) * Real.exp (spreadRate R * (k / Fintype.card (Site P))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum zero_le_two) p1 (by positivity) (by positivity)
      _ = _ := by rw [show ∀ a b c : ℝ, a + b - c = (b - c) + a from fun a b c => by ring, Real.exp_add]; ring
  rw [p2]
  unfold localError
  rw [← hcard]
  linarith

end Torus
end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.contractsUpTo_of_contractsAt
#print axioms YangMills.FiniteGauge.slabs_invariant
