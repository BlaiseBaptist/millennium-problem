import MassGap.GradedFluxMix

/-! # Contraction off a rare set of configurations

**The mass gap is not proved.** The graded criterion asks for contraction and healing at **every** boundary condition. Here both are
asked only for configurations in a set `G`. What happens outside enters through the Gibbs probability of the complement:

* `ContractsOn`, `HealsOn`: the two hypotheses for configurations in `G`;
* `rare_osc`: after `m` updates, the iterated heat bath of `f` differs between `U` and `V` by the graded bound plus `r U + r V`. The
  function `r` does not depend on `f`, and its mean is at most `2 m P(Gᶜ)`, if `f` is bounded by `1`. The reason is that the heat bath
  is stationary: resampling a block does not change the mean of `r`.

`rare_block` and `rare_step` follow `graded_block` and `graded_step`; the new part is `r`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

section Pair
variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} {cell : T → Q} {w : (T → X) → ℝ} {D : Finset Q} {U V : T → X}
  {γ : Measure ((T → X) × (T → X))} (c : Coupling μ cell w D U V γ) {h : (T → X) → ℝ}
include c

/-- `Coupling.sub_le` with an extra term `r U + r V` in the bound for `f`. -/
theorem Coupling.sub_le_rare [MeasurableEq X] {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b τ ρ : Q → ℝ}
    {g : Q → (T → X) → (T → X) → ℝ} {hh : Q → (T → X) → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (rough : ∀ y, Rough (hh y)) {r : (T → X) → ℝ} (hr : Rough r)
    (osc : ∀ U V, 0 < w U → 0 < w V →
      ‖f U - f V‖ ≤ ∑ z, a z * dis cell z U V + ∑ y, b y * ((hh y U + hh y V) * g y U V) + (r U + r V))
    (hτ : ∀ᵐ q ∂γ, ∀ y, g y q.1 q.2 ≤ τ y) (hρ : ∀ z ∈ D, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ρ z) :
    ‖heat μ cell w D f U - heat μ cell w D f V‖ ≤
      ∑ z, (if z ∈ D then a z * ρ z else a z * dis cell z U V) +
        ∑ y, b y * ((heatR μ cell w D (hh y) U + heatR μ cell w D (hh y) V) * τ y) +
        (heatR μ cell w D r U + heatR μ cell w D r V) := by
  haveI := c.prob
  have i1 : ∀ z, Integrable (fun q : (T → X) × (T → X) => dis cell z q.1 q.2) γ := fun z =>
    Integrable.of_bound measurable_dis.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
  have i2 : ∀ y, Integrable (fun q : (T → X) × (T → X) => (hh y q.1 + hh y q.2) * τ y) γ := fun y =>
    ((c.integrable_left (rough y)).add (c.integrable_right (rough y))).mul_const _
  obtain ⟨hm, F, hF⟩ := hf
  have i3 : Integrable (fun q : (T → X) × (T → X) => f q.1) γ := Integrable.of_bound
    (hm.comp measurable_fst).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  have i4 : Integrable (fun q : (T → X) × (T → X) => f q.2) γ := Integrable.of_bound
    (hm.comp measurable_snd).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  rw [← c.left f ⟨hm, F, hF⟩, ← c.right f ⟨hm, F, hF⟩, ← integral_sub i3 i4]
  have i5 : Integrable (fun q : (T → X) × (T → X) => ∑ z, a z * dis cell z q.1 q.2) γ :=
    integrable_finsetSum _ fun z _ => (i1 z).const_mul _
  have i6 : Integrable (fun q : (T → X) × (T → X) => ∑ y, b y * ((hh y q.1 + hh y q.2) * τ y)) γ :=
    integrable_finsetSum _ fun y _ => (i2 y).const_mul _
  have i7 : Integrable (fun q : (T → X) × (T → X) => r q.1 + r q.2) γ := (c.integrable_left hr).add (c.integrable_right hr)
  refine (norm_integral_le_of_norm_le ((i5.add i6).add i7) ?_).trans ?_
  · filter_upwards [c.left_pos, c.right_pos, hτ] with q h1 h2 h3
    refine (osc _ _ h1 h2).trans (add_le_add_left (add_le_add_right (sum_le_sum fun y _ => ?_) _) _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3 y)
      (add_nonneg ((rough y).nonneg _) ((rough y).nonneg _))) (hb y)
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun q : (T → X) × (T → X) => ∑ z, a z * dis cell z q.1 q.2 +
        ∑ y, b y * ((hh y q.1 + hh y q.2) * τ y)) (i5.add i6) i7, integral_add i5 i6,
      integral_add (c.integrable_left hr) (c.integrable_right hr), c.integral_left hr, c.integral_right hr,
      integral_finsetSum _ fun z _ => (i1 z).const_mul _,
      integral_finsetSum _ fun y _ => (i2 y).const_mul _]
    refine add_le_add (add_le_add (sum_le_sum fun z _ => ?_) (sum_le_sum fun y _ => ?_)) le_rfl
    · rw [integral_const_mul]
      split_ifs with hz
      · exact mul_le_mul_of_nonneg_left (hρ z hz) (ha z)
      · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (ha z)
        have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = dis cell z U V := by
          filter_upwards [c.left_out, c.right_out] with q h1 h2
          exact dis_congr (fun e he => h1 e (he ▸ hz)) fun e he => h2 e (he ▸ hz)
        rw [integral_congr_ae this]; simp
    · rw [integral_const_mul, integral_mul_const,
        integral_add (c.integrable_left (rough y)) (c.integrable_right (rough y)), c.integral_left (rough y),
        c.integral_right (rough y)]

end Pair

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]

/-- `GradedContracts` for boundary conditions in `G`. -/
def ContractsOn (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (G : Set (T → X)) (Λ Λ' J : ι → Finset Q)
    (h : Q → (T → X) → ℝ) (δ φ₀ : ℝ) : Prop :=
  ∃ (k φ : ι → Q → Q → ℝ), (∀ i y z, 0 ≤ k i y z) ∧ (∀ i j z, 0 ≤ φ i j z) ∧
    (∀ i U V, U ∈ G → V ∈ G → 0 < w U → 0 < w V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V)) ∧
    (∀ z, ∑ i with z ∈ Λ i, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ Λ i}) ∧
    ∀ z, ∑ i with z ∈ Λ i, ∑ j ∈ J i, φ i j z ≤ φ₀ * #{i | z ∈ Λ i}

/-- `Heals` for boundary conditions in `G`. -/
def HealsOn (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (G : Set (T → X)) (Λ : ι → Finset Q) (touch : Q → Finset ι)
    (reach : Q → Q → Prop) (h : Q → (T → X) → ℝ) (C c₀ : ℝ) : Prop :=
  ∃ c : Q → Q → ℝ, (∀ y j, 0 ≤ c y j) ∧ (∀ y j, c y j ≠ 0 → reach y j) ∧ (∀ y, ∑ j, c y j ≤ c₀) ∧
    ∀ y U, U ∈ G → 0 < w U → ∑ i ∈ touch y, heatR μ cell w (Λ i) (h y) U ≤ #(touch y) * (C + ∑ j, c y j * h j U)

section Step
variable {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} (e : Front Λ Λ' J touch reach)
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {h : Q → (T → X) → ℝ}
  {k φ : ι → Q → Q → ℝ} {G : Set (T → X)}

/-- **One block**, between two good configurations. The proof is that of `graded_block`. -/
theorem rare_block [MeasurableEq X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y))
    (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, U ∈ G → V ∈ G → 0 < w.toFun U → 0 < w.toFun V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V))
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    {r : (T → X) → ℝ} (hr : Rough r)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V + (r U + r V))
    {U V : T → X} (gU : U ∈ G) (gV : V ∈ G) (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (i : ι) :
    ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * dis cell x U V +
          ∑ j ∈ J i, e.κ * φ i j z * ((h j U + h j V) * e.F j (diff cell U V))) else a z * dis cell z U V) +
        ∑ y, b y * ((heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          e.F y (up Λ Λ' i (diff cell U V))) +
        (heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) := by
  have H0 : ∀ j, 0 ≤ h j U + h j V := fun j => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  by_cases same : ∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d
  · obtain ⟨γ, c, hγ⟩ := k1 i U V gU gV hU hV same
    obtain ⟨d, hd, -, hne⟩ := same
    have hE : ¬ Disjoint (diff cell U V) (Λ' i) := not_disjoint_iff.2 ⟨cell d, mem_diff.2 ⟨d, rfl, hne⟩, hd⟩
    refine c.sub_le_rare (g := fun y U V => e.F y (diff cell U V)) hf ha hb rough hr osc ?_ fun z hz => ?_
    · filter_upwards [c.left_out, c.right_out] with q h2 h3 y
      refine e.mono _ _ _ fun x hx => ?_
      rw [up, if_neg hE, mem_union]
      by_cases hx' : x ∈ Λ i
      · exact Or.inr hx'
      · obtain ⟨t, rfl, ht⟩ := mem_diff.1 hx
        exact Or.inl (mem_diff.2 ⟨t, rfl, by rwa [h2 t hx', h3 t hx'] at ht⟩)
    · refine (hγ z hz).trans (add_le_add le_rfl (sum_le_sum fun j hj => ?_))
      calc φ i j z * (h j U + h j V) = φ i j z * (h j U + h j V) * 1 := (mul_one _).symm
        _ ≤ φ i j z * (h j U + h j V) * (e.κ * e.F j (diff cell U V)) :=
            mul_le_mul_of_nonneg_left (e.seen i _ hE j hj) (mul_nonneg (φ0 _ _ _) (H0 j))
        _ = _ := by ring
  · push Not at same
    obtain ⟨γ, c, hγ⟩ := (s i).coupling_diag hU hV w.meas (hZ i U hU) (hZ i V hV) same
    refine c.sub_le_rare (g := fun y U V => e.F y (diff cell U V)) hf ha hb rough hr osc ?_ fun z hz => ?_
    · filter_upwards [hγ, c.left_out, c.right_out] with q h1 h2 h3 y
      refine e.mono _ _ _ (Subset.trans (fun x hx => ?_) (subset_up Λ Λ' i _))
      obtain ⟨t, rfl, ht⟩ := mem_diff.1 hx
      by_cases hx' : cell t ∈ Λ i
      · exact absurd (h1 t hx') ht
      · exact mem_diff.2 ⟨t, rfl, by rwa [h2 t hx', h3 t hx'] at ht⟩
    · have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
        filter_upwards [hγ] with q h1
        exact dis_eq_zero (cell := cell) fun d hd => h1 d (hd ▸ hz)
      rw [integral_congr_ae this]
      simp only [integral_zero]
      exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (k0 _ _ _) dis_nonneg) (sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg e.κ_nonneg (φ0 _ _ _)) (mul_nonneg (H0 j) (e.nonneg _ _)))

/-- **One sweep, summed over the blocks**, between two good configurations. The proof is that of `graded_step`. -/
theorem rare_step [MeasurableEq X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y)) {B : ℝ} (hB : 0 ≤ B)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, U ∈ G → V ∈ G → 0 < w.toFun U → 0 < w.toFun V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V))
    {c : Q → Q → ℝ} (c0 : ∀ y j, 0 ≤ c y j) (c1 : ∀ y j, c y j ≠ 0 → reach y j)
    (c3 : ∀ y U, U ∈ G → 0 < w.toFun U → ∑ i ∈ touch y, heatR μ cell w.toFun (Λ i) (h y) U ≤
      #(touch y) * (B + ∑ j, c y j * h j U))
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    {r : (T → X) → ℝ} (hr : Rough r)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V + (r U + r V))
    {U V : T → X} (gU : U ∈ G) (gV : V ∈ G) (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) :
    ∑ i, ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      e.D cell h (e.nextA k B a b) (e.nextB c φ a b) U V +
        ∑ i, (heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) := by
  classical
  refine (sum_le_sum fun i _ => rare_block e s hZ rough k0 φ0 k1 hf ha hb hr osc gU gV hU hV i).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib]
  set E := diff cell U V with hE
  set d : Q → ℝ := fun x => dis cell x U V with hd
  set H : Q → ℝ := fun j => h j U + h j V with hH
  set p : Q → ℝ := fun j => e.F j E with hp
  have H0 : ∀ j, 0 ≤ H j := fun j => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  have p0 : ∀ j, 0 ≤ p j := fun j => e.nonneg _ _
  have partA : ∑ i, ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * d x + ∑ j ∈ J i, e.κ * φ i j z * (H j * p j))
      else a z * d z) =
      ∑ x, ((Fintype.card ι - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z) * d x +
        ∑ j, (∑ i, ∑ z ∈ Λ i, a z * (e.κ * if j ∈ J i then φ i j z else 0)) * (H j * p j) := by
    have e1 : ∀ i, ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * d x + ∑ j ∈ J i, e.κ * φ i j z * (H j * p j))
        else a z * d z) = ∑ z, (if z ∈ Λ i then 0 else a z * d z) + ∑ x, (∑ z ∈ Λ i, a z * k i x z) * d x +
          ∑ j, (∑ z ∈ Λ i, a z * (e.κ * if j ∈ J i then φ i j z else 0)) * (H j * p j) := fun i => by
      have e2 : ∑ x, (∑ z ∈ Λ i, a z * k i x z) * d x = ∑ z ∈ Λ i, a z * ∑ x, k i x z * d x := by
        simp_rw [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have e3 : ∑ j, (∑ z ∈ Λ i, a z * (e.κ * if j ∈ J i then φ i j z else 0)) * (H j * p j) =
          ∑ z ∈ Λ i, a z * ∑ j ∈ J i, e.κ * φ i j z * (H j * p j) := by
        simp_rw [sum_mem_ite (J i), sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [e2, e3, sum_mem_ite (Λ i), sum_mem_ite (Λ i), ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by split_ifs <;> ring
    simp_rw [e1]
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · have e4 : ∑ i, ∑ z, (if z ∈ Λ i then 0 else a z * d z) =
          ∑ z, (Fintype.card ι - #{i | z ∈ Λ i} : ℝ) * a z * d z := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        have e5 : ∀ i, (if z ∈ Λ i then 0 else a z * d z) = a z * d z - if z ∈ Λ i then a z * d z else 0 :=
          fun i => by split_ifs <;> simp
        simp_rw [e5]
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
        ring
      rw [e4, sum_comm, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [← sum_mul, add_mul]
    · rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_mul]
  have partB : ∀ y, ∑ i, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
      e.F y (up Λ Λ' i E) ≤ (Fintype.card ι - #(touch y) + e.ε * #(touch y)) * (H y * p y) +
          (∑ x, e.lift * (2 * B) * #(touch y) * e.g x y * d x +
            ∑ j, e.lift * e.κ * #(touch y) * c y j * (H j * p j)) := fun y => by
    have cp : ∀ i, ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ := fun i =>
      (s i).coupling_indep hU hV w.meas (hZ i U hU) (hZ i V hV)
    rw [← sum_add_sum_compl (touch y), add_comm]
    refine add_le_add ?_ ?_
    · have e1 : ∀ i ∈ (touch y)ᶜ, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          e.F y (up Λ Λ' i E) = H y * p y + H y * (e.F y (up Λ Λ' i E) - p y) := fun i hi => by
        obtain ⟨γ, c⟩ := cp i
        rw [c.heatR_fix_left (rough y) (blind y i (mem_compl.1 hi)),
          c.heatR_fix_right (rough y) (blind y i (mem_compl.1 hi))]
        ring
      rw [sum_congr rfl e1, sum_add_distrib, sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _),
        ← mul_sum]
      have e2 : ∑ i ∈ (touch y)ᶜ, (e.F y (up Λ Λ' i E) - p y) ≤ e.ε * #(touch y) * p y :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
          sub_nonneg.2 (e.mono _ _ _ (subset_up Λ Λ' i E))).trans (e.slow y E)
      have := mul_le_mul_of_nonneg_left e2 (H0 y)
      linarith
    · have l0 := e.lift_nonneg
      have M0 : (0 : ℝ) ≤ #(touch y) := Nat.cast_nonneg _
      have e1 : ∑ i ∈ touch y, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          e.F y (up Λ Λ' i E) ≤ (#(touch y) * (2 * B + ∑ j, c y j * H j)) * (e.lift * p y) := by
        calc _ ≤ ∑ i ∈ touch y, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
              (e.lift * p y) := sum_le_sum fun i _ => by
                obtain ⟨γ, c⟩ := cp i
                exact mul_le_mul_of_nonneg_left (e.fast y i E)
                  (add_nonneg (c.heatR_nonneg_left (rough y)) (c.heatR_nonneg_right (rough y)))
          _ ≤ _ := by
                rw [← sum_mul, sum_add_distrib]
                refine mul_le_mul_of_nonneg_right ((add_le_add (c3 y U gU hU) (c3 y V gV hV)).trans (le_of_eq ?_))
                  (mul_nonneg l0 (p0 y))
                simp_rw [hH, mul_add, sum_add_distrib]; ring
      refine e1.trans ?_
      have f1 : p y ≤ ∑ x, e.g x y * d x := by
        refine (e.sum_le y E).trans (le_of_eq ?_)
        rw [sum_mem_ite]
        exact sum_congr rfl fun x _ => by rw [hd]; dsimp only; rw [dis_eq_ite, mul_ite, mul_one, mul_zero]
      have g1 : #(touch y) * (2 * B) * (e.lift * p y) ≤ ∑ x, e.lift * (2 * B) * #(touch y) * e.g x y * d x := by
        calc _ ≤ #(touch y) * (2 * B) * (e.lift * ∑ x, e.g x y * d x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 l0) (by positivity)
          _ = _ := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
      have g2 : #(touch y) * (∑ j, c y j * H j) * (e.lift * p y) ≤
          ∑ j, e.lift * e.κ * #(touch y) * c y j * (H j * p j) := by
        rw [mul_sum, sum_mul]
        refine sum_le_sum fun j _ => ?_
        have f2 : c y j * p y ≤ c y j * (e.κ * p j) := by
          by_cases hj : c y j = 0
          · rw [hj, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (e.far y j (c1 y j hj) E) (c0 y j)
        calc _ = #(touch y) * e.lift * H j * (c y j * p y) := by ring
          _ ≤ #(touch y) * e.lift * H j * (c y j * (e.κ * p j)) :=
              mul_le_mul_of_nonneg_left f2 (mul_nonneg (mul_nonneg M0 l0) (H0 j))
          _ = _ := by ring
      calc _ = #(touch y) * (2 * B) * (e.lift * p y) + #(touch y) * (∑ j, c y j * H j) * (e.lift * p y) := by ring
        _ ≤ _ := add_le_add g1 g2
  have partB' : ∑ i, ∑ y, b y * ((heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
      e.F y (up Λ Λ' i E)) ≤ ∑ j, (Fintype.card ι - #(touch j) + e.ε * #(touch j)) * b j * (H j * p j) +
          (∑ x, (∑ y, b y * (e.lift * (2 * B) * #(touch y) * e.g x y)) * d x +
            ∑ j, (∑ y, b y * (e.lift * e.κ * #(touch y) * c y j)) * (H j * p j)) := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => (mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (partB y) (hb y))).trans (le_of_eq ?_)
    have b2 : ∀ y, b y * ((Fintype.card ι - #(touch y) + e.ε * #(touch y)) * (H y * p y) +
        (∑ x, e.lift * (2 * B) * #(touch y) * e.g x y * d x + ∑ j, e.lift * e.κ * #(touch y) * c y j * (H j * p j))) =
        (Fintype.card ι - #(touch y) + e.ε * #(touch y)) * b y * (H y * p y) +
          (∑ x, b y * (e.lift * (2 * B) * #(touch y) * e.g x y) * d x +
            ∑ j, b y * (e.lift * e.κ * #(touch y) * c y j) * (H j * p j)) := fun y => by
      rw [mul_add, mul_add, mul_sum, mul_sum]
      refine congrArg₂ (· + ·) (by ring) (congrArg₂ (· + ·) ?_ ?_) <;> exact sum_congr rfl fun _ _ => by ring
    refine (sum_congr rfl fun y _ => b2 y).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_) <;>
      exact sum_comm.trans (sum_congr rfl fun _ _ => (sum_mul _ _ _).symm)
  refine (add_le_add partA.le partB').trans (le_of_eq ?_)
  have split : ∀ u v t : Q → ℝ, ∑ x, (u x + v x) * t x = ∑ x, u x * t x + ∑ x, v x * t x := fun u v t => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => add_mul _ _ _
  have a1 := split (fun x => (Fintype.card ι - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z)
    (fun x => ∑ y, b y * (e.lift * (2 * B) * #(touch y) * e.g x y)) d
  have b1 := split (fun j => (Fintype.card ι - #(touch j) + e.ε * #(touch j)) * b j +
    ∑ y, b y * (e.lift * e.κ * #(touch y) * c y j))
    (fun j => ∑ i, ∑ z ∈ Λ i, a z * (e.κ * if j ∈ J i then φ i j z else 0)) (fun j => H j * p j)
  have b2 := split (fun j => (Fintype.card ι - #(touch j) + e.ε * #(touch j)) * b j)
    (fun j => ∑ y, b y * (e.lift * e.κ * #(touch y) * c y j)) (fun j => H j * p j)
  refine Eq.trans ?_ (congrArg₂ (· + ·) a1 (b1.trans (congrArg (· + _) b2))).symm
  ring

end Step

/-! ## The drift: what the configurations outside `G` cost -/

section Drift
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' : ι → Finset Q} {G : Set (T → X)}

/-- The real part of the heat bath of a real function. -/
def bathR (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (i : ι) (f : (T → X) → ℝ) (U : T → X) : ℝ :=
  ((s i).bath μ (fun W => (f W : ℂ)) U).re

/-- One update, plus a cost `2` outside `G`, iterated. -/
def drift (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (G : Set (T → X)) : ℕ → (T → X) → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (drift s G m) U + Gᶜ.indicator (fun _ => 2) U

theorem bathR_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (i : ι) {f : (T → X) → ℝ} (r : Rough f) : Rough (bathR s i f) := by
  classical
  obtain ⟨M, hM⟩ := r.abs_le
  refine ⟨Complex.measurable_re.comp ((s i).map w ⟨_, r.mem⟩).2.1, fun U => ?_, M, fun U => ?_⟩
  · unfold bathR Split.bath
    split_ifs
    · exact r.nonneg U
    · rw [Complex.div_ofReal_re]
      refine div_nonneg ?_ ((s i).Z_nonneg U)
      unfold Split.num
      have e : ∀ V, ((f (glue cell (Λ i) U V) : ℝ) : ℂ) * ((s i).inner (glue cell (Λ i) U V) : ℂ) =
          ((f (glue cell (Λ i) U V) * (s i).inner (glue cell (Λ i) U V) : ℝ) : ℂ) := fun V => by push_cast; rfl
      simp_rw [e]
      rw [integral_complex_ofReal, Complex.ofReal_re]
      exact integral_nonneg fun V => mul_nonneg (r.nonneg _) ((s i).inner_nonneg _)
  · exact (Complex.re_le_norm _).trans ((s i).bath_le (fun V => by rw [Complex.norm_real]; exact hM V) U)

theorem drift_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G) (m : ℕ) : Rough (drift s G m) := by
  induction m with
  | zero => exact ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  | succ m ih =>
    choose M hM using fun i => (bathR_rough s i ih).bdd
    refine ⟨((Finset.measurable_sum _ fun i _ => (bathR_rough s i ih).meas).const_mul _).add (measurable_const.indicator hG.compl),
      fun U => add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => (bathR_rough s i ih).nonneg U))
        (Set.indicator_nonneg (fun _ _ => zero_le_two) U), (Fintype.card ι : ℝ)⁻¹ * ∑ i, M i + 2, fun U => ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hM i U) (by positivity))
      (Set.indicator_le_self' (fun _ _ => zero_le_two) U)

theorem drift_bad (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G) (m : ℕ) {U V : T → X} (h : U ∉ G ∨ V ∉ G) :
    2 ≤ drift s G (m + 1) U + drift s G (m + 1) V := by
  have key : ∀ W, W ∉ G → 2 ≤ drift s G (m + 1) W := fun W hW => by
    show 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (drift s G m) W + Gᶜ.indicator (fun _ => 2) W
    rw [Set.indicator_of_mem (show W ∈ Gᶜ from hW)]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sum_nonneg fun i _ => (bathR_rough s i (drift_rough s hG m)).nonneg W))
  have n := (drift_rough s hG (m + 1)).nonneg
  rcases h with h | h
  · linarith [key U h, n V]
  · linarith [key V h, n U]

theorem heatR_le_drift (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G) (m : ℕ) {U : T → X} (hU : 0 < w.toFun U) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, heatR μ cell w.toFun (Λ i) (drift s G m) U ≤ drift s G (m + 1) U := by
  have e : ∀ i, heatR μ cell w.toFun (Λ i) (drift s G m) U = bathR s i (drift s G m) U := fun i => by
    unfold heatR bathR; rw [(s i).heat_eq _ hU]
  simp_rw [e]
  exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_two) U)

theorem Weight.meanR_lin (w : Weight T μ) {f f' : (T → X) → ℝ} (r : Rough f) (r' : Rough f') (c : ℝ) :
    w.meanR (fun U => c * f U + f' U) = c * w.meanR f + w.meanR f' := by
  obtain ⟨M, hM⟩ := r.abs_le
  obtain ⟨M', hM'⟩ := r'.abs_le
  rw [w.meanR_eq, w.meanR_eq, w.meanR_eq]
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((w.intR r.meas hM).const_mul c) (w.intR r'.meas hM'), integral_const_mul]
  ring

theorem Weight.meanR_sum (w : Weight T μ) {κ : Type*} (t : Finset κ) {f : κ → (T → X) → ℝ} (r : ∀ i, Rough (f i)) :
    w.meanR (fun U => ∑ i ∈ t, f i U) = ∑ i ∈ t, w.meanR (f i) := by
  rw [w.meanR_eq]
  simp_rw [w.meanR_eq, sum_mul]
  rw [integral_finsetSum _ fun i _ => by obtain ⟨M, hM⟩ := (r i).abs_le; exact w.intR (r i).meas hM, sum_div]

/-- **The heat bath is stationary, so the drift costs only the probability of `Gᶜ`**, once for every update. -/
theorem meanR_drift [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hG : MeasurableSet G) (m : ℕ) :
    w.meanR (drift s G m) = 2 * m * w.meanR (Gᶜ.indicator fun _ => 1) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have i1 : Rough (Gᶜ.indicator fun _ : T → X => (1 : ℝ)) := ⟨measurable_const.indicator hG.compl,
    Set.indicator_nonneg fun _ _ => zero_le_one, 1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  induction m with
  | zero => simp [drift, Weight.meanR, w.mean_const 0]
  | succ m ih =>
    have R := drift_rough s hG m
    have S : Rough fun U => ∑ i, bathR s i (drift s G m) U := by
      choose M hM using fun i => (bathR_rough s i R).bdd
      exact ⟨Finset.measurable_sum _ fun i _ => (bathR_rough s i R).meas, fun U => sum_nonneg fun i _ => (bathR_rough s i R).nonneg U,
        ∑ i, M i, fun U => sum_le_sum fun i _ => hM i U⟩
    have z : Rough fun _ : T → X => (0 : ℝ) := ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
    have i2 : Rough (Gᶜ.indicator fun _ : T → X => (2 : ℝ)) := ⟨measurable_const.indicator hG.compl,
      Set.indicator_nonneg fun _ _ => zero_le_two, 2, Set.indicator_le_self' fun _ _ => zero_le_two⟩
    have e2 : w.meanR (Gᶜ.indicator fun _ => 2) = 2 * w.meanR (Gᶜ.indicator fun _ => 1) := by
      have h := w.meanR_lin i1 z 2
      have h0 : w.meanR (fun _ => 0) = 0 := by simp [Weight.meanR, w.mean_const 0]
      rw [h0, add_zero] at h
      rw [← h]
      congr 1; funext U
      by_cases hU : U ∈ Gᶜ <;> simp [hU]
    show w.meanR (fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (drift s G m) U + Gᶜ.indicator (fun _ => 2) U) = _
    rw [w.meanR_lin S i2, w.meanR_sum univ fun i => bathR_rough s i R, e2]
    have e3 : ∀ i, w.meanR (bathR s i (drift s G m)) = w.meanR (drift s G m) := fun i => (meanR_bath s hsub i R).2
    simp_rw [e3]
    rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn, ih]
    push_cast; ring

end Drift

section Osc
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {h : Q → (T → X) → ℝ}
  {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} (e : Front Λ Λ' J touch reach) {G : Set (T → X)}

/-- **The bound for a pair**, if the hypotheses hold for configurations in `G`. The bound holds for **all** pairs, with the extra term
`drift`, which does not depend on `f`. The proof is that of `graded_osc`. -/
theorem rare_osc [MeasurableEq X] [Nonempty ι] (hG : MeasurableSet G)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    (rough : ∀ y, Rough (h y)) {B δ φ₀ c₀ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (h1 : ContractsOn μ cell w.toFun G Λ Λ' J h δ φ₀) (h2 : HealsOn μ cell w.toFun G Λ touch reach h B c₀)
    (cov : ∀ z, ∃ i, z ∈ Λ i) (ne : ∀ y, (touch y).Nonempty)
    (hσ : (1 - c₀) / 2 ≤ 1 - e.lift * e.κ * c₀ - e.ε) (hW : 0 < e.W) (hl : 1 ≤ e.lift)
    (small : 16 * (e.lift * e.κ * e.W) * B * φ₀ ≤ (1 - c₀) * δ) (f : Obs w)
    (hf : ∀ U, ‖f U‖ ≤ 1) (m : ℕ) : ∃ a β : Q → ℝ, (∀ z, 0 ≤ a z) ∧ (∀ y, 0 ≤ β y) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
          ∑ z, a z + ∑ y, β y * (h y U + h y V) + (drift s G m U + drift s G m V)) ∧
      ∑ z, a z ≤ 2 * Fintype.card Q * Real.exp (-(healRate δ c₀ / Fintype.card ι)) ^ m ∧
      B * ∑ y, β y ≤ 2 * Fintype.card Q * Real.exp (-(healRate δ c₀ / Fintype.card ι)) ^ m := by
  classical
  obtain ⟨k, φ, k0, φ0, k1, k2, φ2⟩ := h1
  obtain ⟨c, c0, c1, c2, c3⟩ := h2
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have u : 0 < 1 - c₀ := by linarith
  set lam : ℝ := 8 * B * (e.lift * e.W) / (1 - c₀) with hlam
  have lam0 : 0 < lam := by positivity
  have hl1 : lam * (e.κ * φ₀) ≤ δ / 2 := by
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ u]; linarith
  have hl2 : e.lift * (2 * B) * e.W = lam * ((1 - c₀) / 4) := by rw [hlam]; field_simp; ring
  set ε : ℝ := healRate δ c₀ with hε
  have t1 : ε ≤ δ / 2 := by rw [hε, healRate]; linarith [min_le_left δ ((1 - c₀) / 2)]
  have t2 : ε ≤ (1 - c₀) / 4 := by rw [hε, healRate]; linarith [min_le_right δ ((1 - c₀) / 2)]
  have key : ∃ a b : Q → ℝ, (∀ z, 0 ≤ a z) ∧ (∀ y, 0 ≤ b y) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
          e.D cell h a b U V + (drift s G m U + drift s G m V)) ∧
      ∑ z, a z + lam * ∑ y, b y ≤ (∑ _z : Q, (2 : ℝ)) * Real.exp (-(ε / n)) ^ m := by
    induction m with
    | zero =>
      refine ⟨fun _ => 2, fun _ => 0, fun _ => by positivity, fun _ => le_rfl, fun U V _ _ => ?_, by simp⟩
      unfold Front.D drift
      simp only [zero_mul, sum_const_zero, add_zero, pow_zero, Module.End.one_apply]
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
      obtain ⟨a, b, a0, b0, osc, tot⟩ := ih
      set g : Obs w := ((avg fun i => (s i).map w) ^ m) f with hg
      refine ⟨fun x => n⁻¹ * e.nextA k B a b x, fun j => n⁻¹ * e.nextB c φ a b j,
        fun x => mul_nonneg (inv_nonneg.2 hn.le) (e.nextA_nonneg k0 hB.le a0 b0 x),
        fun j => mul_nonneg (inv_nonneg.2 hn.le) (e.nextB_nonneg c0 φ0 a0 b0 j), fun U V hU hV => ?_, ?_⟩
      · have r0 := fun W => (drift_rough s hG m).nonneg W
        by_cases bad : U ∉ G ∨ V ∉ G
        · have D0 : 0 ≤ e.D cell h (fun x => n⁻¹ * e.nextA k B a b x) (fun j => n⁻¹ * e.nextB c φ a b j) U V :=
            add_nonneg (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hn.le) (e.nextA_nonneg k0 hB.le a0 b0 x)) dis_nonneg)
              (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hn.le) (e.nextB_nonneg c0 φ0 a0 b0 j))
                (mul_nonneg (add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)) (e.nonneg _ _)))
          have t := (norm_sub_le (((avg fun i => (s i).map w) ^ (m + 1)) f U) (((avg fun i => (s i).map w) ^ (m + 1)) f V)).trans
            (add_le_add (pow_avg_le s (m + 1) f hf U) (pow_avg_le s (m + 1) f hf V))
          have d := drift_bad s hG m bad
          linarith
        push Not at bad
        rw [pow_succ', Module.End.mul_apply, ← hg]
        have eD : e.D cell h (fun x => n⁻¹ * e.nextA k B a b x) (fun j => n⁻¹ * e.nextB c φ a b j) U V =
            n⁻¹ * e.D cell h (e.nextA k B a b) (e.nextB c φ a b) U V := by
          unfold Front.D
          rw [mul_add, mul_sum, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => by ring
        rw [eD, avg_eq s g hU, avg_eq s g hV, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (rare_step e s hZ rough hB.le blind k0 φ0 k1 c0 c1 c3 g.2 a0 b0 (drift_rough s hG m) osc bad.1 bad.2 hU hV))
          (inv_nonneg.2 hn.le)).trans ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [sum_add_distrib, mul_add]
        exact add_le_add (heatR_le_drift s hG m hU) (heatR_le_drift s hG m hV)
      · rw [← mul_sum, ← mul_sum]
        have s1 := e.sum_nextA (k := k) (δ := δ) hB.le a0 b0 k2
        have s2 := mul_le_mul_of_nonneg_left (e.sum_nextB (c := c) (φ := φ) a0 b0 c2 φ2) lam0.le
        have s3 : ∑ x, e.nextA k B a b x + lam * ∑ j, e.nextB c φ a b j ≤ (n - ε) * (∑ z, a z + lam * ∑ y, b y) := by
          refine (add_le_add s1 s2).trans ?_
          have za : ∀ z, (n - δ * #{i | z ∈ Λ i}) * a z + lam * (e.κ * φ₀ * (#{i | z ∈ Λ i} * a z)) ≤
              (n - ε) * a z := fun z => by
            have N1 : (1 : ℝ) ≤ #{i | z ∈ Λ i} := by
              obtain ⟨i, hi⟩ := cov z
              exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
            have v0 : (0 : ℝ) ≤ #{i | z ∈ Λ i} * a z := mul_nonneg (by linarith) (a0 z)
            have v1 := mul_le_mul_of_nonneg_right hl1 v0
            have v2 : ε * a z ≤ δ / 2 * (#{i | z ∈ Λ i} * a z) :=
              mul_le_mul t1 (le_mul_of_one_le_left (a0 z) N1) (a0 z) (by linarith)
            linarith
          have zb : ∀ y, e.lift * (2 * B) * e.W * (#(touch y) * b y) +
              lam * ((n - (1 - e.lift * e.κ * c₀ - e.ε) * #(touch y)) * b y) ≤ (n - ε) * (lam * b y) := fun y => by
            have M1 : (1 : ℝ) ≤ #(touch y) := by exact_mod_cast card_pos.2 (ne y)
            have v0 : (0 : ℝ) ≤ lam * (#(touch y) * b y) := mul_nonneg lam0.le (mul_nonneg (by linarith) (b0 y))
            have v1 := mul_le_mul_of_nonneg_right hσ v0
            have v2 : ε * (lam * b y) ≤ (1 - c₀) / 4 * (lam * (#(touch y) * b y)) :=
              mul_le_mul t2 (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (b0 y) M1) lam0.le)
                (mul_nonneg lam0.le (b0 y)) (by linarith)
            rw [hl2]
            linarith
          have w1 : ∑ z, (Fintype.card ι - δ * #{i | z ∈ Λ i}) * a z +
              lam * ∑ z, e.κ * φ₀ * (#{i | z ∈ Λ i} * a z) ≤ (n - ε) * ∑ z, a z := by
            rw [mul_sum _ _ lam, mul_sum _ _ (n - ε), ← sum_add_distrib]
            exact sum_le_sum fun z _ => za z
          have w2 : ∑ y, e.lift * (2 * B) * e.W * (#(touch y) * b y) +
              lam * ∑ y, (Fintype.card ι - (1 - e.lift * e.κ * c₀ - e.ε) * #(touch y)) * b y ≤
                (n - ε) * (lam * ∑ y, b y) := by
            rw [mul_sum _ _ lam, mul_sum _ _ lam, mul_sum _ _ (n - ε), ← sum_add_distrib]
            exact sum_le_sum fun y _ => zb y
          rw [mul_add, mul_add]
          linarith
        have E : n - ε ≤ n * Real.exp (-(ε / n)) := by
          have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(ε / n))) hn.le
          have e1 : n * (-(ε / n) + 1) = n - ε := by field_simp; ring
          linarith
        have S0 : 0 ≤ ∑ z, a z + lam * ∑ y, b y :=
          add_nonneg (sum_nonneg fun z _ => a0 z) (mul_nonneg lam0.le (sum_nonneg fun z _ => b0 z))
        calc _ = n⁻¹ * (∑ x, e.nextA k B a b x + lam * ∑ j, e.nextB c φ a b j) := by ring
          _ ≤ n⁻¹ * (n * Real.exp (-(ε / n)) * (∑ z, a z + lam * ∑ y, b y)) :=
              mul_le_mul_of_nonneg_left (s3.trans (mul_le_mul_of_nonneg_right E S0)) (inv_nonneg.2 hn.le)
          _ = Real.exp (-(ε / n)) * (∑ z, a z + lam * ∑ y, b y) := by field_simp
          _ ≤ Real.exp (-(ε / n)) * _ := mul_le_mul_of_nonneg_left tot (Real.exp_pos _).le
          _ = _ := by ring
  obtain ⟨a, b, a0, b0, osc, tot⟩ := key
  have eF : (∑ _z : Q, (2 : ℝ)) = 2 * Fintype.card Q := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [eF] at tot
  have Sa0 : 0 ≤ ∑ z, a z := sum_nonneg fun z _ => a0 z
  have Sb0 : 0 ≤ ∑ z, b z := sum_nonneg fun z _ => b0 z
  have Fu : ∀ y, e.F y univ ≤ e.W := fun y => (e.sum_le y univ).trans (e.sum y)
  refine ⟨a, fun y => b y * e.W, a0, fun y => mul_nonneg (b0 y) hW.le, fun U V hU hV =>
    (osc U V hU hV).trans (add_le_add_left ?_ _), ?_, ?_⟩
  · refine add_le_add (sum_le_sum fun z _ => mul_le_of_le_one_right (a0 z) dis_le_one) (sum_le_sum fun y _ => ?_)
    have H0 : 0 ≤ h y U + h y V := add_nonneg ((rough y).nonneg _) ((rough y).nonneg _)
    calc _ ≤ b y * ((h y U + h y V) * e.W) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((e.mono _ _ _ (subset_univ _)).trans (Fu y)) H0) (b0 y)
      _ = _ := by ring
  · linarith [mul_nonneg lam0.le Sb0]
  · rw [← sum_mul]
    have l1 : B * e.W ≤ lam := by
      rw [hlam, le_div_iff₀ u]
      have p := mul_pos hB hW
      have q1 : B * e.W * (1 - c₀) ≤ B * e.W * 1 := mul_le_mul_of_nonneg_left (by linarith) p.le
      have q2 : B * e.W * 1 ≤ B * e.W * e.lift := mul_le_mul_of_nonneg_left hl p.le
      have q3 : 8 * B * (e.lift * e.W) = 8 * (B * e.W * e.lift) := by ring
      rw [q3]; linarith
    have := mul_le_mul_of_nonneg_right l1 Sb0
    linarith [show B * ((∑ y, b y) * e.W) = B * e.W * ∑ y, b y by ring]

/-- **The mean is close to the value at one configuration**, up to its roughness, the mean roughness and the drift. -/
theorem rare_center [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G)
    (rough : ∀ y, Rough (h y)) {B E M : ℝ} (hB : 0 < B) (hM0 : 0 ≤ M) (hM : ∀ y, w.meanR (h y) ≤ M) (f : Obs w) (m : ℕ) {a β : Q → ℝ}
    (β0 : ∀ y, 0 ≤ β y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V →
      ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
        ∑ z, a z + ∑ y, β y * (h y U + h y V) + (drift s G m U + drift s G m V)) (ha : ∑ z, a z ≤ E)
    (hb : B * ∑ y, β y ≤ E) {o : T → X} (ho : 0 < w.toFun o) :
    ‖w.mean f - ((avg fun i => (s i).map w) ^ m) f o‖ ≤
      E * (1 + (∑ y, h y o) / B + M / B) + drift s G m o + 2 * m * w.meanR (Gᶜ.indicator fun _ => 1) := by
  set g := ((avg fun i => (s i).map w) ^ m) f with hg
  have D := drift_rough s hG m
  have Sβ : ∑ y, β y ≤ E / B := by rw [le_div_iff₀ hB]; linarith
  have H : Rough fun U => ∑ y, β y * h y U := by
    choose K hK using fun y => (rough y).bdd
    exact ⟨Finset.measurable_sum _ fun y _ => (rough y).meas.const_mul _, fun U => sum_nonneg fun y _ => mul_nonneg (β0 y) ((rough y).nonneg U),
      ∑ y, β y * K y, fun U => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hK y U) (β0 y)⟩
  have b1 : ∑ y, β y * h y o ≤ (∑ y, β y) * ∑ y, h y o := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (single_le_sum (f := β) (fun y _ => β0 y) (mem_univ y)) ((rough y).nonneg o)
  have S0 : 0 ≤ ∑ y, h y o := sum_nonneg fun y _ => (rough y).nonneg o
  set c : ℝ := ∑ z, a z + ∑ y, β y * h y o + drift s G m o with hc
  have C : Integrable (fun U => c * w.toFun U) (Measure.pi fun _ : T => μ) := w.integrable_self.const_mul c
  obtain ⟨K1, hK1⟩ := H.abs_le
  obtain ⟨K2, hK2⟩ := D.abs_le
  have I1 := w.intR H.meas hK1
  have I2 := w.intR D.meas hK2
  have ex : ∀ U, (c + ∑ y, β y * h y U + drift s G m U) * w.toFun U =
      c * w.toFun U + (∑ y, β y * h y U) * w.toFun U + drift s G m U * w.toFun U := fun U => by ring
  have i1 : Integrable (fun U => (c + ∑ y, β y * h y U + drift s G m U) * w.toFun U) (Measure.pi fun _ : T => μ) := by
    simp_rw [ex]; exact (C.add I1).add I2
  have e1 : w.meanR (fun U => c + ∑ y, β y * h y U + drift s G m U) =
      c + ∑ y, β y * w.meanR (h y) + w.meanR (drift s G m) := by
    have l : w.meanR (fun U => ∑ y, β y * h y U) = ∑ y, β y * w.meanR (h y) := by
      rw [w.meanR_sum univ (f := fun y U => β y * h y U) fun y => ?_]
      · refine sum_congr rfl fun y _ => ?_
        rw [w.meanR_eq, w.meanR_eq]
        simp_rw [mul_assoc]
        rw [integral_const_mul, mul_div_assoc]
      · obtain ⟨K, hK⟩ := (rough y).bdd
        exact ⟨(rough y).meas.const_mul _, fun U => mul_nonneg (β0 y) ((rough y).nonneg U), β y * K,
          fun U => mul_le_mul_of_nonneg_left (hK U) (β0 y)⟩
    rw [← l, w.meanR_eq, w.meanR_eq, w.meanR_eq]
    simp_rw [ex]
    rw [integral_add (f := fun U => c * w.toFun U + (∑ y, β y * h y U) * w.toFun U) (C.add I1) I2, integral_add C I1,
      integral_const_mul, add_div, add_div, mul_div_assoc, div_self w.pos.ne', mul_one]
  rw [← (mean_pow_avg s hsub f m).2, ← w.mean_sub_const g.2]
  refine (w.norm_mean_le_meanR i1 fun U hU => (osc U o hU ho).trans (le_of_eq ?_)).trans ?_
  · rw [hc]
    simp only [mul_add, sum_add_distrib]
    ring
  · rw [e1, hc, meanR_drift s hsub hG]
    have b2 : ∑ y, β y * w.meanR (h y) ≤ ∑ y, β y * M := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hM y) (β0 y)
    have b3 := mul_le_mul_of_nonneg_right Sβ S0
    have b4 : ∑ y, β y * M ≤ E / B * M := by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right Sβ hM0
    have b5 : E * (1 + (∑ y, h y o) / B + M / B) = E + E / B * ∑ y, h y o + E / B * M := by field_simp
    rw [b5]
    linarith

end Osc
end YangMills.LocalBox

#print axioms YangMills.LocalBox.rare_osc
#print axioms YangMills.LocalBox.rare_center
