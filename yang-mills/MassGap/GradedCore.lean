import MassGap.ExcursionTorus

/-! # Contraction that degrades with the roughness

`GradedContracts` has no level `K`: the coupling may fail with an extra probability `∑ φ j z * (h j U + h j V)`, linear in
the roughness near the box. Only the mean of `φ` has to be small.

`Front` is what the proof needs to know about the spread of differences: a function `F y E` of the set `E` of cells that
differ, which one sweep raises by a fraction `ε` only. `graded_relaxes`: `GradedContracts` and `Heals` give relaxation if the
mean of `φ`, times the roughness `B` and the sum of the weights of the front, is small. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]

/-- **Hypothesis 1, graded.** If `U` and `V` differ next to the block, the heat baths can be coupled so that the cell `z`
differs with probability at most `∑ k y z` over the cells `y` that differ, plus `∑ φ j z * (h j U + h j V)` over the cells `j`
near the block. On average over the blocks that contain `z`, the influences are at most `1 - δ` and the sum of `φ` is
at most `φ₀`. -/
def GradedContracts (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ Λ' J : ι → Finset Q) (h : Q → (T → X) → ℝ)
    (δ φ₀ : ℝ) : Prop :=
  ∃ (k φ : ι → Q → Q → ℝ), (∀ i y z, 0 ≤ k i y z) ∧ (∀ i j z, 0 ≤ φ i j z) ∧
    (∀ i U V, 0 < w U → 0 < w V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V)) ∧
    (∀ z, ∑ i with z ∈ Λ i, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ Λ i}) ∧
    ∀ z, ∑ i with z ∈ Λ i, ∑ j ∈ J i, φ i j z ≤ φ₀ * #{i | z ∈ Λ i}

/-- The cells that differ. -/
def diff (cell : T → Q) (U V : T → X) : Finset Q := open Classical in {z | ∃ e, cell e = z ∧ U e ≠ V e}

theorem mem_diff {cell : T → Q} {U V : T → X} {z : Q} : z ∈ diff cell U V ↔ ∃ e, cell e = z ∧ U e ≠ V e := by
  simp [diff]

theorem dis_eq_ite (cell : T → Q) (U V : T → X) (z : Q) : dis cell z U V = if z ∈ diff cell U V then 1 else 0 := by
  classical
  unfold dis
  simp only [mem_diff]

/-- The differences after an update of the block `i`, at worst. -/
def up (Λ Λ' : ι → Finset Q) (i : ι) (E : Finset Q) : Finset Q := if Disjoint E (Λ' i) then E else E ∪ Λ i

theorem subset_up (Λ Λ' : ι → Finset Q) (i : ι) (E : Finset Q) : E ⊆ up Λ Λ' i E := by
  unfold up; split_ifs
  exacts [Subset.rfl, subset_union_left]

/-- How differences spread, seen from the cell `y`. -/
structure Front (Λ Λ' J : ι → Finset Q) (touch : Q → Finset ι) (reach : Q → Q → Prop) where
  F : Q → Finset Q → ℝ
  g : Q → Q → ℝ
  ε : ℝ
  lift : ℝ
  κ : ℝ
  W : ℝ
  nonneg : ∀ y E, 0 ≤ F y E
  mono : ∀ y E E', E ⊆ E' → F y E ≤ F y E'
  g_nonneg : ∀ x y, 0 ≤ g x y
  ε_nonneg : 0 ≤ ε
  lift_nonneg : 0 ≤ lift
  κ_nonneg : 0 ≤ κ
  slow : ∀ y E, ∑ i, (F y (up Λ Λ' i E) - F y E) ≤ ε * #(touch y) * F y E
  fast : ∀ y i E, F y (up Λ Λ' i E) ≤ lift * F y E
  seen : ∀ i E, ¬ Disjoint E (Λ' i) → ∀ j ∈ J i, 1 ≤ κ * F j E
  far : ∀ y j, reach y j → ∀ E, F y E ≤ κ * F j E
  sum_le : ∀ y E, F y E ≤ ∑ x ∈ E, g x y
  sum : ∀ y, ∑ x, g x y ≤ W

section
variable {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} (e : Front Λ Λ' J touch reach)

namespace Front

/-- The bound for the change of a function. -/
def D (cell : T → Q) (h : Q → (T → X) → ℝ) (a b : Q → ℝ) (U V : T → X) : ℝ :=
  ∑ z, a z * dis cell z U V + ∑ y, b y * ((h y U + h y V) * e.F y (diff cell U V))

/-- New coefficients of the differences, times the number of blocks. -/
def nextA (k : ι → Q → Q → ℝ) (B : ℝ) (a b : Q → ℝ) (x : Q) : ℝ :=
  (Fintype.card ι - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z +
    ∑ y, b y * (e.lift * (2 * B) * #(touch y) * e.g x y)

/-- New coefficients of the roughness, times the number of blocks. -/
def nextB (c : Q → Q → ℝ) (φ : ι → Q → Q → ℝ) (a b : Q → ℝ) (j : Q) : ℝ :=
  (Fintype.card ι - #(touch j) + e.ε * #(touch j)) * b j + ∑ y, b y * (e.lift * e.κ * #(touch y) * c y j) +
    ∑ i, ∑ z ∈ Λ i, a z * (e.κ * if j ∈ J i then φ i j z else 0)

variable {k φ : ι → Q → Q → ℝ} {c : Q → Q → ℝ} {B : ℝ} {a b : Q → ℝ}

theorem nextA_nonneg (k0 : ∀ i y z, 0 ≤ k i y z) (hB : 0 ≤ B) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y) (x : Q) :
    0 ≤ e.nextA k B a b x := by
  have h1 : (#{i | x ∈ Λ i} : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  have := e.lift_nonneg
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (ha x)) (sum_nonneg fun i _ => sum_nonneg fun z _ =>
    mul_nonneg (ha z) (k0 _ _ _))) (sum_nonneg fun y _ => mul_nonneg (hb y)
      (mul_nonneg (by positivity) (e.g_nonneg _ _)))

theorem nextB_nonneg (c0 : ∀ y j, 0 ≤ c y j) (φ0 : ∀ i j z, 0 ≤ φ i j z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (j : Q) : 0 ≤ e.nextB c φ a b j := by
  have h1 : (#(touch j) : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  have := e.lift_nonneg; have := e.κ_nonneg
  have h2 := mul_nonneg e.ε_nonneg (Nat.cast_nonneg (α := ℝ) #(touch j))
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (hb j)) (sum_nonneg fun y _ => mul_nonneg (hb y)
    (mul_nonneg (by positivity) (c0 _ _)))) (sum_nonneg fun i _ => sum_nonneg fun z _ => mul_nonneg (ha z)
      (mul_nonneg e.κ_nonneg (by split_ifs; exacts [φ0 _ _ _, le_rfl])))

theorem swap (u : ι → Q → Q → ℝ) : ∑ x, ∑ i, ∑ z ∈ Λ i, a z * u i x z = ∑ z, a z * ∑ i with z ∈ Λ i, ∑ y, u i y z := by
  rw [sum_comm]
  simp_rw [sum_mem_ite (Λ _)]
  refine (sum_congr rfl fun i _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [mul_sum]
  · simp

theorem sum_nextA {δ : ℝ} (hB : 0 ≤ B) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (k2 : ∀ z, ∑ i with z ∈ Λ i, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ Λ i}) :
    ∑ x, e.nextA k B a b x ≤ ∑ z, (Fintype.card ι - δ * #{i | z ∈ Λ i}) * a z +
      ∑ y, e.lift * (2 * B) * e.W * (#(touch y) * b y) := by
  unfold nextA
  rw [sum_add_distrib, sum_add_distrib, swap, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun z _ => ?_) ?_
  · have := mul_le_mul_of_nonneg_left (k2 z) (ha z)
    linarith
  · rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum, ← mul_sum]
    have h0 : 0 ≤ b y * (e.lift * (2 * B) * #(touch y)) := by
      have := hb y; have := e.lift_nonneg; positivity
    calc _ = b y * (e.lift * (2 * B) * #(touch y)) * ∑ x, e.g x y := by ring
      _ ≤ b y * (e.lift * (2 * B) * #(touch y)) * e.W := mul_le_mul_of_nonneg_left (e.sum y) h0
      _ = _ := by ring

theorem sum_nextB {c₀ φ₀ : ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y) (c2 : ∀ y, ∑ j, c y j ≤ c₀)
    (φ2 : ∀ z, ∑ i with z ∈ Λ i, ∑ j ∈ J i, φ i j z ≤ φ₀ * #{i | z ∈ Λ i}) :
    ∑ j, e.nextB c φ a b j ≤ ∑ y, (Fintype.card ι - (1 - e.lift * e.κ * c₀ - e.ε) * #(touch y)) * b y +
      ∑ z, e.κ * φ₀ * (#{i | z ∈ Λ i} * a z) := by
  unfold nextB
  rw [sum_add_distrib, sum_add_distrib, swap fun i j z => e.κ * if j ∈ J i then φ i j z else 0]
  refine add_le_add ?_ (sum_le_sum fun z _ => ?_)
  · rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum, ← mul_sum]
    have h0 : 0 ≤ b y * (e.lift * e.κ * #(touch y)) := by
      have := hb y; have := e.lift_nonneg; have := e.κ_nonneg; positivity
    have := mul_le_mul_of_nonneg_left (c2 y) h0
    nlinarith
  · have e1 : ∑ i with z ∈ Λ i, ∑ j, (e.κ * if j ∈ J i then φ i j z else 0) =
        e.κ * ∑ i with z ∈ Λ i, ∑ j ∈ J i, φ i j z := by
      simp_rw [← mul_sum, sum_mem_ite (J _)]
    rw [e1]
    calc _ ≤ a z * (e.κ * (φ₀ * #{i | z ∈ Λ i})) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (φ2 z) e.κ_nonneg) (ha z)
      _ = _ := by ring

end Front

variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {h : Q → (T → X) → ℝ}
  {k φ : ι → Q → Q → ℝ}

/-- **One block.** -/
theorem graded_block [MeasurableEq X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y))
    (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, 0 < w.toFun U → 0 < w.toFun V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V))
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (i : ι) :
    ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * dis cell x U V +
          ∑ j ∈ J i, e.κ * φ i j z * ((h j U + h j V) * e.F j (diff cell U V))) else a z * dis cell z U V) +
        ∑ y, b y * ((heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          e.F y (up Λ Λ' i (diff cell U V))) := by
  have H0 : ∀ j, 0 ≤ h j U + h j V := fun j => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  by_cases same : ∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d
  · obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV same
    obtain ⟨d, hd, -, hne⟩ := same
    have hE : ¬ Disjoint (diff cell U V) (Λ' i) := not_disjoint_iff.2 ⟨cell d, mem_diff.2 ⟨d, rfl, hne⟩, hd⟩
    refine c.sub_le (g := fun y U V => e.F y (diff cell U V)) hf ha hb rough osc ?_ fun z hz => ?_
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
    refine c.sub_le (g := fun y U V => e.F y (diff cell U V)) hf ha hb rough osc ?_ fun z hz => ?_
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

/-- **One sweep, summed over the blocks.** -/
theorem graded_step [MeasurableEq X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y)) {B : ℝ} (hB : 0 ≤ B)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, 0 < w.toFun U → 0 < w.toFun V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V))
    {c : Q → Q → ℝ} (c0 : ∀ y j, 0 ≤ c y j) (c1 : ∀ y j, c y j ≠ 0 → reach y j)
    (c3 : ∀ y U, 0 < w.toFun U → ∑ i ∈ touch y, heatR μ cell w.toFun (Λ i) (h y) U ≤
      #(touch y) * (B + ∑ j, c y j * h j U))
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) :
    ∑ i, ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      e.D cell h (e.nextA k B a b) (e.nextB c φ a b) U V := by
  classical
  refine (sum_le_sum fun i _ => graded_block e s hZ rough k0 φ0 k1 hf ha hb osc hU hV i).trans ?_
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
                refine mul_le_mul_of_nonneg_right ((add_le_add (c3 y U hU) (c3 y V hV)).trans (le_of_eq ?_))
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

/-- **Graded contraction and healing give relaxation.** `small` is the only condition on the constants. -/
theorem graded_relaxes [MeasurableEq X] [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    (rough : ∀ y, Rough (h y)) {B δ φ₀ c₀ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hc1 : c₀ < 1)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (h1 : GradedContracts μ cell w.toFun Λ Λ' J h δ φ₀) (h2 : Heals μ cell w.toFun Λ touch reach h B c₀)
    (cov : ∀ z, ∃ i, z ∈ Λ i) (ne : ∀ y, (touch y).Nonempty)
    (hσ : (1 - c₀) / 2 ≤ 1 - e.lift * e.κ * c₀ - e.ε) (hW : 0 < e.lift * e.W)
    (small : 16 * (e.lift * e.κ * e.W) * B * φ₀ ≤ (1 - c₀) * δ) : Relaxes w s (healRate δ c₀) := by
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
  refine relaxes_of_osc hsub s fun f => ?_
  have key : ∃ F : ℝ, 0 ≤ F ∧ ∀ m : ℕ, ∃ a b : Q → ℝ, (∀ z, 0 ≤ a z) ∧ (∀ y, 0 ≤ b y) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤ e.D cell h a b U V) ∧
      ∑ z, a z + lam * ∑ y, b y ≤ F * Real.exp (-(ε / n)) ^ m := by
    obtain ⟨-, F, hF⟩ := f.2
    refine ⟨∑ _z : Q, 2 * |F|, sum_nonneg fun _ _ => by positivity, fun m => ?_⟩
    induction m with
    | zero =>
      refine ⟨fun _ => 2 * |F|, fun _ => 0, fun _ => by positivity, fun _ => le_rfl, fun U V _ _ => ?_, by simp⟩
      unfold Front.D
      simp only [zero_mul, sum_const_zero, add_zero, pow_zero, Module.End.one_apply]
      by_cases hUV : U = V
      · rw [hUV, sub_self, norm_zero]
        exact sum_nonneg fun z _ => mul_nonneg (by positivity) dis_nonneg
      · obtain ⟨d, hd⟩ := Function.ne_iff.1 hUV
        have a1 := single_le_sum (f := fun z => 2 * |F| * dis cell z U V)
          (fun z _ => mul_nonneg (by positivity) dis_nonneg) (mem_univ (cell d))
        simp only [dis_eq_one hd, mul_one] at a1
        refine le_trans ((norm_sub_le _ _).trans ?_) a1
        linarith [(hF U).trans (le_abs_self F), (hF V).trans (le_abs_self F)]
    | succ m ih =>
      obtain ⟨a, b, a0, b0, osc, tot⟩ := ih
      set g : Obs w := ((avg fun i => (s i).map w) ^ m) f with hg
      refine ⟨fun x => n⁻¹ * e.nextA k B a b x, fun j => n⁻¹ * e.nextB c φ a b j,
        fun x => mul_nonneg (inv_nonneg.2 hn.le) (e.nextA_nonneg k0 hB.le a0 b0 x),
        fun j => mul_nonneg (inv_nonneg.2 hn.le) (e.nextB_nonneg c0 φ0 a0 b0 j), fun U V hU hV => ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, ← hg]
        have eD : e.D cell h (fun x => n⁻¹ * e.nextA k B a b x) (fun j => n⁻¹ * e.nextB c φ a b j) U V =
            n⁻¹ * e.D cell h (e.nextA k B a b) (e.nextB c φ a b) U V := by
          unfold Front.D
          rw [mul_add, mul_sum, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => by ring
        rw [eD, avg_eq s g hU, avg_eq s g hV, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (graded_step e s hZ rough hB.le blind k0 φ0 k1 c0 c1 c3 g.2 a0 b0 osc hU hV)) (inv_nonneg.2 hn.le)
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
  obtain ⟨F, hF, key⟩ := key
  choose H hH using fun y => (rough y).bdd
  set Hm : ℝ := ∑ y, |H y| with hHm
  set Sm : ℝ := ∑ y, e.F y univ with hSm
  have Hm0 : 0 ≤ Hm := sum_nonneg fun _ _ => abs_nonneg _
  have Sm0 : 0 ≤ Sm := sum_nonneg fun _ _ => e.nonneg _ _
  set R : ℝ := 2 * Hm * Sm with hR
  have R0 : 0 ≤ R := by positivity
  refine ⟨(1 + R / lam) * F, by positivity, fun m U V hU hV => ?_⟩
  obtain ⟨a, b, a0, b0, osc, tot⟩ := key m
  have Sa0 : 0 ≤ ∑ z, a z := sum_nonneg fun z _ => a0 z
  have Sb0 : 0 ≤ ∑ z, b z := sum_nonneg fun z _ => b0 z
  have d1 : ∑ z, a z * dis cell z U V ≤ ∑ z, a z := sum_le_sum fun z _ => mul_le_of_le_one_right (a0 z) dis_le_one
  have d2 : ∑ y, b y * ((h y U + h y V) * e.F y (diff cell U V)) ≤ R * ∑ y, b y := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (b0 y)
    have hy : ∀ W, h y W ≤ Hm := fun W => (hH y W).trans ((le_abs_self _).trans
      (single_le_sum (f := fun y => |H y|) (fun _ _ => abs_nonneg _) (mem_univ y)))
    exact mul_le_mul (by linarith [hy U, hy V]) ((e.mono _ _ _ (subset_univ _)).trans
      (single_le_sum (f := fun y => e.F y univ) (fun _ _ => e.nonneg _ _) (mem_univ y))) (e.nonneg _ _) (by positivity)
  have d3 : R * ∑ y, b y = R / lam * (lam * ∑ y, b y) := by field_simp
  have d4 : 0 ≤ R / lam := by positivity
  have d5 : 0 ≤ lam * ∑ y, b y := by positivity
  calc _ ≤ e.D cell h a b U V := osc U V hU hV
    _ ≤ ∑ z, a z + R / lam * (lam * ∑ y, b y) := by rw [← d3]; exact add_le_add d1 d2
    _ ≤ (1 + R / lam) * (∑ z, a z + lam * ∑ y, b y) := by nlinarith
    _ ≤ (1 + R / lam) * (F * Real.exp (-(ε / n)) ^ m) := mul_le_mul_of_nonneg_left tot (by positivity)
    _ = _ := by ring

end

end YangMills.LocalBox
