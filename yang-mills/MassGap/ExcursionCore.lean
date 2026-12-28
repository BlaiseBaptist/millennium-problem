import MassGap.ExcursionPair

/-! # Contraction away from rough places, and healing of rough places

A criterion in the spirit of Dobrushin and Pechersky (1983), for blocks. `h y` is the roughness near the cell `y`.

* `PairContracts`: two boundary conditions that are not rough (`h ≤ K`) can be coupled with few differences;
* `Heals`: after resampling a block, roughness is on average at most `C + ∑ c j * h j` with `∑ c j ≤ c₀`.

`step`: one averaged update turns a bound
`∑ a z * dis z + ∑ b y * (h y U + h y V) * (S y) ^ α` for the change of a function into one of the same form. Here `S y` is
the sum of the differences with a weight that falls off with the distance from `y`. **The small power `α` is the
point:** one update can multiply the number of differences near a rough place by the volume of a block, but it raises
`(S y) ^ α` only a little, so `c₀ < 1` is enough. The published criterion asks for a much smaller `c₀`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]

/-- **Hypothesis 1.** For two boundary conditions with roughness at most `K` near the block, the two heat baths can be
coupled so that the cell `z` differs with probability at most `∑ k y z` over the cells `y` that differ. For each cell
the influences received, summed over the blocks that contain it, are below the number of those blocks by `δ`. -/
def PairContracts (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ J : ι → Finset Q) (h : Q → (T → X) → ℝ)
    (K δ : ℝ) : Prop :=
  ∃ k : ι → Q → Q → ℝ, (∀ i y z, 0 ≤ k i y z) ∧
    (∀ i U V, 0 < w U → 0 < w V → (∀ j ∈ J i, h j U ≤ K ∧ h j V ≤ K) →
      ∃ γ, Coupling μ cell w (Λ i) U V γ ∧
        ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) ∧
    ∀ z, (∑ i with z ∈ Λ i, ∑ y, k i y z) + δ ≤ #{i | z ∈ Λ i}

/-- **Hypothesis 2.** The roughness at `y` after an update, averaged over the blocks `touch y` that can change it, is at
most `C + ∑ c y j * h j`, with `∑ c y j ≤ c₀`. Only cells `j` with `reach y j` count. -/
def Heals (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q) (touch : Q → Finset ι)
    (reach : Q → Q → Prop) (h : Q → (T → X) → ℝ) (C c₀ : ℝ) : Prop :=
  ∃ c : Q → Q → ℝ, (∀ y j, 0 ≤ c y j) ∧ (∀ y j, c y j ≠ 0 → reach y j) ∧ (∀ y, ∑ j, c y j ≤ c₀) ∧
    ∀ y U, 0 < w U → ∑ i ∈ touch y, heatR μ cell w (Λ i) (h y) U ≤ #(touch y) * (C + ∑ j, c y j * h j U)

/-- A weight between cells that falls off slowly, and the counts that enter the constants. -/
structure Geo (Λ Λ' J : ι → Finset Q) (touch : Q → Finset ι) (reach : Q → Q → Prop) where
  G : Q → Q → ℝ
  α : ℝ
  q : ℝ
  W : ℝ
  m : ℝ
  B : ℝ
  A : ℝ
  M : ℝ
  G_pos : ∀ x y, 0 < G x y
  α_pos : 0 < α
  α_le : α ≤ 1
  one_le_q : 1 ≤ q
  m_nonneg : 0 ≤ m
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  near : ∀ i, ∀ x ∈ Λ' i, ∀ z ∈ Λ i, ∀ y, G z y ≤ q * G x y
  seen : ∀ i, ∀ x ∈ Λ' i, ∀ j ∈ J i, 1 ≤ q * G x j
  far : ∀ y j, reach y j → ∀ x, G x y ≤ q * G x j
  sum : ∀ y, ∑ x, G x y ^ α ≤ W
  card_block : ∀ i, (#(Λ i) : ℝ) ≤ m
  card_meet : ∀ x, (#{i | x ∈ Λ' i} : ℝ) ≤ B
  card_seen : ∀ z, ∑ i with z ∈ Λ i, (#(J i) : ℝ) ≤ A
  card_touch : ∀ y, (#(touch y) : ℝ) ≤ M

namespace Geo
variable {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} (e : Geo Λ Λ' J touch reach)

/-- Growth of `S` in one sweep. -/
def L : ℝ := e.m * e.q * e.B

theorem q_nonneg : 0 ≤ e.q := zero_le_one.trans e.one_le_q
theorem L_nonneg : 0 ≤ e.L := mul_nonneg (mul_nonneg e.m_nonneg e.q_nonneg) e.B_nonneg

/-- The differences seen from `y`. -/
def S (cell : T → Q) (y : Q) (U V : T → X) : ℝ := ∑ x, e.G x y * dis cell x U V

theorem S_nonneg {cell : T → Q} (y : Q) (U V : T → X) : 0 ≤ e.S cell y U V :=
  sum_nonneg fun x _ => mul_nonneg (e.G_pos x y).le dis_nonneg

/-- The bound for the change of a function. -/
def D (cell : T → Q) (h : Q → (T → X) → ℝ) (a b : Q → ℝ) (U V : T → X) : ℝ :=
  ∑ z, a z * dis cell z U V + ∑ y, b y * ((h y U + h y V) * e.S cell y U V ^ e.α)

end Geo

theorem rpow_sum_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    (∑ x ∈ s, f x) ^ α ≤ ∑ x ∈ s, f x ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow h0.ne']
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (Real.rpow_add_le_add_rpow (hf x) (sum_nonneg fun _ _ => hf _) h0.le h1).trans (by gcongr)

section Step
variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' J : ι → Finset Q}
  {touch : Q → Finset ι} {reach : Q → Q → Prop} {h : Q → (T → X) → ℝ}

/-- **One block.** -/
theorem block_le [MeasurableEq X] (e : Geo Λ Λ' J touch reach) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y)) {K : ℝ} (hK : 0 < K)
    {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : ∀ i U V, 0 < w.toFun U → 0 < w.toFun V → (∀ j ∈ J i, h j U ≤ K ∧ h j V ≤ K) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧
        ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V)
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (i : ι) :
    ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * dis cell x U V +
          e.q ^ e.α / K * ∑ j ∈ J i, (h j U + h j V) * e.S cell j U V ^ e.α) else a z * dis cell z U V) +
        ∑ y, b y * ((heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α) := by
  classical
  have hmq : 0 ≤ e.m * e.q := mul_nonneg e.m_nonneg e.q_nonneg
  have qα : 0 ≤ e.q ^ e.α / K := div_nonneg (Real.rpow_nonneg e.q_nonneg _) hK.le
  have t0 : ∀ y, 0 ≤ e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V := fun y =>
    mul_nonneg hmq (sum_nonneg fun x _ => mul_nonneg (e.G_pos x y).le dis_nonneg)
  have H0 : ∀ j, 0 ≤ h j U + h j V := fun j => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  have r1 : ∀ z, 0 ≤ ∑ x, k i x z * dis cell x U V := fun z =>
    sum_nonneg fun x _ => mul_nonneg (k0 i x z) dis_nonneg
  have r2 : 0 ≤ e.q ^ e.α / K * ∑ j ∈ J i, (h j U + h j V) * e.S cell j U V ^ e.α :=
    mul_nonneg qα (sum_nonneg fun j _ => mul_nonneg (H0 j) (Real.rpow_nonneg (e.S_nonneg _ _ _) _))
  by_cases same : ∀ d, cell d ∈ Λ' i → cell d ∉ Λ i → U d = V d
  · -- the boundaries agree near the block
    obtain ⟨γ, c, hγ⟩ := (s i).coupling_diag hU hV w.meas (hZ i U hU) (hZ i V hV) same
    haveI := c.prob
    refine c.sub_le hf ha hb rough osc ?_ fun z hz => ?_
    · filter_upwards [hγ, c.left_out, c.right_out] with q h1 h2 h3 y
      refine Real.rpow_le_rpow (e.S_nonneg _ _ _) ?_ e.α_pos.le
      refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (e.G_pos x y).le)
        (le_add_of_nonneg_right (t0 y))
      by_cases hx : x ∈ Λ i
      · rw [dis_eq_zero (cell := cell) fun d hd => h1 d (hd ▸ hx)]; exact dis_nonneg
      · exact (dis_congr (cell := cell) (fun d hd => h2 d (hd ▸ hx)) fun d hd => h3 d (hd ▸ hx)).le
    · have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
        filter_upwards [hγ] with q h1
        exact dis_eq_zero (cell := cell) fun d hd => h1 d (hd ▸ hz)
      rw [integral_congr_ae this]
      simpa using add_nonneg (r1 z) r2
  · push Not at same
    obtain ⟨d, hd, -, hne⟩ := same
    have grow : ∀ γ, Coupling μ cell w.toFun (Λ i) U V γ → ∀ᵐ q ∂γ, ∀ y, e.S cell y q.1 q.2 ^ e.α ≤
        (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α := fun γ c => by
      filter_upwards [c.left_out, c.right_out] with q h2 h3 y
      refine Real.rpow_le_rpow (e.S_nonneg _ _ _) ?_ e.α_pos.le
      have a1 : e.S cell y q.1 q.2 ≤ ∑ x, (e.G x y * dis cell x U V + if x ∈ Λ i then e.G x y else 0) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ Λ i
        · rw [if_pos hx]
          have := mul_le_mul_of_nonneg_left (dis_le_one (cell := cell) (z := x) (U := q.1) (V := q.2)) (e.G_pos x y).le
          have := mul_nonneg (e.G_pos x y).le (dis_nonneg (cell := cell) (z := x) (U := U) (V := V))
          linarith
        · rw [if_neg hx, add_zero, dis_congr (cell := cell) (fun d hd => h2 d (hd ▸ hx)) fun d hd => h3 d (hd ▸ hx)]
      refine a1.trans ?_
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
      refine add_le_add le_rfl ?_
      calc ∑ x ∈ Λ i, e.G x y ≤ ∑ _x ∈ Λ i, e.q * e.G (cell d) y := sum_le_sum fun x hx => e.near i _ hd x hx y
        _ = #(Λ i) * (e.q * e.G (cell d) y) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ e.m * (e.q * (e.G (cell d) y * dis cell (cell d) U V)) := by
          rw [dis_eq_one hne, mul_one]
          exact mul_le_mul_of_nonneg_right (e.card_block i) (mul_nonneg e.q_nonneg (e.G_pos _ _).le)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun x => e.G x y * dis cell x U V)
            (fun x _ => mul_nonneg (e.G_pos x y).le dis_nonneg) hd) hmq
    by_cases good : ∀ j ∈ J i, h j U ≤ K ∧ h j V ≤ K
    · obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV good
      exact c.sub_le hf ha hb rough osc (grow γ c) fun z hz => (hγ z hz).trans (le_add_of_nonneg_right r2)
    · -- a rough place near the block
      obtain ⟨γ, c⟩ := (s i).coupling_indep hU hV w.meas (hZ i U hU) (hZ i V hV)
      haveI := c.prob
      refine c.sub_le hf ha hb rough osc (grow γ c) fun z _ => ?_
      have one : ∫ q, dis cell z q.1 q.2 ∂γ ≤ 1 := by
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => dis_nonneg) (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun _ => dis_le_one)).trans (by simp)
      push Not at good
      obtain ⟨j, hj, bad⟩ := good
      have big : K ≤ h j U + h j V := by
        by_cases h1 : h j U ≤ K
        · linarith [bad h1, (rough j).nonneg U]
        · linarith [(rough j).nonneg V]
      have S1 : 1 ≤ e.q * e.S cell j U V := (e.seen i _ hd j hj).trans (mul_le_mul_of_nonneg_left (by
        have := single_le_sum (f := fun x => e.G x j * dis cell x U V)
          (fun x _ => mul_nonneg (e.G_pos x j).le dis_nonneg) (mem_univ (cell d))
        simp only [dis_eq_one hne, mul_one] at this
        exact this) e.q_nonneg)
      have S2 : 1 ≤ e.q ^ e.α * e.S cell j U V ^ e.α := by
        rw [← Real.mul_rpow e.q_nonneg (e.S_nonneg _ _ _)]
        exact Real.one_le_rpow S1 e.α_pos.le
      have S3 : 1 ≤ e.q ^ e.α / K * ((h j U + h j V) * e.S cell j U V ^ e.α) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hK, one_mul]
        calc K ≤ (h j U + h j V) * 1 := by rw [mul_one]; exact big
          _ ≤ (h j U + h j V) * (e.q ^ e.α * e.S cell j U V ^ e.α) := mul_le_mul_of_nonneg_left S2 (H0 j)
          _ = _ := by ring
      refine one.trans (S3.trans ((mul_le_mul_of_nonneg_left ?_ qα).trans (le_add_of_nonneg_left (r1 z))))
      exact single_le_sum (f := fun j => (h j U + h j V) * e.S cell j U V ^ e.α)
        (fun j _ => mul_nonneg (H0 j) (Real.rpow_nonneg (e.S_nonneg _ _ _) _)) hj

/-- Growth of `(S y) ^ α` over all blocks, for the blocks that leave the roughness at `y` alone. -/
theorem grow_sum (e : Geo Λ Λ' J touch reach) (y : Q) {U V : T → X} (hS : 0 < e.S cell y U V) (A : Finset ι) :
    ∑ i ∈ A, (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α ≤
      e.S cell y U V ^ e.α * (#A + e.α * e.L) := by
  set S := e.S cell y U V with hSdef
  let t : ι → ℝ := fun i => e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V
  have hmq : 0 ≤ e.m * e.q := mul_nonneg e.m_nonneg e.q_nonneg
  have t0 : ∀ i, 0 ≤ t i := fun i => mul_nonneg hmq (sum_nonneg fun x _ => mul_nonneg (e.G_pos x y).le dis_nonneg)
  have ht : ∑ i, t i ≤ e.L * S := by
    have e1 : ∑ i, ∑ x ∈ Λ' i, e.G x y * dis cell x U V =
        ∑ x, (#{i | x ∈ Λ' i} : ℝ) * (e.G x y * dis cell x U V) := by
      have : ∀ i, ∑ x ∈ Λ' i, e.G x y * dis cell x U V =
          ∑ x, if x ∈ Λ' i then e.G x y * dis cell x U V else 0 := fun i => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp_rw [this]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    show ∑ i, e.m * e.q * _ ≤ _
    rw [← mul_sum, e1, Geo.L, mul_assoc (e.m * e.q)]
    refine mul_le_mul_of_nonneg_left ?_ hmq
    rw [hSdef, Geo.S, mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (e.card_meet x) (mul_nonneg (e.G_pos x y).le dis_nonneg)
  have one : ∀ i, (S + t i) ^ e.α ≤ S ^ e.α * (1 + e.α * (t i / S)) := fun i => by
    have : S + t i = S * (1 + t i / S) := by field_simp
    rw [this, Real.mul_rpow hS.le (by have := t0 i; positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self
      (by have := div_nonneg (t0 i) hS.le; linarith) e.α_pos.le e.α_le) (Real.rpow_nonneg hS.le _)
  refine (sum_le_sum fun i _ => one i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← sum_div]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ e.α_pos.le))
    (Real.rpow_nonneg hS.le _)
  rw [div_le_iff₀ hS]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => t0 i).trans ht

/-- The factor lost when a block that touches `y` is resampled. -/
def Geo.loss (e : Geo Λ Λ' J touch reach) : ℝ := ((1 + e.L) * e.q) ^ e.α

theorem grow_one (e : Geo Λ Λ' J touch reach) (y : Q) (U V : T → X) (i : ι) :
    (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α ≤
      (1 + e.L) ^ e.α * e.S cell y U V ^ e.α := by
  classical
  have hmq : 0 ≤ e.m * e.q := mul_nonneg e.m_nonneg e.q_nonneg
  have hS := e.S_nonneg (cell := cell) y U V
  rw [← Real.mul_rpow (by linarith [e.L_nonneg]) hS]
  refine Real.rpow_le_rpow (add_nonneg hS (mul_nonneg hmq (sum_nonneg fun x _ =>
    mul_nonneg (e.G_pos x y).le dis_nonneg))) ?_ e.α_pos.le
  rw [add_mul, one_mul, Geo.L, mul_assoc _ e.B]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hmq)
  rw [Geo.S, mul_sum, ← univ_inter (Λ' i), ← filter_mem_eq_inter, sum_filter]
  refine sum_le_sum fun x _ => ?_
  have g0 : 0 ≤ e.G x y * dis cell x U V := mul_nonneg (e.G_pos x y).le dis_nonneg
  split_ifs with hx
  · refine le_mul_of_one_le_left g0 (le_trans ?_ (e.card_meet x))
    exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  · exact mul_nonneg e.B_nonneg g0

end Step

end YangMills.LocalBox
