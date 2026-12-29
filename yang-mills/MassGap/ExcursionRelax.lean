import MassGap.ExcursionCore
import MassGap.RefereeBox

/-! # The two hypotheses give relaxation in mean square

`relaxes_of_excursion`: `PairContracts` and `Heals`, with `K` large compared with `C`, give `Relaxes`, at the rate
`min δ σ / 2` per sweep. The conditions `hl1` and `hl2` say how large `K` must be. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]

theorem sum_mem_ite {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset κ) (f : κ → ℝ) :
    ∑ x ∈ s, f x = ∑ x, if x ∈ s then f x else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

section Next
variable {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop}

/-- The new coefficients of the differences, times the number of blocks. -/
def Geo.nextA (e : Geo Λ Λ' J touch reach) (k : ι → Q → Q → ℝ) (C : ℝ) (a b : Q → ℝ) (x : Q) : ℝ :=
  (Fintype.card ι - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z +
    ∑ y, b y * (e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α)

/-- The new coefficients of the roughness, times the number of blocks. -/
def Geo.nextB (e : Geo Λ Λ' J touch reach) (c : Q → Q → ℝ) (K : ℝ) (a b : Q → ℝ) (j : Q) : ℝ :=
  (Fintype.card ι - #(touch j) + e.α * e.L) * b j + ∑ y, b y * (e.loss * #(touch y) * c y j) +
    ∑ i, ∑ z ∈ Λ i, a z * (e.q ^ e.α / K * if j ∈ J i then 1 else 0)

variable (e : Geo Λ Λ' J touch reach) {k : ι → Q → Q → ℝ} {c : Q → Q → ℝ} {C K : ℝ} {a b : Q → ℝ}

theorem Geo.loss_nonneg : 0 ≤ e.loss := by
  have := e.L_nonneg; have := e.q_nonneg; unfold Geo.loss; positivity

theorem Geo.nextA_nonneg (k0 : ∀ i y z, 0 ≤ k i y z) (hC : 0 ≤ C) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y) (x : Q) :
    0 ≤ e.nextA k C a b x := by
  have h1 : (#{i | x ∈ Λ i} : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  have := e.loss_nonneg
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (ha x)) (sum_nonneg fun i _ => sum_nonneg fun z _ =>
    mul_nonneg (ha z) (k0 _ _ _))) (sum_nonneg fun y _ => mul_nonneg (hb y)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (e.G_pos _ _).le _)))

theorem Geo.nextB_nonneg (c0 : ∀ y j, 0 ≤ c y j) (hK : 0 < K) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y) (j : Q) :
    0 ≤ e.nextB c K a b j := by
  have h1 : (#(touch j) : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  have := e.loss_nonneg
  have h2 := mul_nonneg e.α_pos.le e.L_nonneg
  have h3 := div_nonneg (Real.rpow_nonneg e.q_nonneg e.α) hK.le
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (hb j)) (sum_nonneg fun y _ => mul_nonneg (hb y)
    (mul_nonneg (by positivity) (c0 _ _)))) (sum_nonneg fun i _ => sum_nonneg fun z _ => mul_nonneg (ha z)
      (mul_nonneg h3 (by split_ifs <;> norm_num)))

theorem Geo.sum_nextA {δ : ℝ} (hC : 0 ≤ C) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (k2 : ∀ z, (∑ i with z ∈ Λ i, ∑ y, k i y z) + δ ≤ #{i | z ∈ Λ i}) :
    ∑ x, e.nextA k C a b x ≤ (Fintype.card ι - δ) * ∑ z, a z + e.loss * (2 * C) * e.M * e.W * ∑ y, b y := by
  unfold Geo.nextA
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∑ x, ∑ i, ∑ z ∈ Λ i, a z * k i x z = ∑ z, a z * ∑ i with z ∈ Λ i, ∑ y, k i y z := by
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
  have h2 : ∑ x, ∑ y, b y * (e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α) ≤
      e.loss * (2 * C) * e.M * e.W * ∑ y, b y := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum, ← mul_sum, mul_comm (b y)]
    refine mul_le_mul_of_nonneg_right ?_ (hb y)
    have hX : 0 ≤ e.loss * (2 * C) := mul_nonneg e.loss_nonneg (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (e.card_touch y) hX) (e.sum y)
      (sum_nonneg fun x _ => Real.rpow_nonneg (e.G_pos _ _).le _)
      (mul_nonneg hX ((Nat.cast_nonneg _).trans (e.card_touch y)))
  rw [h1, ← sum_add_distrib]
  refine add_le_add ?_ h2
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have := mul_le_mul_of_nonneg_left (k2 z) (ha z)
  nlinarith

theorem Geo.sum_nextB {c₀ σ : ℝ} (hK : 0 < K) (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (c2 : ∀ y, ∑ j, c y j ≤ c₀) (hσ : ∀ y, σ ≤ #(touch y) * (1 - e.loss * c₀) - e.α * e.L) :
    ∑ j, e.nextB c K a b j ≤ (Fintype.card ι - σ) * ∑ y, b y + e.q ^ e.α / K * e.A * ∑ z, a z := by
  unfold Geo.nextB
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∑ j, ∑ y, b y * (e.loss * #(touch y) * c y j) ≤ ∑ y, b y * (e.loss * #(touch y) * c₀) := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (c2 y)
      (mul_nonneg e.loss_nonneg (Nat.cast_nonneg _))) (hb y)
  have h2 : ∑ j, ∑ i, ∑ z ∈ Λ i, a z * (e.q ^ e.α / K * if j ∈ J i then 1 else 0) ≤
      e.q ^ e.α / K * e.A * ∑ z, a z := by
    have h3 := div_nonneg (Real.rpow_nonneg e.q_nonneg e.α) hK.le
    have : ∑ j, ∑ i, ∑ z ∈ Λ i, a z * (e.q ^ e.α / K * if j ∈ J i then 1 else 0) =
        ∑ z, a z * (e.q ^ e.α / K * ∑ i with z ∈ Λ i, (#(J i) : ℝ)) := by
      rw [sum_comm]
      simp_rw [sum_mem_ite (Λ _)]
      refine (sum_congr rfl fun i _ => sum_comm).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [← mul_sum, ← mul_sum]; congr 2; simp
      · simp
    rw [this, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_comm (a z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e.card_seen z) h3) (ha z)
  have h4 : ∑ j, (Fintype.card ι - #(touch j) + e.α * e.L) * b j + ∑ y, b y * (e.loss * #(touch y) * c₀) ≤
      (Fintype.card ι - σ) * ∑ y, b y := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (hσ y) (hb y)
    nlinarith
  linarith

end Next

section Step
variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' J : ι → Finset Q}
  {touch : Q → Finset ι} {reach : Q → Q → Prop} {h : Q → (T → X) → ℝ}

theorem dis_rpow {z : Q} {U V : T → X} {α : ℝ} (h0 : 0 < α) : dis cell z U V ^ α = dis cell z U V := by
  unfold dis; split_ifs
  · exact Real.one_rpow _
  · exact Real.zero_rpow h0.ne'

theorem Geo.S_pos (e : Geo Λ Λ' J touch reach) {U V : T → X} (hne : U ≠ V) (y : Q) : 0 < e.S cell y U V := by
  obtain ⟨d, hd⟩ := Function.ne_iff.1 hne
  refine lt_of_lt_of_le (e.G_pos (cell d) y) ?_
  have := single_le_sum (f := fun x => e.G x y * dis cell x U V)
    (fun x _ => mul_nonneg (e.G_pos x y).le dis_nonneg) (mem_univ (cell d))
  simp only [dis_eq_one hd, mul_one] at this
  exact this

/-- **One sweep, summed over the blocks.** -/
theorem step [MeasurableEq X] (e : Geo Λ Λ' J touch reach) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (rough : ∀ y, Rough (h y)) {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : ∀ i U V, 0 < w.toFun U → 0 < w.toFun V → (∀ j ∈ J i, h j U ≤ K ∧ h j V ≤ K) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧
        ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V)
    {c : Q → Q → ℝ} (c0 : ∀ y j, 0 ≤ c y j) (c1 : ∀ y j, c y j ≠ 0 → reach y j)
    (c3 : ∀ y U, 0 < w.toFun U → ∑ i ∈ touch y, heatR μ cell w.toFun (Λ i) (h y) U ≤
      #(touch y) * (C + ∑ j, c y j * h j U))
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a b : Q → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ y, 0 ≤ b y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ e.D cell h a b U V)
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (hne : U ≠ V) :
    ∑ i, ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      e.D cell h (e.nextA k C a b) (e.nextB c K a b) U V := by
  classical
  refine (sum_le_sum fun i _ => block_le e s hZ rough hK k0 k1 hf ha hb osc hU hV i).trans ?_
  rw [sum_add_distrib]
  set d : Q → ℝ := fun x => dis cell x U V with hd
  set H : Q → ℝ := fun j => h j U + h j V with hH
  set p : Q → ℝ := fun j => e.S cell j U V ^ e.α with hp
  set r : ℝ := e.q ^ e.α / K with hr
  have H0 : ∀ j, 0 ≤ H j := fun j => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  have p0 : ∀ j, 0 ≤ p j := fun j => Real.rpow_nonneg (e.S_nonneg _ _ _) _
  -- the differences
  have partA : ∑ i, ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * d x + r * ∑ j ∈ J i, H j * p j) else a z * d z) =
      ∑ x, ((Fintype.card ι - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z) * d x +
        ∑ j, (∑ i, ∑ z ∈ Λ i, a z * (r * if j ∈ J i then 1 else 0)) * (H j * p j) := by
    have e1 : ∀ i, ∑ z, (if z ∈ Λ i then a z * (∑ x, k i x z * d x + r * ∑ j ∈ J i, H j * p j) else a z * d z) =
        ∑ z, (if z ∈ Λ i then 0 else a z * d z) + ∑ x, (∑ z ∈ Λ i, a z * k i x z) * d x +
          ∑ j, (∑ z ∈ Λ i, a z * (r * if j ∈ J i then 1 else 0)) * (H j * p j) := fun i => by
      have e2 : ∑ x, (∑ z ∈ Λ i, a z * k i x z) * d x = ∑ z ∈ Λ i, a z * ∑ x, k i x z * d x := by
        simp_rw [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have e3 : ∑ j, (∑ z ∈ Λ i, a z * (r * if j ∈ J i then 1 else 0)) * (H j * p j) =
          ∑ z ∈ Λ i, a z * (r * ∑ j ∈ J i, H j * p j) := by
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
  -- the roughness at one place
  have partB : ∀ y, ∑ i, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
      (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α ≤
        (Fintype.card ι - #(touch y) + e.α * e.L) * (H y * p y) +
          (∑ x, e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α * d x +
            ∑ j, e.loss * #(touch y) * c y j * (H j * p j)) := fun y => by
    have hS := e.S_pos (cell := cell) hne y
    have cp : ∀ i, ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ := fun i =>
      (s i).coupling_indep hU hV w.meas (hZ i U hU) (hZ i V hV)
    rw [← sum_add_sum_compl (touch y), add_comm]
    refine add_le_add ?_ ?_
    · -- blocks that leave it alone
      have e1 : ∀ i ∈ (touch y)ᶜ, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α = H y *
            (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α := fun i hi => by
        obtain ⟨γ, c⟩ := cp i
        rw [c.heatR_fix_left (rough y) (blind y i (mem_compl.1 hi)),
          c.heatR_fix_right (rough y) (blind y i (mem_compl.1 hi))]
      rw [sum_congr rfl e1, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left (grow_sum e y hS _) (H0 y)).trans (le_of_eq ?_)
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
      ring
    · -- blocks that resample it
      have L0 := e.L_nonneg
      have hl : (1 + e.L) ^ e.α * e.q ^ e.α = e.loss := by
        rw [← Real.mul_rpow (by linarith) e.q_nonneg]; rfl
      have l0 : 0 ≤ (1 + e.L) ^ e.α := Real.rpow_nonneg (by linarith) _
      have q1 : 1 ≤ e.q ^ e.α := Real.one_le_rpow e.one_le_q e.α_pos.le
      have M0 : (0 : ℝ) ≤ #(touch y) := Nat.cast_nonneg _
      have e1 : ∑ i ∈ touch y, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
          (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α ≤
            (#(touch y) * (2 * C + ∑ j, c y j * H j)) * ((1 + e.L) ^ e.α * p y) := by
        calc _ ≤ ∑ i ∈ touch y, (heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
              ((1 + e.L) ^ e.α * p y) := sum_le_sum fun i _ => by
                obtain ⟨γ, c⟩ := cp i
                exact mul_le_mul_of_nonneg_left (grow_one e y U V i)
                  (add_nonneg (c.heatR_nonneg_left (rough y)) (c.heatR_nonneg_right (rough y)))
          _ ≤ _ := by
                rw [← sum_mul, sum_add_distrib]
                refine mul_le_mul_of_nonneg_right ((add_le_add (c3 y U hU) (c3 y V hV)).trans (le_of_eq ?_))
                  (mul_nonneg l0 (p0 y))
                simp_rw [hH, mul_add, sum_add_distrib]; ring
      refine e1.trans ?_
      have f1 : p y ≤ ∑ x, e.G x y ^ e.α * d x := by
        refine (rpow_sum_le _ _ (fun x => mul_nonneg (e.G_pos x y).le dis_nonneg) e.α_pos e.α_le).trans
          (le_of_eq (sum_congr rfl fun x _ => ?_))
        rw [Real.mul_rpow (e.G_pos x y).le dis_nonneg, dis_rpow e.α_pos]
      have f2 : ∀ j, c y j * p y ≤ c y j * (e.q ^ e.α * p j) := fun j => by
        by_cases hj : c y j = 0
        · rw [hj, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (c0 y j)
          rw [hp, ← Real.mul_rpow e.q_nonneg (e.S_nonneg _ _ _)]
          refine Real.rpow_le_rpow (e.S_nonneg _ _ _) ?_ e.α_pos.le
          rw [Geo.S, Geo.S, mul_sum]
          exact sum_le_sum fun x _ => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (e.far y j (c1 y j hj) x) dis_nonneg
      have g1 : #(touch y) * (2 * C) * ((1 + e.L) ^ e.α * p y) ≤
          ∑ x, e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α * d x := by
        calc _ ≤ #(touch y) * (2 * C) * (e.loss * ∑ x, e.G x y ^ e.α * d x) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul ?_ f1 (p0 y) e.loss_nonneg
              rw [← hl]; exact le_mul_of_one_le_right l0 q1
          _ = _ := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
      have g2 : #(touch y) * (∑ j, c y j * H j) * ((1 + e.L) ^ e.α * p y) ≤
          ∑ j, e.loss * #(touch y) * c y j * (H j * p j) := by
        rw [mul_sum, sum_mul]
        refine sum_le_sum fun j _ => ?_
        calc _ = #(touch y) * (1 + e.L) ^ e.α * H j * (c y j * p y) := by ring
          _ ≤ #(touch y) * (1 + e.L) ^ e.α * H j * (c y j * (e.q ^ e.α * p j)) :=
              mul_le_mul_of_nonneg_left (f2 j) (mul_nonneg (mul_nonneg M0 l0) (H0 j))
          _ = _ := by rw [← hl]; ring
      calc _ = #(touch y) * (2 * C) * ((1 + e.L) ^ e.α * p y) +
            #(touch y) * (∑ j, c y j * H j) * ((1 + e.L) ^ e.α * p y) := by ring
        _ ≤ _ := add_le_add g1 g2
  have partB' : ∑ i, ∑ y, b y * ((heatR μ cell w.toFun (Λ i) (h y) U + heatR μ cell w.toFun (Λ i) (h y) V) *
      (e.S cell y U V + e.m * e.q * ∑ x ∈ Λ' i, e.G x y * dis cell x U V) ^ e.α) ≤
        ∑ j, (Fintype.card ι - #(touch j) + e.α * e.L) * b j * (H j * p j) +
          (∑ x, (∑ y, b y * (e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α)) * d x +
            ∑ j, (∑ y, b y * (e.loss * #(touch y) * c y j)) * (H j * p j)) := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => (mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (partB y) (hb y))).trans (le_of_eq ?_)
    have b2 : ∀ y, b y * ((Fintype.card ι - #(touch y) + e.α * e.L) * (H y * p y) +
        (∑ x, e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α * d x + ∑ j, e.loss * #(touch y) * c y j * (H j * p j))) =
        (Fintype.card ι - #(touch y) + e.α * e.L) * b y * (H y * p y) +
          (∑ x, b y * (e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α) * d x +
            ∑ j, b y * (e.loss * #(touch y) * c y j) * (H j * p j)) := fun y => by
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
    (fun x => ∑ y, b y * (e.loss * (2 * C) * #(touch y) * e.G x y ^ e.α)) d
  have b1 := split (fun j => (Fintype.card ι - #(touch j) + e.α * e.L) * b j +
    ∑ y, b y * (e.loss * #(touch y) * c y j))
    (fun j => ∑ i, ∑ z ∈ Λ i, a z * (r * if j ∈ J i then 1 else 0)) (fun j => H j * p j)
  have b2 := split (fun j => (Fintype.card ι - #(touch j) + e.α * e.L) * b j)
    (fun j => ∑ y, b y * (e.loss * #(touch y) * c y j)) (fun j => H j * p j)
  refine Eq.trans ?_ (congrArg₂ (· + ·) a1 (b1.trans (congrArg (· + _) b2))).symm
  ring

end Step

section Relax
variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' J : ι → Finset Q}
  {touch : Q → Finset ι} {reach : Q → Q → Prop} {h : Q → (T → X) → ℝ}

/-- If the iterates become constant on the support, they relax in mean square. The proof is that of `relax`. -/
theorem relaxes_of_osc [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ}
    (it : ∀ f : Obs w, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (U V : T → X), 0 < w.toFun U → 0 < w.toFun V →
      ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
        C * Real.exp (-(δ / Fintype.card ι)) ^ m) : Relaxes w s δ := by
  intro f
  obtain ⟨C, hC, it⟩ := it f
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fix1 : avg (fun i => (s i).map w) (Obs.one w) = Obs.one w := by
    rw [avg_apply]; simp only [bath_one s hsub, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have fixp : ∀ m : ℕ, (avg (fun i => (s i).map w) ^ m) (Obs.one w) = Obs.one w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, fix1, ih]
  have inv : ∀ m : ℕ, ⟪Obs.one w, (avg (fun i => (s i).map w) ^ m) f⟫_ℂ = ⟪Obs.one w, f⟫_ℂ :=
    fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ← loc.avg_sym, fix1, ih]
  refine ⟨C, fun m => ?_⟩
  set g : Obs w := (avg (fun i => (s i).map w) ^ m) f with hg
  have e : (avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w) =
      g - ⟪Obs.one w, g⟫_ℂ • Obs.one w := by rw [map_sub, map_smul, fixp, inv]
  rw [e]
  refine Obs.norm_le_of_support w (mul_nonneg hC (pow_nonneg (Real.exp_pos _).le _)) fun U hU => ?_
  have e2 : (g - ⟪Obs.one w, g⟫_ℂ • Obs.one w : Obs w) U = w.mean fun V => g U - g V := by
    have h1 : (w.mean fun V => g U - g V) = g U - w.mean g := by
      have h2 := w.mean_add (F := fun _ => g U) (G := fun V => (-1 : ℂ) * g V)
        (⟨measurable_const, ‖g U‖, fun _ => le_rfl⟩) ((bounded T X).smul_mem (-1 : ℂ) g.2)
      rw [w.mean_const, w.mean_smul] at h2
      rw [sub_eq_add_neg, ← neg_one_mul, ← h2]
      congr 1; funext V; ring
    rw [h1, Obs.one_inner]
    show g U - w.mean g * 1 = _
    rw [mul_one]
  rw [e2]
  exact w.norm_mean_le fun V hV => it m U V hU hV

theorem avg_eq (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (g : Obs w) {W : T → X} (hW : 0 < w.toFun W) :
    avg (fun i => (s i).map w) g W =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, heat μ cell w.toFun (Λ i) g.1 W := by
  rw [avg_apply]
  have : ∀ t : Finset ι, (∑ i ∈ t, (s i).map w g : Obs w) W =
      ∑ i ∈ t, heat μ cell w.toFun (Λ i) g.1 W := fun t => by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert i t hi ih =>
      rw [sum_insert hi, sum_insert hi, ← ih, (s i).heat_eq g.1 hW]; rfl
  rw [← this]; rfl

/-- **Contraction away from rough places and healing give relaxation.** `lam` weighs roughness against differences.
The conditions `hl1` and `hl2` can be met when `K` is large compared with `C`. -/
theorem relaxes_of_excursion [MeasurableEq X] [Nonempty ι] (e : Geo Λ Λ' J touch reach) (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    (rough : ∀ y, Rough (h y)) {K C δ σ c₀ lam : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hlam : 0 < lam)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (h1 : PairContracts μ cell w.toFun Λ J h K δ) (h2 : Heals μ cell w.toFun Λ touch reach h C c₀)
    (hσ : ∀ y, σ ≤ #(touch y) * (1 - e.loss * c₀) - e.α * e.L)
    (hl1 : lam * (e.q ^ e.α / K * e.A) ≤ δ / 2) (hl2 : e.loss * (2 * C) * e.M * e.W ≤ lam * (σ / 2)) :
    Relaxes w s (min δ σ / 2) := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := h1
  obtain ⟨c, c0, c1, c2, c3⟩ := h2
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set ε : ℝ := min δ σ / 2 with hε
  refine relaxes_of_osc hsub s fun f => ?_
  -- iterate `step`
  have key : ∃ F : ℝ, 0 ≤ F ∧ ∀ m : ℕ, ∃ a b : Q → ℝ, (∀ z, 0 ≤ a z) ∧ (∀ y, 0 ≤ b y) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤ e.D cell h a b U V) ∧
      ∑ z, a z + lam * ∑ y, b y ≤ F * Real.exp (-(ε / n)) ^ m := by
    obtain ⟨-, F, hF⟩ := f.2
    refine ⟨∑ _z : Q, 2 * |F|, sum_nonneg fun _ _ => by positivity, fun m => ?_⟩
    induction m with
    | zero =>
      refine ⟨fun _ => 2 * |F|, fun _ => 0, fun _ => by positivity, fun _ => le_rfl, fun U V _ _ => ?_, by simp⟩
      unfold Geo.D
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
      refine ⟨fun x => n⁻¹ * e.nextA k C a b x, fun j => n⁻¹ * e.nextB c K a b j,
        fun x => mul_nonneg (inv_nonneg.2 hn.le) (e.nextA_nonneg k0 hC a0 b0 x),
        fun j => mul_nonneg (inv_nonneg.2 hn.le) (e.nextB_nonneg c0 hK a0 b0 j), fun U V hU hV => ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, ← hg]
        have eD : e.D cell h (fun x => n⁻¹ * e.nextA k C a b x) (fun j => n⁻¹ * e.nextB c K a b j) U V =
            n⁻¹ * e.D cell h (e.nextA k C a b) (e.nextB c K a b) U V := by
          unfold Geo.D
          rw [mul_add, mul_sum, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => by ring
        rw [eD]
        by_cases hUV : U = V
        · rw [hUV, sub_self, norm_zero]
          refine mul_nonneg (inv_nonneg.2 hn.le) (add_nonneg (sum_nonneg fun x _ =>
            mul_nonneg (e.nextA_nonneg k0 hC a0 b0 x) dis_nonneg) (sum_nonneg fun j _ =>
              mul_nonneg (e.nextB_nonneg c0 hK a0 b0 j) (mul_nonneg (add_nonneg ((rough j).nonneg _)
                ((rough j).nonneg _)) (Real.rpow_nonneg (e.S_nonneg _ _ _) _))))
        · rw [avg_eq s g hU, avg_eq s g hV, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (step e s hZ rough hK hC blind k0 k1 c0 c1 c3 g.2 a0 b0 osc hU hV hUV)) (inv_nonneg.2 hn.le)
      · rw [← mul_sum, ← mul_sum]
        have s1 := e.sum_nextA (k := k) (δ := δ) hC a0 b0 k2
        have s2 := e.sum_nextB (c := c) (K := K) hK a0 b0 c2 hσ
        set Sa := ∑ z, a z
        set Sb := ∑ y, b y
        have Sa0 : 0 ≤ Sa := sum_nonneg fun z _ => a0 z
        have Sb0 : 0 ≤ Sb := sum_nonneg fun z _ => b0 z
        have t1 : ε ≤ δ / 2 := by rw [hε]; linarith [min_le_left δ σ]
        have t2 : ε ≤ σ / 2 := by rw [hε]; linarith [min_le_right δ σ]
        have s3 : ∑ x, e.nextA k C a b x + lam * ∑ j, e.nextB c K a b j ≤ (n - ε) * (Sa + lam * Sb) := by
          have u1 := mul_le_mul_of_nonneg_left s2 hlam.le
          have u2 := mul_le_mul_of_nonneg_right hl1 Sa0
          have u3 := mul_le_mul_of_nonneg_right hl2 Sb0
          have u4 := mul_le_mul_of_nonneg_right t1 Sa0
          have u5 := mul_le_mul_of_nonneg_right t2 (mul_nonneg hlam.le Sb0)
          nlinarith
        have E : n - ε ≤ n * Real.exp (-(ε / n)) := by
          have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(ε / n))) hn.le
          have e1 : n * (-(ε / n) + 1) = n - ε := by field_simp; ring
          linarith
        calc _ = n⁻¹ * (∑ x, e.nextA k C a b x + lam * ∑ j, e.nextB c K a b j) := by ring
          _ ≤ n⁻¹ * (n * Real.exp (-(ε / n)) * (Sa + lam * Sb)) :=
              mul_le_mul_of_nonneg_left (s3.trans (mul_le_mul_of_nonneg_right E (by positivity))) (inv_nonneg.2 hn.le)
          _ = Real.exp (-(ε / n)) * (Sa + lam * Sb) := by field_simp
          _ ≤ Real.exp (-(ε / n)) * _ := mul_le_mul_of_nonneg_left tot (Real.exp_pos _).le
          _ = _ := by ring
  obtain ⟨F, hF, key⟩ := key
  -- on a fixed torus the roughness is bounded
  choose H hH using fun y => (rough y).bdd
  set Hm : ℝ := ∑ y, |H y| with hHm
  set Sm : ℝ := ∑ y, ∑ x, e.G x y with hSm
  have Hm0 : 0 ≤ Hm := sum_nonneg fun _ _ => abs_nonneg _
  have Sm0 : 0 ≤ Sm := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (e.G_pos _ _).le
  set R : ℝ := 2 * Hm * Sm ^ e.α with hR
  have R0 : 0 ≤ R := by positivity
  refine ⟨(1 + R / lam) * F, by positivity, fun m U V hU hV => ?_⟩
  obtain ⟨a, b, a0, b0, osc, tot⟩ := key m
  have Sa0 : 0 ≤ ∑ z, a z := sum_nonneg fun z _ => a0 z
  have Sb0 : 0 ≤ ∑ z, b z := sum_nonneg fun z _ => b0 z
  have d1 : ∑ z, a z * dis cell z U V ≤ ∑ z, a z := sum_le_sum fun z _ => mul_le_of_le_one_right (a0 z) dis_le_one
  have d2 : ∑ y, b y * ((h y U + h y V) * e.S cell y U V ^ e.α) ≤ R * ∑ y, b y := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (b0 y)
    have hy : ∀ W, h y W ≤ Hm := fun W => (hH y W).trans ((le_abs_self _).trans
      (single_le_sum (f := fun y => |H y|) (fun _ _ => abs_nonneg _) (mem_univ y)))
    refine mul_le_mul (by linarith [hy U, hy V]) (Real.rpow_le_rpow (e.S_nonneg _ _ _) ?_ e.α_pos.le)
      (Real.rpow_nonneg (e.S_nonneg _ _ _) _) (by positivity)
    refine (sum_le_sum fun x _ => mul_le_of_le_one_right (e.G_pos x y).le dis_le_one).trans ?_
    exact single_le_sum (f := fun y => ∑ x, e.G x y) (fun _ _ => sum_nonneg fun _ _ => (e.G_pos _ _).le) (mem_univ y)
  have d3 : R * ∑ y, b y = R / lam * (lam * ∑ y, b y) := by field_simp
  have d4 : 0 ≤ R / lam := by positivity
  have d5 : 0 ≤ lam * ∑ y, b y := by positivity
  calc _ ≤ e.D cell h a b U V := osc U V hU hV
    _ ≤ ∑ z, a z + R / lam * (lam * ∑ y, b y) := by rw [← d3]; exact add_le_add d1 d2
    _ ≤ (1 + R / lam) * (∑ z, a z + lam * ∑ y, b y) := by nlinarith
    _ ≤ (1 + R / lam) * (F * Real.exp (-(ε / n)) ^ m) := mul_le_mul_of_nonneg_left tot (by positivity)
    _ = _ := by ring

end Relax

end YangMills.LocalBox
