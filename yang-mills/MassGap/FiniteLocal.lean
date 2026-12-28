import MassGap.Averaged

/-! # Exceptional boundary conditions, block by block

`joint_rare` asks both configurations to be good on the whole torus. A block reads its own boundary only. Here every block `i` has its own
set `G i` of good configurations, and a step of the dynamics costs the probability of one `(G i)ᶜ`, not of their union. There is no
roughness and no healing. The number of steps `k` is free.

* `ContractsAt`: the block `i` contracts between any two configurations in `G i`;
* `local_osc`: the bound for a pair of configurations;
* `block_cone`: finite speed, with the blocks counted and not the cells;
* `joint_local`: two far regions are nearly independent in total variation;
* `slabs_local`: the same on the torus of cells, with `localError`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

section Abstract
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]

/-- **Every block contracts between any two configurations that are good for this block.** -/
def ContractsAt (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (G : ι → Set (T → X)) (Λ Λ' : ι → Finset Q) (δ : ℝ) : Prop :=
  ∃ k : ι → Q → Q → ℝ, (∀ i y z, 0 ≤ k i y z) ∧
    (∀ i U V, U ∈ G i → V ∈ G i → 0 < w U → 0 < w V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) ∧
    ∀ z, ∑ i with z ∈ Λ i, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ Λ i}

variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' : ι → Finset Q} {G : ι → Set (T → X)}

/-- One update, plus a cost `2` at the blocks for which the configuration is not good, iterated. -/
def driftAt (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (G : ι → Set (T → X)) : ℕ → (T → X) → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U)

theorem rough_bad (hG : ∀ i, MeasurableSet (G i)) (i : ι) (c : ℝ) (hc : 0 ≤ c) : Rough ((G i)ᶜ.indicator fun _ : T → X => c) :=
  ⟨measurable_const.indicator (hG i).compl, Set.indicator_nonneg fun _ _ => hc, c, Set.indicator_le_self' fun _ _ => hc⟩

theorem Rough.add' {f f' : (T → X) → ℝ} (r : Rough f) (r' : Rough f') : Rough fun U => f U + f' U := by
  obtain ⟨M, hM⟩ := r.bdd
  obtain ⟨M', hM'⟩ := r'.bdd
  exact ⟨r.meas.add r'.meas, fun U => add_nonneg (r.nonneg U) (r'.nonneg U), M + M', fun U => add_le_add (hM U) (hM' U)⟩

theorem Rough.avg {f : ι → (T → X) → ℝ} (r : ∀ i, Rough (f i)) {c : ℝ} (hc : 0 ≤ c) : Rough fun U => c * ∑ i, f i U := by
  choose M hM using fun i => (r i).bdd
  exact ⟨(Finset.measurable_sum _ fun i _ => (r i).meas).const_mul _, fun U => mul_nonneg hc (sum_nonneg fun i _ => (r i).nonneg U),
    c * ∑ i, M i, fun U => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hM i U) hc⟩

theorem driftAt_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : ∀ i, MeasurableSet (G i)) (m : ℕ) : Rough (driftAt s G m) := by
  induction m with
  | zero => exact ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  | succ m ih => exact Rough.avg (fun i => (bathR_rough s i ih).add' (rough_bad hG i 2 zero_le_two)) (by positivity)

theorem meanR_smul (c : ℝ) {f : (T → X) → ℝ} (r : Rough f) : w.meanR (fun U => c * f U) = c * w.meanR f := by
  have z : Rough fun _ : T → X => (0 : ℝ) := ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  have h := w.meanR_lin r z c
  have h0 : w.meanR (fun _ => 0) = 0 := by simp [Weight.meanR, w.mean_const 0]
  simpa [h0] using h

/-- **The drift costs the largest probability of one exceptional set**, once for every step. -/
theorem meanR_driftAt [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hG : ∀ i, MeasurableSet (G i))
    {q : ℝ} (hq : ∀ i, w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) (m : ℕ) : w.meanR (driftAt s G m) ≤ 2 * m * q := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction m with
  | zero => simp [driftAt, Weight.meanR, w.mean_const 0]
  | succ m ih =>
    have R := driftAt_rough s hG m
    have r2 : ∀ i, Rough fun U => bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U := fun i =>
      (bathR_rough s i R).add' (rough_bad hG i 2 zero_le_two)
    have rs : Rough fun U => ∑ i, (bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U) := by
      simpa using Rough.avg r2 zero_le_one
    have one : ∀ i, w.meanR (fun U => bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U) ≤ 2 * m * q + 2 * q := fun i => by
      have e := w.meanR_lin (bathR_rough s i R) (rough_bad hG i 2 zero_le_two) 1
      simp only [one_mul] at e
      have e3 : w.meanR (bathR s i (driftAt s G m)) = w.meanR (driftAt s G m) := (meanR_bath s hsub i R).2
      have e4 : w.meanR ((G i)ᶜ.indicator fun _ => 2) = 2 * w.meanR ((G i)ᶜ.indicator fun _ => 1) := by
        rw [← meanR_smul 2 (rough_bad hG i 1 zero_le_one)]
        congr 1; funext U
        by_cases hU : U ∈ (G i)ᶜ <;> simp [hU]
      rw [e, e3, e4]
      linarith [hq i]
    show w.meanR (fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, (bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U)) ≤ _
    rw [meanR_smul _ rs, w.meanR_sum univ r2, inv_mul_le_iff₀ hn]
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast; ring

/-- **One block.** -/
theorem local_block [MeasurableEq X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : ∀ i U V, U ∈ G i → V ∈ G i → 0 < w.toFun U → 0 < w.toFun V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w.toFun (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V)
    {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a : Q → ℝ} (ha : ∀ z, 0 ≤ a z) {r : (T → X) → ℝ} (hr : Rough r)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ ∑ z, a z * dis cell z U V + (r U + r V))
    {U V : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (i : ι) (gU : U ∈ G i) (gV : V ∈ G i) :
    ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      ∑ z, (if z ∈ Λ i then a z * ∑ y, k i y z * dis cell y U V else a z * dis cell z U V) +
        (heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) := by
  have z0 : ∀ y : Q, Rough ((fun _ _ => 0 : Q → (T → X) → ℝ) y) := fun _ => ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  have go : ∀ γ, Coupling μ cell w.toFun (Λ i) U V γ → (∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) →
      ‖heat μ cell w.toFun (Λ i) f U - heat μ cell w.toFun (Λ i) f V‖ ≤
      ∑ z, (if z ∈ Λ i then a z * ∑ y, k i y z * dis cell y U V else a z * dis cell z U V) +
        (heatR μ cell w.toFun (Λ i) r U + heatR μ cell w.toFun (Λ i) r V) := fun γ c hγ => by
    have h := c.sub_le_rare (g := fun _ _ _ => 0) (b := fun _ => 0) (hh := fun _ _ => 0) (τ := fun _ => 0) hf ha (fun _ => le_rfl) z0 hr
      (fun U V hU hV => by simpa using osc U V hU hV) (Filter.Eventually.of_forall fun _ _ => le_rfl) hγ
    simpa using h
  by_cases same : ∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d
  · obtain ⟨γ, c, hγ⟩ := k1 i U V gU gV hU hV same
    exact go γ c hγ
  · push Not at same
    obtain ⟨γ, c, hγ⟩ := (s i).coupling_diag hU hV w.meas (hZ i U hU) (hZ i V hV) same
    refine go γ c fun z hz => ?_
    have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
      filter_upwards [hγ] with q h1
      exact dis_eq_zero (cell := cell) fun d hd => h1 d (hd ▸ hz)
    rw [integral_congr_ae this]
    simp only [integral_zero]
    exact sum_nonneg fun x _ => mul_nonneg (k0 _ _ _) dis_nonneg

/-- **The bound for a pair**, after `m` steps. It holds for all pairs. `c` is a lower bound for the number of blocks over a cell. -/
theorem local_osc [MeasurableEq X] [Nonempty ι] (hG : ∀ i, MeasurableSet (G i)) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) {δ c : ℝ} (hδ : 0 ≤ δ) (h : ContractsAt μ cell w.toFun G Λ Λ' δ)
    (cov : ∀ z, c ≤ #{i | z ∈ Λ i}) (f : Obs w) (hf : ∀ U, ‖f U‖ ≤ 1) (m : ℕ) : ∃ a : Q → ℝ, (∀ z, 0 ≤ a z) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
          ∑ z, a z * dis cell z U V + (driftAt s G m U + driftAt s G m V)) ∧
      ∑ z, a z ≤ 2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ m := by
  obtain ⟨k, k0, k1, k2⟩ := h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  induction m with
  | zero =>
    refine ⟨fun _ => 2, fun _ => by positivity, fun U V _ _ => ?_, by simp [mul_comm]⟩
    unfold driftAt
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
    have R := driftAt_rough s hG m
    let A : Q → ℝ := fun x => (n - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z
    have N : ∀ x, (#{i | x ∈ Λ i} : ℝ) ≤ n := fun x => by
      rw [hndef]; exact_mod_cast card_le_univ (univ.filter fun i => x ∈ Λ i)
    have A0 : ∀ x, 0 ≤ A x := fun x => add_nonneg (mul_nonneg (sub_nonneg.2 (N x)) (a0 x))
      (sum_nonneg fun i _ => sum_nonneg fun z _ => mul_nonneg (a0 z) (k0 i x z))
    refine ⟨fun x => n⁻¹ * A x, fun x => mul_nonneg (inv_nonneg.2 hn.le) (A0 x), fun U V hU hV => ?_, ?_⟩
    · let B : ι → ℝ := fun i => ∑ z, (if z ∈ Λ i then a z * ∑ y, k i y z * dis cell y U V else a z * dis cell z U V)
      have B0 : ∀ i, 0 ≤ B i := fun i => sum_nonneg fun z _ => by
        split_ifs
        · exact mul_nonneg (a0 z) (sum_nonneg fun y _ => mul_nonneg (k0 _ _ _) dis_nonneg)
        · exact mul_nonneg (a0 z) dis_nonneg
      have eb : ∀ i {W : T → X}, 0 < w.toFun W → heatR μ cell w.toFun (Λ i) (driftAt s G m) W = bathR s i (driftAt s G m) W :=
        fun i W hW => by unfold heatR bathR; rw [(s i).heat_eq _ hW]
      have block : ∀ i, ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤
          B i + ((bathR s i (driftAt s G m) U + (G i)ᶜ.indicator (fun _ => 2) U) +
            (bathR s i (driftAt s G m) V + (G i)ᶜ.indicator (fun _ => 2) V)) := fun i => by
        have i0 : ∀ W, 0 ≤ (G i)ᶜ.indicator (fun _ => (2 : ℝ)) W := Set.indicator_nonneg fun _ _ => zero_le_two
        have b0 := (bathR_rough s i R).nonneg
        by_cases good : U ∈ G i ∧ V ∈ G i
        · have h := local_block s hZ k0 k1 g.2 a0 R osc hU hV i good.1 good.2
          rw [eb i hU, eb i hV] at h
          linarith [i0 U, i0 V, h]
        · have t : ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤ 2 := by
            rw [(s i).heat_eq _ hU, (s i).heat_eq _ hV]
            refine (norm_sub_le _ _).trans ?_
            linarith [(s i).bath_le (μ := μ) g1 U, (s i).bath_le (μ := μ) g1 V]
          have key : 2 ≤ (G i)ᶜ.indicator (fun _ => (2 : ℝ)) U + (G i)ᶜ.indicator (fun _ => (2 : ℝ)) V := by
            by_cases u : U ∈ G i
            · have v : V ∈ (G i)ᶜ := fun v => good ⟨u, v⟩
              rw [Set.indicator_of_mem v]; linarith [i0 U]
            · rw [Set.indicator_of_mem (show U ∈ (G i)ᶜ from u)]; linarith [i0 V]
          linarith [B0 i, b0 U, b0 V]
      have sumB : ∑ i, B i = ∑ x, A x * dis cell x U V := by
        have e1 : ∀ i, B i = ∑ z, (if z ∈ Λ i then 0 else a z * dis cell z U V) + ∑ x, (∑ z ∈ Λ i, a z * k i x z) * dis cell x U V := fun i => by
          have e2 : ∑ x, (∑ z ∈ Λ i, a z * k i x z) * dis cell x U V = ∑ z ∈ Λ i, a z * ∑ x, k i x z * dis cell x U V := by
            simp_rw [sum_mul, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          rw [e2, sum_mem_ite (Λ i), ← sum_add_distrib]
          exact sum_congr rfl fun z _ => by split_ifs <;> ring
        simp_rw [e1]
        rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := univ) (f := fun i x => (∑ z ∈ Λ i, a z * k i x z) * dis cell x U V),
          ← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        have e5 : ∀ i, (if z ∈ Λ i then 0 else a z * dis cell z U V) = a z * dis cell z U V - if z ∈ Λ i then a z * dis cell z U V else 0 :=
          fun i => by split_ifs <;> simp
        simp_rw [e5]
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, ← sum_mul]
        show _ = ((n - #{i | z ∈ Λ i}) * a z + ∑ i, ∑ z' ∈ Λ i, a z' * k i z z') * dis cell z U V
        rw [hndef]; ring
      rw [pow_succ', Module.End.mul_apply, ← hg, avg_eq s g hU, avg_eq s g hV, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => block i)) (inv_nonneg.2 hn.le)).trans (le_of_eq ?_)
      rw [sum_add_distrib, sumB, sum_add_distrib, mul_add, mul_add, mul_sum]
      show _ = ∑ z, n⁻¹ * A z * dis cell z U V + (n⁻¹ * _ + n⁻¹ * _)
      congr 1
      exact sum_congr rfl fun z _ => by ring
    · have sA : ∑ x, A x ≤ (n - δ * c) * ∑ z, a z := by
        have e : ∑ x, ∑ i, ∑ z ∈ Λ i, a z * k i x z = ∑ z, a z * ∑ i with z ∈ Λ i, ∑ x, k i x z := by
          rw [sum_comm]
          have e1 : ∀ i, ∑ x, ∑ z ∈ Λ i, a z * k i x z = ∑ z, if z ∈ Λ i then a z * ∑ x, k i x z else 0 := fun i => by
            rw [sum_comm, ← sum_mem_ite (Λ i)]
            exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
          simp_rw [e1]
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← sum_filter, mul_sum]
        show ∑ x, ((n - #{i | x ∈ Λ i}) * a x + ∑ i, ∑ z ∈ Λ i, a z * k i x z) ≤ _
        rw [sum_add_distrib, e, ← sum_add_distrib, mul_sum]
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

/-- **Finite speed, counted in blocks.** As `diag_cone`, but the region that the second argument reads is recorded by the blocks that
cover it, not by its cells. So `L` counts the blocks that meet a given block, and no cells. -/
theorem block_cone [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {ψ : ι → ℝ}
    (hψ : ∀ i, 0 ≤ ψ i) {L : ℝ} (hL : 0 ≤ L) (hstep : ∀ j, ∑ i with ¬ Disjoint (Λ' j) (Λ i), ψ i ≤ L * ψ j)
    {A : Finset Q} (h1 : ∀ i, ¬ Disjoint A (Λ i) → 1 ≤ ψ i) (k : ℕ) :
    ∀ (S : Finset ι) {H : (T → X) → (T → X) → ℂ} (j : Joint H),
      (∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V) →
      (∀ U V V' : T → X, (∀ e, cell e ∈ S.biUnion Λ' → V e = V' e) → H U V = H U V') →
      ‖(w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) - w.mean fun U => H U U‖ ≤
        2 * (∑ i ∈ S, ψ i) * ((1 + L / Fintype.card ι) ^ k - 1) := by
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  induction k with
  | zero =>
    intro S H j _ _
    rw [show (w.mean fun U => ((avg fun i => (s i).map w) ^ 0) (j.obs w U) U) = w.mean fun U => H U U from rfl]
    simp
  | succ k ih =>
    intro S H j hA hY
    set n : ℝ := (Fintype.card ι : ℝ) with hndef
    set c := (1 + L / n) ^ k - 1 with hc
    have hc0 : 0 ≤ c := by
      have : (1 : ℝ) ≤ (1 + L / n) ^ k := one_le_pow₀ (by linarith [div_nonneg hL hn.le])
      linarith
    set Y := S.biUnion Λ' with hYdef
    set Φ := ∑ i ∈ S, ψ i with hΦ
    have hΦ0 : 0 ≤ Φ := sum_nonneg fun z _ => hψ z
    let t : ι → ℝ := fun i => if Disjoint Y (Λ i) then 0 else ψ i
    have ht : ∑ i, t i ≤ L * Φ := by
      calc ∑ i, t i ≤ ∑ i, ∑ z ∈ S with ¬ Disjoint (Λ' z) (Λ i), ψ i := by
            refine sum_le_sum fun i _ => ?_
            by_cases hd : Disjoint Y (Λ i)
            · simp only [t, if_pos hd]
              exact sum_nonneg fun _ _ => hψ i
            · simp only [t, if_neg hd]
              obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
              obtain ⟨b, hb, hzb⟩ := mem_biUnion.1 hz1
              exact single_le_sum (f := fun _ => ψ i) (fun _ _ => hψ i)
                (mem_filter.2 ⟨hb, not_disjoint_iff.2 ⟨z, hzb, hz2⟩⟩)
        _ = ∑ z ∈ S, ∑ i with ¬ Disjoint (Λ' z) (Λ i), ψ i := by
            simp_rw [sum_filter]; exact sum_comm
        _ ≤ ∑ z ∈ S, L * ψ z := sum_le_sum fun z _ => hstep z
        _ = _ := by rw [hΦ, mul_sum]
    let m0 := w.mean fun U => H U U
    let a : ι → ℂ := fun i => w.mean fun U => ((avg fun i => (s i).map w) ^ k) ((j.bath (μ := μ) (s i)).obs w U) U
    have term : ∀ i, ‖a i - m0‖ ≤ 2 * (Φ * c + t i * (c + 1)) := fun i => by
      by_cases hd : Disjoint Y (Λ i)
      · have e : ∀ U, (j.bath (s i)).obs w U = j.obs w U := fun U => by
          have f := loc.fix i Y (j.obs w U) (hY U) hd
          exact f
        have := ih S j hA hY
        simp only [a, e, t, if_pos hd, zero_mul, add_zero]
        exact this.trans_eq (by ring)
      · have ht' : t i = ψ i := by simp only [t, if_neg hd]
        have ht0 : 0 ≤ t i := by rw [ht']; exact hψ i
        have rA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → (s i).bath μ (H U) V = (s i).bath μ (H U') V :=
          fun U U' V h => by rw [show H U = H U' from funext fun W => hA U U' W h]
        have cover : Y ∪ Λ' i = (insert i S).biUnion Λ' := by rw [biUnion_insert, union_comm]
        have rY : ∀ U V V' : T → X, (∀ e, cell e ∈ (insert i S).biUnion Λ' → V e = V' e) →
            (s i).bath μ (H U) V = (s i).bath μ (H U) V' := fun U V V' h =>
          (loc.grow i Y (j.obs w U) (hY U) : ∀ V V' : T → X, _ → (s i).bath μ (H U) V = (s i).bath μ (H U) V') V V'
            (by rw [cover]; exact h)
        have a1 := ih (insert i S) (j.bath (s i)) rA rY
        have a2 : ∑ z ∈ insert i S, ψ z ≤ Φ + t i := by
          rw [ht', hΦ]
          by_cases hi : i ∈ S
          · rw [insert_eq_of_mem hi]; linarith [hψ i]
          · rw [sum_insert hi]; linarith
        have a4 : ‖(w.mean fun U => (s i).bath μ (H U) U) - m0‖ ≤ 2 * t i := by
          by_cases hd' : Disjoint A (Λ i)
          · rw [j.diag_bath hsub s i hA hd', sub_self, norm_zero]; positivity
          · have : 1 ≤ t i := by rw [ht']; exact h1 i hd'
            have b1 : ‖w.mean fun U => (s i).bath μ (H U) U‖ ≤ 1 := w.norm_mean_le fun U _ => (j.bath (s i)).le U U
            have b2 : ‖m0‖ ≤ 1 := w.norm_mean_le fun U _ => j.le U U
            linarith [norm_sub_le (w.mean fun U => (s i).bath μ (H U) U) m0]
        have a3 := mul_le_mul_of_nonneg_right a2 hc0
        have := norm_sub_le_norm_sub_add_norm_sub (a i) (w.mean fun U => (s i).bath μ (H U) U) m0
        have a1' : ‖a i - w.mean fun U => (s i).bath μ (H U) U‖ ≤ 2 * (∑ z ∈ insert i S, ψ z) * c := a1
        nlinarith
    have key : (w.mean fun U => ((avg fun i => (s i).map w) ^ (k + 1)) (j.obs w U) U) - m0 =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, (a i - m0) := by
      have e : ∀ U, ((avg fun i => (s i).map w) ^ (k + 1)) (j.obs w U) U =
          (Fintype.card ι : ℂ)⁻¹ * ∑ i, ((avg fun i => (s i).map w) ^ k) ((j.bath (s i)).obs w U) U := fun U =>
        pow_avg_val s (j.obs w U) k U
      simp_rw [e]
      rw [w.mean_smul, w.mean_sum univ fun i => (Joint.iter s k (j.bath (s i))).diag_mem, sum_sub_distrib, mul_sub, sum_const,
        card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hnc]
    rw [key, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => term i).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    have h2 : (∑ i, t i) * (c + 1) ≤ L * Φ * (c + 1) := mul_le_mul_of_nonneg_right ht (by linarith)
    calc 2 * (n * (Φ * c) + (∑ i, t i) * (c + 1)) ≤ 2 * (n * (Φ * c) + L * Φ * (c + 1)) := by linarith
      _ = n * (2 * Φ * ((c + 1) * (1 + L / n) - 1)) := by field_simp; ring
      _ = _ := by rw [hc, sub_add_cancel, ← pow_succ]

/-- **Two far regions are nearly independent in total variation.** `ψ` is the weight of `block_cone`, and the blocks
in `S` cover the region of the second argument. -/
theorem joint_local [MeasurableEq X] [Nonempty ι] (hG : ∀ i, MeasurableSet (G i)) (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) {δ c q : ℝ} (hδ : 0 ≤ δ)
    (h : ContractsAt μ cell w.toFun G Λ Λ' δ) (cov : ∀ z, c ≤ #{i | z ∈ Λ i})
    (hq : ∀ i, w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) {ψ : ι → ℝ} (hψ : ∀ i, 0 ≤ ψ i) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ j, ∑ i with ¬ Disjoint (Λ' j) (Λ i), ψ i ≤ L * ψ j) {A : Finset Q} {S : Finset ι}
    (h1 : ∀ i, ¬ Disjoint A (Λ i) → 1 ≤ ψ i)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H)
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ S.biUnion Λ' → V e = V' e) → H U V = H U V') (k : ℕ) :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤
      2 * (∑ i ∈ S, ψ i) * (1 + L / Fintype.card ι) ^ k +
        2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ k + 4 * k * q := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have q1 := block_cone hsub s hψ hL hstep h1 k S j hA hY
  have S0 : 0 ≤ ∑ i ∈ S, ψ i := sum_nonneg fun z _ => hψ z
  let I := Joint.iter s k j
  have D := driftAt_rough s hG k
  set E := 2 * Fintype.card Q * Real.exp (-(δ * c / Fintype.card ι)) ^ k with hE
  set u := w.meanR (driftAt s G k) with hu
  have hu2 : u ≤ 2 * k * q := meanR_driftAt s hsub hG hq k
  obtain ⟨K, hK⟩ := D.abs_le
  have ptw : ∀ U, 0 < w.toFun U → ‖w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤ 1 * driftAt s G k U + (E + u) := fun U hU => by
    obtain ⟨a, a0, osc, tot⟩ := local_osc hG s hZ hδ h cov (j.obs w U) (j.le U) k
    have m1 : w.mean (H U) = w.mean (((avg fun i => (s i).map w) ^ k) (j.obs w U)) := ((mean_pow_avg s hsub (j.obs w U) k).2).symm
    have R : Rough fun _ : T → X => E + driftAt s G k U := by
      have : 0 ≤ E + driftAt s G k U := add_nonneg (by positivity) (D.nonneg U)
      exact ⟨measurable_const, fun _ => this, _, fun _ => le_rfl⟩
    have R1 := (⟨D.meas.const_mul 1, fun V => by have := D.nonneg V; positivity, K, fun V => by
      rw [one_mul]; exact (le_abs_self _).trans (hK V)⟩ : Rough fun V => 1 * driftAt s G k V).add' R
    obtain ⟨K', hK'⟩ := R1.abs_le
    rw [m1, ← w.mean_sub_const (((avg fun i => (s i).map w) ^ k) (j.obs w U)).2]
    refine (w.norm_mean_le_meanR (w.intR R1.meas hK') fun V hV => (osc V U hV hU).trans ?_).trans (le_of_eq ?_)
    · have : ∑ z, a z * dis cell z V U ≤ E := (sum_le_sum fun z _ => mul_le_of_le_one_right (a0 z) dis_le_one).trans tot
      linarith
    · have mc : w.meanR (fun _ => E + driftAt s G k U) = E + driftAt s G k U := by simp [Weight.meanR, w.mean_const]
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
    rw [one_mul]; exact (le_abs_self _).trans (hK V)⟩ : Rough fun V => 1 * driftAt s G k V).add' Rc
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

end Abstract

/-! ## The torus of cells -/

section Torus
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- The growth constant for blocks of radius `R`: `e` times the number of blocks that a block can meet. -/
def spreadRate (R : ℕ) : ℝ := (4 * R + 3) ^ 4 * Real.exp 1

/-- The error on a torus with `2 s` cells in each direction, after `k` steps. `q` bounds the probability that a block is exceptional. -/
def localError (s R : ℕ) (δ q : ℝ) (k : ℕ) : ℝ :=
  2 * (2 * (s : ℝ)) ^ 4 * Real.exp (spreadRate R * (k / (2 * (s : ℝ)) ^ 4) + 1 / 2 - s / (2 * R + 1)) +
    2 * (2 * (s : ℝ)) ^ 4 * Real.exp (-(δ * (2 * R + 1) ^ 4 * (k / (2 * (s : ℝ)) ^ 4))) + 4 * k * q

/-- **Two opposite time slices of cells are nearly independent in total variation.** -/
theorem slabs_local [MeasurableEq X] {w : Weight T μ} {G : Site P → Set (T → X)} (hG : ∀ i, MeasurableSet (G i)) {R s : ℕ}
    (hP : (P : ℕ) = 2 * s) (hR : 2 * R + 1 ≤ (P : ℕ)) (sp : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ)) {δ q : ℝ} (hδ : 0 ≤ δ)
    (h : ContractsAt μ cell w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R)) δ)
    (hq : ∀ i, w.meanR ((G i)ᶜ.indicator fun _ => 1) ≤ q) {H : (T → X) → (T → X) → ℂ} (j : Joint H)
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
  have key := joint_local (c := (2 * (R : ℝ) + 1) ^ 4) hG (fun i => subset_thick _) sp (fun i U hU => (sp i).Z_pos (pos i U hU)) hδ h
    (fun z => by rw [ov]; exact_mod_cast card_ball_ge z R hR) hq hψ L0 hstep h1 j hA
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
end YangMills.LocalBox

#print axioms YangMills.LocalBox.joint_local
#print axioms YangMills.LocalBox.slabs_local
