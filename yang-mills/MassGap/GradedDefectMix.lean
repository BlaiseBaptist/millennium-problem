import MassGap.GradedDefectThermal
import MassGap.UltraGraded
import MassGap.GradedFlux

/-! # Opposite slices are nearly independent inside a block

**The mass gap is not proved.** A block fixes a label (the magnetic flux) of the slices. It contains several sectors, which differ in
the electric type of flux. In each sector the graded criterion makes two opposite slices nearly independent (`joint_mixing`). This
alone gives a mixture of products. If the sectors of a block also have nearly the same law on **one** slice, the mixture is nearly
**one** product (`mixture_tv`).

* `slab_agree`: the laws of a slice agree between two sectors, if they contain two configurations of moderate roughness that agree
  within `q` cells of time `0`;
* `SliceLabels`: labels of the sectors that every slice of a core configuration shows;
* `block_tv`: hence the hypothesis of `block_trace_le` holds in every block that is not improbable. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Defect
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra
open scoped Topology

/-! ## Mixtures of products -/

section Abstract
variable {T X K : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem measurable_mean {H : (T → X) → (T → X) → ℂ} (j : Joint H) (w : Weight T μ) : Measurable fun U => w.mean (H U) := by
  have : Measurable fun q : (T → X) × (T → X) => H q.1 q.2 * (w.toFun q.2 : ℂ) :=
    j.meas.mul (Complex.measurable_ofReal.comp (w.meas.comp measurable_snd))
  exact (this.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : T => μ)).measurable.div_const _

/-- **A mixture whose first factors agree is nearly a product.** `P` is close to `∑ s k * w k / M`. -/
theorem mixture_tv (I : Finset K) {w : K → Weight T μ} {P : Measure (T → X)} [IsProbabilityMeasure P] {s : K → ℝ}
    (s0 : ∀ k ∈ I, 0 ≤ s k) {M o J a : ℝ} (M0 : 0 < M) (o0 : 0 ≤ o) (hoM : o ≤ M) (J0 : 0 ≤ J) (a0 : 0 ≤ a)
    (approx : ∀ f : (T → X) → ℂ, Measurable f → (∀ U, ‖f U‖ ≤ 1) →
      ‖(M : ℂ) * ∫ U, f U ∂P - ∑ k ∈ I, (s k : ℂ) * (w k).mean f‖ ≤ o)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H)
    (joint : ∀ k ∈ I, ‖((w k).mean fun U => H U U) - (w k).mean fun U => (w k).mean (H U)‖ ≤ J)
    (agree : ∀ k ∈ I, ∀ k' ∈ I, ‖((w k).mean fun U => (w k').mean (H U)) - (w k').mean fun U => (w k').mean (H U)‖ ≤ a) :
    ‖(∫ U, H U U ∂P) - ∫ U, ∫ V, H U V ∂P ∂P‖ ≤ 4 * (J + a) + 6 * (o / M) := by
  set x := ∫ U, H U U ∂P
  set y := ∫ U, ∫ V, H U V ∂P ∂P
  let D : K → ℂ := fun k => (w k).mean fun U => H U U
  let g : K → ℂ := fun k => (w k).mean fun U => ∫ V, H U V ∂P
  let E : K → K → ℂ := fun k k' => (w k).mean fun U => (w k').mean (H U)
  have mP : Measurable fun U => ∫ V, H U V ∂P := (j.meas.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have bP : ∀ U, ‖∫ V, H U V ∂P‖ ≤ 1 := fun U => (norm_integral_le_of_norm_le_const (Eventually.of_forall (j.le U))).trans (by simp)
  have h1 : ‖(M : ℂ) * x - ∑ k ∈ I, (s k : ℂ) * D k‖ ≤ o := approx _ (j.meas.comp (measurable_id.prodMk measurable_id)) fun U => j.le U U
  have h2 : ‖(M : ℂ) * y - ∑ k ∈ I, (s k : ℂ) * g k‖ ≤ o := approx _ mP bP
  have h3 : ∀ k, ‖(M : ℂ) * g k - ∑ k' ∈ I, (s k' : ℂ) * E k k'‖ ≤ o := fun k => by
    have b1 : (fun U => (M : ℂ) * ∫ V, H U V ∂P) ∈ bounded T X := (bounded T X).smul_mem (M : ℂ) ⟨mP, 1, bP⟩
    have b2 : ∀ k', (fun U => -((s k' : ℂ)) * (w k').mean (H U)) ∈ bounded T X := fun k' =>
      (bounded T X).smul_mem (-(s k' : ℂ)) ⟨measurable_mean j (w k'), 1, fun U => (w k').norm_mean_le fun V _ => j.le U V⟩
    classical
    have b3 : (fun U => ∑ k' ∈ I, -((s k' : ℂ)) * (w k').mean (H U)) ∈ bounded T X := by
      have e : (fun U => ∑ k' ∈ I, -((s k' : ℂ)) * (w k').mean (H U)) = ∑ k' ∈ I, fun U => -((s k' : ℂ)) * (w k').mean (H U) := by
        funext U; rw [Finset.sum_apply]
      rw [e]; exact (bounded T X).sum_mem fun i _ => b2 i
    have e : (M : ℂ) * g k - ∑ k' ∈ I, (s k' : ℂ) * E k k' =
        (w k).mean fun U => (M : ℂ) * (∫ V, H U V ∂P) + ∑ k' ∈ I, -((s k' : ℂ)) * (w k').mean (H U) := by
      have a1 := (w k).mean_add b1 b3
      have a2 : ((w k).mean fun U => (M : ℂ) * ∫ V, H U V ∂P) = M * g k := (w k).mean_smul (M : ℂ) _
      have a3 : ((w k).mean fun U => ∑ k' ∈ I, -((s k' : ℂ)) * (w k').mean (H U)) = ∑ k' ∈ I, -((s k' : ℂ)) * E k k' := by
        rw [(w k).mean_sum I b2]
        exact sum_congr rfl fun k' _ => (w k).mean_smul (-(s k' : ℂ)) _
      refine Eq.trans ?_ (a1.symm.trans rfl)
      rw [a2, a3]
      simp [sub_eq_add_neg, sum_neg_distrib]
    rw [e]
    refine (w k).norm_mean_le fun U _ => ?_
    have := approx (H U) (j.meas.comp measurable_prodMk_left) (j.le U)
    refine le_trans (le_of_eq ?_) this
    congr 1
    simp [sub_eq_add_neg, sum_neg_distrib]
  set l := ∑ k ∈ I, s k with hl
  have l0 : 0 ≤ l := sum_nonneg s0
  have hMl : ‖(M : ℂ) - l‖ ≤ o := by
    have h := approx (fun _ => 1) measurable_const fun _ => by simp
    simp only [integral_const, probReal_univ, one_smul, mul_one, Weight.mean_const] at h
    rwa [hl, Complex.ofReal_sum]
  have hlM : l ≤ 2 * M := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hMl
    linarith [(abs_le.1 hMl).1]
  have nD : ∀ k, ‖D k‖ ≤ 1 := fun k => (w k).norm_mean_le fun U _ => j.le U U
  have sD : ‖∑ k ∈ I, (s k : ℂ) * D k‖ ≤ l := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s0 k hk)]
    exact mul_le_of_le_one_right (s0 k hk) (nD k)
  have h4 : ∀ k ∈ I, ∀ k' ∈ I, ‖D k' - E k k'‖ ≤ J + a := fun k hk k' hk' => by
    have := norm_sub_le_norm_sub_add_norm_sub (D k') (E k' k') (E k k')
    have a1 := joint k' hk'
    have a2 := agree k hk k' hk'
    rw [norm_sub_rev] at a2
    exact this.trans (add_le_add a1 a2)
  -- the double sum
  have h5 : ‖(l : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * D k' - ∑ k ∈ I, (s k : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * E k k'‖ ≤ l * (l * (J + a)) := by
    have e : (l : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * D k' - ∑ k ∈ I, (s k : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * E k k' =
        ∑ k ∈ I, (s k : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * (D k' - E k k') := by
      rw [hl, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun k' _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    rw [hl, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s0 k hk)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (s0 k hk)
    rw [sum_mul]
    refine sum_le_sum fun k' hk' => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s0 k' hk')]
    exact mul_le_mul_of_nonneg_left (h4 k hk k' hk') (s0 k' hk')
  have h6 : ‖∑ k ∈ I, (s k : ℂ) * ((M : ℂ) * g k - ∑ k' ∈ I, (s k' : ℂ) * E k k')‖ ≤ l * o := by
    refine (norm_sum_le _ _).trans ?_
    rw [hl, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s0 k hk)]
    exact mul_le_mul_of_nonneg_left (h3 k) (s0 k hk)
  have key : (M : ℂ) * M * (x - y) = M * (M * x - ∑ k ∈ I, (s k : ℂ) * D k) + ((M : ℂ) - l) * ∑ k ∈ I, (s k : ℂ) * D k +
      ((l : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * D k' - ∑ k ∈ I, (s k : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * E k k') -
      ∑ k ∈ I, (s k : ℂ) * ((M : ℂ) * g k - ∑ k' ∈ I, (s k' : ℂ) * E k k') - M * (M * y - ∑ k ∈ I, (s k : ℂ) * g k) := by
    have : ∑ k ∈ I, (s k : ℂ) * ((M : ℂ) * g k - ∑ k' ∈ I, (s k' : ℂ) * E k k') =
        M * ∑ k ∈ I, (s k : ℂ) * g k - ∑ k ∈ I, (s k : ℂ) * ∑ k' ∈ I, (s k' : ℂ) * E k k' := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this]; ring
  have nM : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg M0.le]
  have main : M * M * ‖x - y‖ ≤ M * o + o * l + l * (l * (J + a)) + l * o + M * o := by
    have e : M * M * ‖x - y‖ = ‖(M : ℂ) * M * (x - y)‖ := by rw [norm_mul, norm_mul, nM]
    rw [e, key]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h5)) h6)) ?_)
    · rw [norm_mul, nM]; exact mul_le_mul_of_nonneg_left h1 M0.le
    · rw [norm_mul]; exact mul_le_mul hMl sD (norm_nonneg _) o0
    · rw [norm_mul, nM]; exact mul_le_mul_of_nonneg_left h2 M0.le
  have q : M * o + o * l + l * (l * (J + a)) + l * o + M * o ≤ M * M * (4 * (J + a) + 6 * (o / M)) := by
    have e : M * M * (4 * (J + a) + 6 * (o / M)) = 4 * (M * M) * (J + a) + 6 * (M * o) := by field_simp
    rw [e]
    have a1 : l * l ≤ 4 * (M * M) := by nlinarith
    have a2 := mul_le_mul_of_nonneg_right a1 (add_nonneg J0 a0)
    have a3 := mul_le_mul_of_nonneg_right hlM o0
    nlinarith
  exact le_of_mul_le_mul_left (main.trans q) (mul_pos M0 M0)

end Abstract

/-! ## The law of one slice -/

section Slab
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- Large when the cell is more than `q` cells from time `0`. -/
def ψslab (q : ℕ) (z : Site P) : ℝ := Real.exp (cdist (z timeAxis) 0 - q)

theorem ψslab_slow {R : ℕ} (q : ℕ) (z z' : Site P) (h : ∀ a, cdist (z a) (z' a) ≤ 2 * R + 1) :
    ψslab q z' ≤ Real.exp (2 * R + 1) * ψslab q z := by
  unfold ψslab
  have a1 := cdist_triangle (z' timeAxis) (z timeAxis) 0
  have a2 : (cdist (z' timeAxis) 0 : ℝ) ≤ 2 * R + 1 + cdist (z timeAxis) 0 := by
    have := h timeAxis
    rw [cdist_comm] at this
    exact_mod_cast a1.trans (Nat.add_le_add_right this _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The error in `slab_agree`. `L` bounds the roughness of the two configurations. -/
def agreeError (P R : ℕ) (δ c₀ B L : ℝ) (q : ℕ) : ℝ :=
  (4 * (P : ℝ) ^ 4 * Real.exp (healRate δ c₀) * (1 + L / B + 1 / (1 - c₀)) + 2 * (P : ℝ) ^ 4) *
    Real.exp (-(boxRate R (healRate δ c₀) * q))

/-- **The laws of a time slice agree** between two weights with the same local rule. -/
theorem slab_agree [MeasurableEq X] {w w' : Weight T μ} {h h' : Site P → (T → X) → ℝ} {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (s' : ∀ i : Site P, Split cell w'.toFun (ball i R) (thick (ball i R))) (hs : ∀ i, (s i).inner = (s' i).inner)
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (pos' : ∀ i U, 0 < w'.toFun U → 0 < ∫ W, w'.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) (rough' : ∀ y, Rough (h' y)) (near' : ReadsNear cell h')
    {B δ φ₀ c₀ L : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (h1 : GradedContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀)
    (h2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    (h1' : GradedContracts μ cell w'.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h' δ φ₀)
    (h2' : Heals μ cell w'.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h' B c₀)
    {o o' : T → X} (ho : 0 < w.toFun o) (ho' : 0 < w'.toFun o') (hL : 0 ≤ L) (calm : ∀ y, h y o ≤ L) (calm' : ∀ y, h' y o' ≤ L)
    {q : ℕ} (hoo : ∀ e, cdist (cell e timeAxis) 0 ≤ q → o e = o' e) {H : (T → X) → ℂ} (hm : Measurable H) (hH : ∀ U, ‖H U‖ ≤ 1)
    (hY : ∀ U V : T → X, (∀ e, cell e ∈ timeSlab P 0 0 → U e = V e) → H U = H V) :
    ‖w.mean H - w'.mean H‖ ≤ agreeError P R δ c₀ B L q := by
  classical
  have hε := healRate_pos hδ hc1
  set ε := healRate δ c₀ with hεdef
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Site P) : ℝ) = (P : ℝ) ^ 4 := by rw [cells_card]; push_cast; rfl
  set n : ℝ := (Fintype.card (Site P) : ℝ) with hndef
  set m := sweeps R q with hmdef
  set k := Fintype.card (Site P) * m with hk
  obtain ⟨b1, b2⟩ := sweeps_bounds R q hε
  have e1 : Real.exp (-(ε / n)) ^ k = Real.exp (-(ε * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hk, Nat.cast_mul, ← hndef]; field_simp
  have e2 : (1 + growth R / n) ^ k ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ k := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hk, Nat.cast_mul, ← hndef]; field_simp
  let f : Obs w := ⟨H, hm, 1, hH⟩
  let f' : Obs w' := ⟨H, hm, 1, hH⟩
  have a1 := graded_center hP s pos rough near hδ hc hc1 hB hφ small h1 h2 f zero_le_one hH k ho hL calm
  have a2 := graded_center hP s' pos' rough' near' hδ hc hc1 hB hφ small h1' h2' f' zero_le_one hH k ho' hL calm'
  rw [e1] at a1 a2
  have ψ0 : ∀ z : Site P, 0 ≤ ψslab q z := fun z => (Real.exp_pos _).le
  have a3 := cone_value (fun i => subset_thick (ball i R)) s (U := o) (V := o') (Z := univ.filter fun z : Site P => cdist (z timeAxis) 0 ≤ q)
    (fun e he => hoo e (mem_filter.1 he).2) ψ0 (fun z hz => Real.one_le_exp (by
      have : q < cdist (z timeAxis) 0 := by simpa using hz
      have : (q : ℝ) ≤ cdist (z timeAxis) 0 := by exact_mod_cast this.le
      linarith)) (growth_pos R).le (step_of_slow ψ0 (ψslab_slow q)) zero_le_one k (timeSlab P 0 0) f hY hH
  rw [pow_avg_congr s s' hs k f f' (fun _ => rfl) o'] at a3
  have hsum : ∑ z ∈ timeSlab P 0 0, ψslab q z ≤ (P : ℝ) ^ 4 * Real.exp (-q) := by
    have h2 : ∀ z ∈ timeSlab P 0 0, ψslab q z ≤ Real.exp (-q) := fun z hz => Real.exp_le_exp.2 (by
      have h' : cdist (z timeAxis) 0 = 0 := by simpa using mem_timeSlab.1 hz
      rw [h']; simp)
    calc _ ≤ ∑ _z ∈ timeSlab P 0 0, Real.exp (-(q : ℝ)) := sum_le_sum h2
      _ = #(timeSlab P 0 0) * Real.exp (-(q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have := card_le_univ (timeSlab P 0 0); rw [cells_card] at this; exact_mod_cast this) (Real.exp_pos _).le
  have a4 : 2 * 1 * (∑ z ∈ timeSlab P 0 0, ψslab q z) * (1 + growth R / n) ^ k ≤ 2 * (P : ℝ) ^ 4 * Real.exp (-(boxRate R ε * q)) := by
    have c0 : 0 ≤ (1 + growth R / n) ^ k := by have := growth_pos R; positivity
    calc _ ≤ 2 * 1 * ((P : ℝ) ^ 4 * Real.exp (-q)) * Real.exp (growth R * m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) e2 c0 (by positivity)
      _ = 2 * (P : ℝ) ^ 4 * (Real.exp (-q) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  have u0 : 0 < 1 - c₀ := by linarith
  have F0 : 0 ≤ 1 + L / B + 1 / (1 - c₀) := by positivity
  have a5 : 2 * 1 * n * Real.exp (-(ε * m)) * (1 + L / B + 1 / (1 - c₀)) ≤
      2 * (P : ℝ) ^ 4 * (Real.exp ε * Real.exp (-(boxRate R ε * q))) * (1 + L / B + 1 / (1 - c₀)) := by
    refine mul_le_mul_of_nonneg_right ?_ F0
    rw [hcard, mul_one]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  have fin : agreeError P R δ c₀ B L q = 2 * (2 * (P : ℝ) ^ 4 * (Real.exp ε * Real.exp (-(boxRate R ε * q))) * (1 + L / B + 1 / (1 - c₀))) +
      2 * (P : ℝ) ^ 4 * Real.exp (-(boxRate R ε * q)) := by unfold agreeError; rw [← hεdef]; ring
  rw [fin]
  set x := (avg (fun i => (s i).map w) ^ k) f o
  set x' := (avg (fun i => (s' i).map w') ^ k) f' o'
  calc ‖w.mean H - w'.mean H‖ = ‖(w.mean f - x) + (x - x') - (w'.mean f' - x')‖ := by
        congr 1; show w.mean H - w'.mean H = (w.mean H - x) + (x - x') - (w'.mean H - x'); ring
    _ ≤ ‖w.mean f - x‖ + ‖x - x'‖ + ‖w'.mean f' - x'‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith [a1.trans a5, a2.trans a5, a3.trans a4]

end Slab

/-! ## Labels -/

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- Labels of the sectors that every slice of a core configuration shows. For flux sectors: the magnetic flux of a slice. -/
structure SliceLabels (S : LocalSectors C N p) (G : Set (Configuration g (side C N p))) (M : Type) where
  lab : S.J → M
  A : M → Set (SConfigG (toUGroup g) (Sl (side C N p)))
  meas : ∀ m, MeasurableSet (A m)
  disj : Pairwise fun m m' => Disjoint (A m) (A m')
  mem : ∀ U ∈ G, ∀ j, 0 < (S.sector j).density U → ∀ t, slice t U ∈ A (lab j)

/-- Any two sectors with the same label contain configurations that agree within `q` cells of time `0` and are nowhere rougher
than `L`. -/
def SliceLabels.Calm {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} {M : Type} (Λ : SliceLabels S G M)
    (h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ) (q : ℕ) (L : ℝ) : Prop :=
  ∀ i j, Λ.lab i = Λ.lab j → ∃ U V, 0 < (S.sector i).density U ∧ 0 < (S.sector j).density V ∧
    (∀ e, cdist (linkCell (C.period p) (C.denominator N) e timeAxis) 0 ≤ q → U e = V e) ∧ ∀ y, h i y U ≤ L ∧ h j y V ≤ L

section Torus
variable {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} {M : Type} (Λ : SliceLabels S G M)
include Λ

/-- **The block of a label is the mixture of its sectors**, up to the weight outside the core. -/
theorem SliceLabels.block_approx [DecidableEq M] (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) (m : M)
    {f : Configuration g (side C N p) → ℂ} (mf : Measurable f) (hf : ∀ U, ‖f U‖ ≤ 1) :
    ‖(∫ U in allIn (Λ.A m), f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) -
      ∑ j with Λ.lab j = m, ((S.sector j).share : ℂ) * (S.sector j).weight.mean f‖ ≤ offCore C N p G := by
  classical
  haveI := C.probability
  have hZ := integral_boltzmann_pos C N p
  set Z := ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) with hZdef
  have mO := measurableSet_allIn (Λ.meas m)
  set O := allIn (g := g) (l := side C N p) (Λ.A m)
  have hF : f ∈ bounded _ g.image := ⟨mf, 1, hf⟩
  have hF' : O.indicator f ∈ bounded _ g.image := ⟨mf.indicator mO, 1, fun U => (norm_indicator_le_norm_self f U).trans (hf U)⟩
  have w1 : (wholeSector C N p).weight.toFun = boltzmann (C.beta N p) := funext fun U => one_mul _
  have e0 : ∫ U in O, f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar =
      (∫ U, O.indicator f U * (boltzmann (C.beta N p) U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := by
    rw [← integral_indicator mO, ← mean_whole]
    unfold Weight.mean; rw [w1]
  have i0 : Integrable (fun U => O.indicator f U * (boltzmann (C.beta N p) U : ℂ))
      (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    have h := (wholeSector C N p).weight.integrable hF'
    rwa [w1] at h
  have e1 : ∀ j, ((S.sector j).share : ℂ) * (S.sector j).weight.mean f =
      (∫ U, f U * ((S.sector j).density U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := fun j => by
    have hS : ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (S.sector j).pos.ne'
    unfold LocalSector.share Weight.mean
    show _ * (_ / ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_div, mul_comm, div_mul_div_cancel₀ hS]
    rfl
  have i1 : ∀ j, Integrable (fun U => f U * ((S.sector j).density U : ℂ))
      (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := fun j => (S.sector j).weight.integrable hF
  rw [e0]
  simp_rw [e1]
  rw [← sum_div, ← sub_div, ← integral_finsetSum _ fun j _ => i1 j, ← integral_sub i0 (integrable_finsetSum _ fun j _ => i1 j), norm_div,
    Complex.norm_real, Real.norm_of_nonneg hZ.le, offCore_def]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le ((integrable_boltzmann C N p).indicator hG.compl)
    (Eventually.of_forall fun U => ?_)) hZ.le
  have b0 : 0 < boltzmann (C.beta N p) U := Real.exp_pos _
  set ρ := ∑ j with Λ.lab j = m, (S.sector j).chi U with hρ
  have ρ0 : 0 ≤ ρ := sum_nonneg fun j _ => (S.sector j).chi_nonneg U
  have ρ1 : ρ ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (S.sector j).chi_nonneg U).trans (S.disjoint U)
  have e2 : O.indicator f U * (boltzmann (C.beta N p) U : ℂ) - ∑ j with Λ.lab j = m, f U * ((S.sector j).density U : ℂ) =
      f U * ((((O.indicator (fun _ => (1 : ℝ)) U - ρ) * boltzmann (C.beta N p) U : ℝ)) : ℂ) := by
    have a1 : O.indicator f U = f U * ((O.indicator (fun _ => (1 : ℝ)) U : ℝ) : ℂ) := by
      by_cases h : U ∈ O <;> simp [h]
    have a2 : ∑ j with Λ.lab j = m, f U * ((S.sector j).density U : ℂ) = f U * ((ρ * boltzmann (C.beta N p) U : ℝ) : ℂ) := by
      rw [← mul_sum, ← Complex.ofReal_sum, hρ, sum_mul]; rfl
    rw [a1, a2]; push_cast; ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos b0]
  by_cases hU : U ∈ G
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hU)]
    obtain ⟨j, hj⟩ := cov U hU
    have h1 : (S.sector j).chi U = 1 := by
      rcases (S.sector j).sharp U with h | h
      · unfold LocalSector.density at hj; rw [h, zero_mul] at hj; exact absurd hj (lt_irrefl _)
      · exact h
    have hs := Λ.mem U hU j hj
    have z : O.indicator (fun _ => (1 : ℝ)) U - ρ = 0 := by
      by_cases hm : Λ.lab j = m
      · have hO : U ∈ O := fun t => hm ▸ hs t
        have : 1 ≤ ρ := h1.symm.le.trans (single_le_sum (f := fun j => (S.sector j).chi U) (fun j _ => (S.sector j).chi_nonneg U)
          (mem_filter.2 ⟨mem_univ j, hm⟩))
        rw [Set.indicator_of_mem hO]; linarith
      · have hO : U ∉ O := fun h => Set.disjoint_left.1 (Λ.disj hm) (hs 0) (h 0)
        have : ρ + 1 ≤ 1 := by
          refine le_trans ?_ (S.disjoint U)
          rw [← h1, hρ, add_comm, ← sum_insert (s := univ.filter fun j => Λ.lab j = m) (f := fun j => (S.sector j).chi U) (a := j)
            (by simp [hm])]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (S.sector j).chi_nonneg U
        rw [Set.indicator_of_notMem hO]; linarith
    rw [z, abs_zero, zero_mul, mul_zero]
  · rw [Set.indicator_of_mem (Set.mem_compl hU)]
    have : |O.indicator (fun _ => (1 : ℝ)) U - ρ| ≤ 1 := by
      by_cases h : U ∈ O
      · rw [Set.indicator_of_mem h, abs_le]; constructor <;> linarith
      · rw [Set.indicator_of_notMem h, abs_le]; constructor <;> linarith
    calc _ ≤ 1 * (1 * boltzmann (C.beta N p) U) := mul_le_mul (hf U) (mul_le_mul_of_nonneg_right this b0.le) (by positivity) zero_le_one
      _ = _ := by ring

/-- **What the labels leave out** has at most the probability of leaving the core. -/
theorem SliceLabels.uncovered [Fintype M] (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) :
    1 - ∑ m, mass C.haar (C.beta N p) (Λ.A m) ≤ offCore C N p G := by
  haveI := C.probability
  haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
  set Q := wilsonLaw g (side C N p) (C.beta N p) C.haar
  have mO := fun m => measurableSet_allIn (Λ.meas m)
  have e : ∑ m, mass C.haar (C.beta N p) (Λ.A m) = Q.real (⋃ m, allIn (g := g) (l := side C N p) (Λ.A m)) := by
    have dj : Pairwise fun m m' => Disjoint (allIn (g := g) (l := side C N p) (Λ.A m)) (allIn (g := g) (l := side C N p) (Λ.A m')) :=
      fun m m' h => Set.disjoint_left.2 fun U h1 h2 => Set.disjoint_left.1 (Λ.disj h) (h1 0) (h2 0)
    exact (measureReal_iUnion_fintype (μ := Q) dj mO).symm
  rw [e, offCore_eq C N p hG, ← probReal_compl_eq_one_sub (MeasurableSet.iUnion mO)]
  refine measureReal_mono (Set.compl_subset_compl.2 fun U hU => ?_)
  obtain ⟨j, hj⟩ := cov U hU
  exact Set.mem_iUnion.2 ⟨Λ.lab j, fun t => Λ.mem U hU j hj t⟩

/-- **Two opposite slices are nearly independent in a block that is not improbable**, in total variation. -/
theorem SliceLabels.block_tv (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {R : ℕ}
    (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (pos : ∀ j (i : Site (C.period p)) U, 0 < (S.sector j).density U →
      0 < ∫ W, (S.sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W) ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ}
    (gr : ∀ j, (S.sector j).Graded R δ c₀ B φ₀ (h j)) {q : ℕ} {L : ℝ} (hL : 0 ≤ L) (calm : Λ.Calm h q L)
    {s : ℕ} (hs : (C.period p : ℕ) = 2 * s) (m : M) (pm : 0 < mass C.haar (C.beta N p) (Λ.A m))
    (om : offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m))
    {F : SConfigG (toUGroup g) (Sl (side C N p)) × SConfigG (toUGroup g) (Sl (side C N p)) → ℝ} (mF : Measurable F)
    (hF : ∀ q, |F q| ≤ 1) :
    |(∫ V, F (slice 0 V, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) -
      ∫ U, (∫ V, F (slice 0 U, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V) ∂blockLaw C.haar (C.beta N p) (Λ.A m))
        ∂blockLaw C.haar (C.beta N p) (Λ.A m)| ≤
      4 * (jointError (C.period p) R δ c₀ s + agreeError (C.period p) R δ c₀ B L q) +
        6 * (offCore C N p G / mass C.haar (C.beta N p) (Λ.A m)) := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
  let c : ZMod (side C N p).val := ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
  let H : Configuration g (side C N p) → Configuration g (side C N p) → ℂ := fun U V => ((F (slice 0 U, slice c V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp
    (((measurable_slice 0).comp measurable_fst).prodMk ((measurable_slice c).comp measurable_snd))), fun U V => by
      show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]; exact hF _⟩
  have n0 := (C.denominator N).pos
  have s0 : 0 < s := by have := (C.period p).pos; omega
  have cval : c.val = s * C.denominator N := by
    refine ZMod.val_natCast_of_lt ?_
    show _ < ((side C N p : ℕ+) : ℕ)
    rw [PNat.mul_coe, hs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) n0
  have cell : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) c x, i) timeAxis = (s : ℕ) := fun x i => by
    show ((((at' (side C N p) c x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) c x timeAxis = c from by simp [at', timeAxis], cval, Nat.mul_div_cancel _ n0]
  have cell' : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) 0 x, i) timeAxis = 0 := fun x i => by
    show ((((at' (side C N p) 0 x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) 0 x timeAxis = 0 from by simp [at', timeAxis], ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  have r1 : ∀ U U' : Configuration g (side C N p), (∀ e, linkCell (C.period p) (C.denominator N) e ∈ timeSlab _ 0 0 → U e = U' e) →
      slice 0 U = slice 0 U' := fun U U' h => funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell']; simp [cdist])))
  have r2 : ∀ V V' : Configuration g (side C N p), (∀ e, linkCell (C.period p) (C.denominator N) e ∈ timeSlab _ s 0 → V e = V' e) →
      slice c V = slice c V' := fun U U' h => funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell]; simp [cdist])))
  set w := fun k => (S.sector k).weight
  set ma := mass C.haar (C.beta N p) (Λ.A m) with hma
  have h0 : wilsonLaw g (side C N p) (C.beta N p) C.haar (allIn (Λ.A m)) ≠ 0 := fun h => by
    simp [hma, mass, Measure.real, h] at pm
  haveI : IsProbabilityMeasure (blockLaw C.haar (C.beta N p) (Λ.A m)) := ProbabilityTheory.cond_isProbabilityMeasure h0
  have bl : ∀ f : Configuration g (side C N p) → ℂ, (ma : ℂ) * ∫ U, f U ∂blockLaw C.haar (C.beta N p) (Λ.A m) =
      ∫ U in allIn (Λ.A m), f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun f => by
    unfold blockLaw ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc]
    have : ((wilsonLaw g (side C N p) (C.beta N p) C.haar) (allIn (Λ.A m))).toReal = ma := rfl
    rw [this, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 pm.ne'), one_mul]
  have o0 : 0 ≤ offCore C N p G := by rw [offCore_eq C N p hG]; exact measureReal_nonneg
  have J0 : 0 ≤ jointError (C.period p) R δ c₀ s := by
    have : 0 < 1 - c₀ := by linarith
    unfold jointError; positivity
  have A0 : 0 ≤ agreeError (C.period p) R δ c₀ B L q := by
    have : 0 < 1 - c₀ := by linarith
    unfold agreeError; positivity
  have key := mixture_tv (univ.filter fun k => Λ.lab k = m) (w := w) (P := blockLaw C.haar (C.beta N p) (Λ.A m)) (s := fun k => (S.sector k).share)
    (fun k _ => (S.sector k).share_pos.le) pm o0 om J0 A0 (fun f mf hf => by rw [bl]; exact Λ.block_approx hG cov m mf hf) j
    (fun k _ => by
      obtain ⟨rough, near, h1, h2⟩ := gr k
      exact joint_mixing (w := w k) (by omega) (fun i => (S.sector k).splits i hR) (pos k) rough near hδ hc hc1 hB hφ small h1 h2 j
        (a := 0) (t := s) (d := s) (by omega) (by omega)
        (fun U U' V h => by show ((F (slice 0 U, _) : ℝ) : ℂ) = ((F (slice 0 U', _) : ℝ) : ℂ); rw [r1 U U' h])
        (fun U V V' h => by show ((F (_, slice c V) : ℝ) : ℂ) = ((F (_, slice c V') : ℝ) : ℂ); rw [r2 V V' h]))
    (fun k hk k' hk' => by
      obtain ⟨rough, near, h1, h2⟩ := gr k
      obtain ⟨rough', near', h1', h2'⟩ := gr k'
      obtain ⟨U, V, hU, hV, hUV, hh⟩ := calm k k' ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)
      exact slab_agree (w := w k) (w' := w k') (by omega) (fun i => (S.sector k).splits i hR) (fun i => (S.sector k').splits i hR)
        (fun i => by
          show (fun U => ((S.sector k).split i R hR).inner U * _) = fun U => ((S.sector k').split i R hR).inner U * _
          rw [S.alike k k' i R hR]) (pos k) (pos k') rough near rough' near' hδ hc hc1 hB hφ small h1 h2 h1' h2' hU hV hL
        (fun y => (hh y).1) (fun y => (hh y).2) hUV (measurable_mean j (w k')) (fun U => (w k').norm_mean_le fun V _ => j.le U V)
        fun U U' h => by
          congr 1; funext V
          show ((F (slice 0 U, _) : ℝ) : ℂ) = ((F (slice 0 U', _) : ℝ) : ℂ); rw [r1 U U' h])
  have m1 : (∫ U, H U U ∂blockLaw C.haar (C.beta N p) (Λ.A m)) = ((∫ V, F (slice 0 V, slice c V) ∂blockLaw C.haar (C.beta N p) (Λ.A m) : ℝ) : ℂ) :=
    integral_complex_ofReal
  have m3 : (∫ U, ∫ V, H U V ∂blockLaw C.haar (C.beta N p) (Λ.A m) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) =
      ((∫ U, (∫ V, F (slice 0 U, slice c V) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) ∂blockLaw C.haar (C.beta N p) (Λ.A m) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun U => integral_complex_ofReal)
  rw [m1, m3, ← Complex.ofReal_sub, Complex.norm_real] at key
  exact key

end Torus

end YangMills.Defect

#print axioms YangMills.Defect.mixture_tv
#print axioms YangMills.Defect.slab_agree
#print axioms YangMills.Defect.SliceLabels.block_tv
#print axioms YangMills.Defect.SliceLabels.uncovered
