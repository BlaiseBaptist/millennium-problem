import MassGap.AveragedCore
import MassGap.UltraGraded

/-! # The box criterion with exceptional boundary conditions

**The mass gap is not proved.** `AveragedCondition C` is **open**. It is `GradedCondition C (whole C)` with one change: contraction and
healing are asked only for boundary conditions in a set `G` of configurations, and the Gibbs probability of the complement is at most
`exp (-θ P)` on the torus of period `P`.

* `joint_rare`: two far slabs are independent in total variation, up to `averagedError`, which is linear in the probability of `Gᶜ`;
* `localDecay_of_averaged`, `su2_massGapStrong_of_averaged`: the criterion gives `LocalDecay` and the goal for SU(2);
* `averaged_of_graded`: the graded criterion is the case `G = univ`;
* `averaged_of_vanishing`: at a fixed period it is enough that the probability of `Gᶜ` can be made as small as one likes by the spacing;
* `averaged_of_cells`: a union bound over the cells.

The total variation target is essential. `Relaxes` (mean square) sees an exceptional set of any positive probability. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

section Torus
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- The error in `joint_rare`. `A` is the mean roughness divided by `B`, and `q` is the probability of the exceptional set. -/
def averagedError (P R : ℕ) (δ c₀ A q : ℝ) (d : ℕ) : ℝ :=
  2 * (P : ℝ) ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * (P : ℝ) ^ 4 * A) + 1) *
    Real.exp (-(boxRate R (healRate δ c₀) * d)) + 4 * ((P : ℝ) ^ 4 * sweeps R d) * q

/-- **Two far slabs are nearly independent in total variation**, if boxes contract and heal for boundary conditions in `G`. -/
theorem joint_rare [MeasurableEq X] {w : Weight T μ} {h : Site P → (T → X) → ℝ} {G : Set (T → X)} (hG : MeasurableSet G)
    {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ M q : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ) (hM0 : 0 ≤ M) (hM : ∀ y, w.meanR (h y) ≤ M)
    (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ q)
    (g1 : ContractsOn μ cell w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R))
      (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : HealsOn μ cell w.toFun G (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H) {a t d : ℕ} (ht : 2 * t ≤ (P : ℕ)) (hd : t = 2 * a + d)
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ timeSlab P 0 a → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ timeSlab P t a → V e = V' e) → H U V = H U V') :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤ averagedError P R δ c₀ (M / B) q d := by
  have hε := healRate_pos hδ hc1
  set ε := healRate δ c₀ with hεdef
  have h1 : ∀ z ∈ timeSlab P 0 a, 1 ≤ ψnear a z := fun z hz => Real.one_le_exp (by
    have h' : (cdist (z timeAxis) 0 : ℝ) ≤ a := by exact_mod_cast (by simpa using mem_timeSlab.1 hz)
    linarith)
  have hψ : ∀ z : Site P, 0 ≤ ψnear a z := fun z => (Real.exp_pos _).le
  have hsum : ∑ z ∈ timeSlab P t a, ψnear a z ≤ (P : ℕ) ^ 4 * Real.exp (-d) := by
    have h2 : ∀ z ∈ timeSlab P t a, ψnear a z ≤ Real.exp (-d) := fun z hz => Real.exp_le_exp.2 (by
      have h' : (t : ℝ) ≤ a + cdist (z timeAxis) 0 := by exact_mod_cast far_of_timeSlab ht hz
      have h'' : (t : ℝ) = 2 * a + d := by exact_mod_cast hd
      linarith)
    calc _ ≤ ∑ _z ∈ timeSlab P t a, Real.exp (-(d : ℝ)) := sum_le_sum h2
      _ = #(timeSlab P t a) * Real.exp (-(d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have := card_le_univ (timeSlab P t a); rw [cells_card] at this; exact_mod_cast this) (Real.exp_pos _).le
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Site P) : ℝ) = (P : ℝ) ^ 4 := by rw [cells_card]; push_cast; rfl
  set n : ℝ := (Fintype.card (Site P) : ℝ) with hndef
  set m := sweeps R d with hm
  set k := Fintype.card (Site P) * m with hk
  obtain ⟨b1, b2⟩ := sweeps_bounds R d hε
  have e1 : Real.exp (-(ε / n)) ^ k = Real.exp (-(ε * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hk, Nat.cast_mul, ← hndef]; field_simp
  have e2 : (1 + growth R / n) ^ k ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ k := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hk, Nat.cast_mul, ← hndef]; field_simp
  have S0 : 0 ≤ ∑ z ∈ timeSlab P t a, ψnear a z := sum_nonneg fun z _ => hψ z
  let I := Joint.iter s k j
  -- the first part: finite speed
  have q1 := diag_cone (fun i => subset_thick _) s hψ (growth_pos R).le (step_of_slow hψ (ψnear_slow a)) h1 k _ j hA hY
  have q1' : ‖(w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) - w.mean fun U => H U U‖ ≤
      2 * ((P : ℝ) ^ 4 * Real.exp (-(boxRate R ε * d))) := by
    refine q1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ (P : ℕ) ^ 4 * Real.exp (-d) * Real.exp (growth R * m) :=
          mul_le_mul hsum (by linarith) (by
            have : (1 : ℝ) ≤ (1 + growth R / n) ^ k := one_le_pow₀ (by linarith [div_nonneg (growth_pos R).le hn.le])
            linarith) (by positivity)
      _ = (P : ℕ) ^ 4 * (Real.exp (-d) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  -- the second part: close to the mean, up to the roughness and the drift
  set E := 2 * n * Real.exp (-(ε / n)) ^ k with hE
  have E0 : 0 ≤ E := by positivity
  let r : (T → X) → ℝ := fun U => ∑ y, h y U
  have rr : Rough r := by
    choose K hK using fun y => (rough y).bdd
    exact ⟨Finset.measurable_sum _ fun y _ => (rough y).meas, fun U => sum_nonneg fun y _ => (rough y).nonneg U,
      ∑ y, K y, fun U => sum_le_sum fun y _ => hK y U⟩
  have hsub : ∀ i : Site P, ball i R ⊆ thick (ball i R) := fun i => subset_thick _
  have D := drift_rough s hG k
  set q' := w.meanR (Gᶜ.indicator fun _ => 1) with hq'
  obtain ⟨c1, c2, c3, c4⟩ := front_small hP hc hc1 hB hφ small
  have ne : ∀ y : Site P, (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  have ptw : ∀ U, 0 < w.toFun U → ‖w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤
      E / B * r U + (drift s G k U + (E * (1 + M / B) + 2 * k * q')) := fun U hU => by
    obtain ⟨a, β, -, β0, osc, ha, hb⟩ := rare_osc (front P R hP hc hc1) hG s (fun i U hU => (s i).Z_pos (pos i U hU)) rough
      hB hδ hc hc1 (fun y i hi W W' hW => near y W W' fun d hd => hW d fun hd' => hi (mem_ball.2 fun a => by
        have := ball_near (mem_ball_comm.1 hd') (mem_ball_comm.1 hd) a
        omega)) g1 g2 (fun z => ⟨z, mem_ball.2 fun a => by simp [cdist]⟩) ne c1 c2 c3 c4 (j.obs w U) (j.le U) k
    refine (rare_center hsub s hG rough hB hM0 hM (j.obs w U) k β0 osc ha hb hU).trans (le_of_eq ?_)
    have : E * (1 + (∑ y, h y U) / B + M / B) = E / B * (∑ y, h y U) + E * (1 + M / B) := by field_simp; ring
    rw [this]; ring
  have mM : (fun U => w.mean (H U)) ∈ bounded T X := by
    refine ⟨?_, 1, fun U => w.norm_mean_le fun V _ => j.le U V⟩
    have : Measurable fun q : (T → X) × (T → X) => H q.1 q.2 * (w.toFun q.2 : ℂ) :=
      j.meas.mul (Complex.measurable_ofReal.comp (w.meas.comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : T => μ)).measurable.div_const _
  have q0' : 0 ≤ q' := by
    rw [hq', w.meanR_eq]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) U) (w.nonneg U)) w.pos.le
  set c : ℝ := E * (1 + M / B) + 2 * k * q' with hcdef
  have c0' : 0 ≤ c := by positivity
  have Rc : Rough fun _ : T → X => c := ⟨measurable_const, fun _ => c0', c, fun _ => le_rfl⟩
  have R2 : Rough fun U => 1 * drift s G k U + c := by
    obtain ⟨K, hK⟩ := D.bdd
    exact ⟨(D.meas.const_mul 1).add measurable_const, fun U => by have := D.nonneg U; positivity, K + c, fun U => by
      rw [one_mul]; exact add_le_add (hK U) le_rfl⟩
  have R1 : Rough fun U => E / B * r U + (1 * drift s G k U + c) := by
    obtain ⟨K, hK⟩ := rr.bdd
    obtain ⟨K', hK'⟩ := R2.bdd
    exact ⟨(rr.meas.const_mul _).add R2.meas, fun U => by
      have := rr.nonneg U; have := R2.nonneg U; positivity, E / B * K + K', fun U =>
        add_le_add (mul_le_mul_of_nonneg_left (hK U) (by positivity)) (hK' U)⟩
  have mean_c : w.meanR (fun _ => c) = c := by simp [Weight.meanR, w.mean_const]
  have mean_r : w.meanR r ≤ n * M := by
    rw [w.meanR_sum univ rough]
    refine (sum_le_sum fun y _ => hM y).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have q2 : ‖(w.mean fun U => w.mean (H U)) - w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤
      E * (1 + 2 * n * (M / B)) + 4 * k * q := by
    have e : (w.mean fun U => w.mean (H U)) - (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) =
        w.mean fun U => w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U := by
      have := w.mean_add mM ((bounded T X).smul_mem (-1) I.diag_mem)
      have h3 := w.mean_smul (-1) fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← h3]
      refine Eq.trans (Eq.trans ?_ this.symm) (by congr 1; funext U; ring)
      rfl
    rw [e]
    obtain ⟨K, hK⟩ := R1.abs_le
    refine (w.norm_mean_le_meanR (w.intR R1.meas hK) fun U hU => (ptw U hU).trans (le_of_eq (by ring))).trans ?_
    rw [w.meanR_lin rr R2, w.meanR_lin D Rc, mean_c, meanR_drift s hsub hG, ← hq']
    have v1 : E / B * w.meanR r ≤ E / B * (n * M) := mul_le_mul_of_nonneg_left mean_r (by positivity)
    have v2 : E / B * (n * M) = E * (n * (M / B)) := by field_simp
    have n1 : (1 : ℝ) ≤ n := by
      rw [hndef]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Site P))
    have v3 : E * (M / B) ≤ E * (n * (M / B)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) n1) E0
    have v4 : (k : ℝ) * q' ≤ k * q := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    have v5 : c = E + E * (M / B) + 2 * k * q' := by rw [hcdef]; ring
    rw [v5]
    linarith
  have hEb : E ≤ 2 * (P : ℝ) ^ 4 * (Real.exp ε * Real.exp (-(boxRate R ε * d))) := by
    rw [hE, e1, hcard]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  have F0 : 0 ≤ 1 + 2 * n * (M / B) := by positivity
  have q3 := mul_le_mul_of_nonneg_right hEb F0
  have fin := norm_sub_le_norm_sub_add_norm_sub (w.mean fun U => H U U)
    (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))
  rw [norm_sub_rev (w.mean fun U => H U U) (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U),
    norm_sub_rev (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))] at fin
  refine fin.trans ((add_le_add q1' (q2.trans (add_le_add_left q3 _))).trans (le_of_eq ?_))
  have kk : (k : ℝ) = (P : ℝ) ^ 4 * m := by rw [hk, Nat.cast_mul, ← hndef, hcard]
  unfold averagedError
  rw [← hεdef, kk, hcard]; ring

end Torus
end YangMills.LocalBox

namespace YangMills.Ultra
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- The hypotheses on one torus, for some roughness `h` and some set `G` of configurations: `h` has mean at most `M`, the Gibbs
probability of `Gᶜ` is at most `q`, and boxes of radius `R` contract and heal for boundary conditions in `G`. -/
def AveragedOn (C : WilsonFamily g) (N p R : ℕ) (δ c₀ B φ₀ M q : ℝ) : Prop :=
  ∃ (h : Site (C.period p) → Configuration g (side C N p) → ℝ) (G : Set (Configuration g (side C N p))),
    (∀ y, Rough (h y)) ∧ ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧ MeasurableSet G ∧
    (∀ y, ∫ U, h y U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar ≤ M) ∧
    (wilsonLaw g (side C N p) (C.beta N p) C.haar).real Gᶜ ≤ q ∧
    ContractsOn C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density G
      (fun i : Site (C.period p) => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    HealsOn C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density G
      (fun i : Site (C.period p) => ball i R) (touching R) (Reaches R) h B c₀

/-- **OPEN for every group at weak coupling.** The graded criterion, except for a set of configurations with Gibbs probability at most
`exp (-θ P)` on the torus of period `P`. The constants do not depend on the period or the spacing. -/
def AveragedCondition (C : WilsonFamily g) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ M θ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ 0 ≤ M ∧ 0 < θ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, AveragedOn C N p R δ c₀ B φ₀ M (Real.exp (-(θ * (C.period p : ℕ))))

theorem meanR_whole (C : WilsonFamily g) (N p : ℕ) (f : Configuration g (side C N p) → ℝ) :
    (wholeSector C N p).weight.meanR f = ∫ U, f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
  unfold Weight.meanR
  rw [mean_whole, integral_complex_ofReal, Complex.ofReal_re]

/-- The physical rate: a quarter of the rate of the boxes, but at most half of the rate of the exceptional set. -/
def averagedRate (R : ℕ) (δ c₀ θ : ℝ) : ℝ := min (boxRate R (healRate δ c₀) / 4) (θ / 2)

theorem averagedRate_pos (R : ℕ) {δ c₀ θ : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) (hθ : 0 < θ) : 0 < averagedRate R δ c₀ θ :=
  lt_min (by have := boxRate_pos R (healRate_pos hδ hc1); positivity) (by positivity)

/-- Both errors at half the period are absorbed by half of their rates. -/
theorem averagedError_small (R : ℕ) (A : ℝ) {δ c₀ θ : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) (hθ : 0 < θ) : ∀ᶠ x : ℝ in atTop,
    4 * (2 * x ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * x ^ 4 * A) + 1) *
      Real.exp (-(boxRate R (healRate δ c₀) / 4 * x))) ≤ 1 / 2 ∧ 16 * x ^ 5 * Real.exp (-(θ / 2 * x)) ≤ 1 / 2 := by
  have hb : 0 < boxRate R (healRate δ c₀) / 4 := by have := boxRate_pos R (healRate_pos hδ hc1); positivity
  have h := ((tendsto_pow_exp hb 4).const_mul (8 * (Real.exp (healRate δ c₀) + 1))).add
    ((tendsto_pow_exp hb 8).const_mul (16 * Real.exp (healRate δ c₀) * A))
  have h' := (tendsto_pow_exp (half_pos hθ) 5).const_mul 16
  rw [mul_zero, mul_zero, add_zero] at h
  rw [mul_zero] at h'
  filter_upwards [h.eventually_le_const one_half_pos, h'.eventually_le_const one_half_pos] with x hx hx'
  exact ⟨le_trans (le_of_eq (by ring)) hx, le_trans (le_of_eq (by ring)) hx'⟩

/-- **Two slices at half the period are nearly independent in total variation.** -/
theorem two_slices_of_averaged {R : ℕ} {δ c₀ B φ₀ M q : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (hM0 : 0 ≤ M)
    (small : amplify R c₀ * B * φ₀ ≤ δ) (hR : 2 * R + 4 ≤ (C.period p : ℕ)) (gr : AveragedOn C N p R δ c₀ B φ₀ M q)
    {s : ℕ} (hs : (C.period p : ℕ) = 2 * s)
    {F : SConfigG (toUGroup g) (Sl (side C N p)) × SConfigG (toUGroup g) (Sl (side C N p)) → ℝ} (mF : Measurable F)
    (hF : ∀ q, |F q| ≤ 1) :
    |(∫ V, F (slice 0 V, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V)
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) -
      ∫ U, (∫ V, F (slice 0 U, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V)
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar| ≤
      averagedError (C.period p) R δ c₀ (M / B) q s := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨r, G, rough, near, hG, hM, hq, h1, h2⟩ := gr
  let S := wholeSector C N p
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
  have hq' : S.weight.meanR (Gᶜ.indicator fun _ => 1) ≤ q := by
    rw [meanR_whole]
    exact (integral_indicator_one hG.compl).trans_le hq
  have key := joint_rare (w := S.weight) hG (by omega) (fun i => S.splits i hR)
    (fun i U hU => boxesPositive_whole C N p () R i U hU) rough near hδ hc hc1 hB hφ small hM0 (fun y => (meanR_whole C N p _).trans_le (hM y)) hq' h1 h2 j (a := 0) (t := s) (d := s)
    (by omega) (by omega)
    (fun U U' V h => by
      show ((F (slice 0 U, _) : ℝ) : ℂ) = ((F (slice 0 U', _) : ℝ) : ℂ)
      rw [show slice 0 U = slice 0 U' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell']; simp [cdist])))])
    (fun U V V' h => by
      show ((F (_, slice c V) : ℝ) : ℂ) = ((F (_, slice c V') : ℝ) : ℂ)
      rw [show slice c V = slice c V' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell]; simp [cdist])))])
  have m1 : (S.weight.mean fun U => H U U) = ((∫ V, F (slice 0 V, slice c V) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) :=
    (mean_whole C N p _).trans integral_complex_ofReal
  have m2 : ∀ U, S.weight.mean (H U) = ((∫ V, F (slice 0 U, slice c V) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) := fun U =>
    (mean_whole C N p _).trans integral_complex_ofReal
  have m3 : (S.weight.mean fun U => S.weight.mean (H U)) = ((∫ U, (∫ V, F (slice 0 U, slice c V)
      ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) := by
    simp_rw [m2]
    exact (mean_whole C N p _).trans integral_complex_ofReal
  rw [m1, m3, ← Complex.ofReal_sub, Complex.norm_real] at key
  exact key

/-- **The thermal excess at length `P` is exponentially small**, from the averaged criterion. -/
theorem physicalPeriodGap_of_averaged (even : ∀ p, 2 ∣ (C.period p : ℕ)) {R : ℕ} {δ c₀ B φ₀ M θ : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (hM0 : 0 ≤ M) (hθ : 0 < θ) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (gr : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, AveragedOn C N p R δ c₀ B φ₀ M (Real.exp (-(θ * (C.period p : ℕ))))) :
    PhysicalPeriodGap C (averagedRate R δ c₀ θ) := by
  haveI := C.probability; haveI := C.invariantHaar
  set L := boxRate R (healRate δ c₀) with hL
  have L0 : 0 < L := boxRate_pos R (healRate_pos hδ hc1)
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [gr, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4), hper.eventually (averagedError_small R (M / B) hδ hc1 hθ)]
    with p gr hR sm
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := hR
  refine gr.mono fun N hN hβ => ?_
  obtain ⟨s, hs⟩ := even p
  have s0 : 0 < s := by omega
  have n0 := (C.denominator N).pos
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = s * C.denominator N := ⟨s * C.denominator N - 1, Nat.sub_add_cancel (Nat.mul_pos s0 n0)⟩
  have hl : (side C N p).val = 2 * (m + 1) := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [hm, PNat.mul_coe, hs, mul_assoc]
  set P : ℝ := ((C.period p : ℕ) : ℝ) with hP
  have sP : (s : ℝ) = P / 2 := by rw [hP, hs]; push_cast; ring
  set η := averagedError (C.period p) R δ c₀ (M / B) (Real.exp (-(θ * P))) s with hη
  set r := averagedRate R δ c₀ θ with hr
  have r0 : 0 < r := averagedRate_pos R hδ hc1 hθ
  set x := Real.exp (-(r * P)) with hx
  have x0 : 0 < x := Real.exp_pos _
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have x1 : x ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ r * P := by positivity
                                               linarith)
  have hηx : 4 * η ≤ x := by
    have x1' : Real.exp (-(L / 4 * P)) ≤ x := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) P0))
    have x2' : Real.exp (-(θ / 2 * P)) ≤ x := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) P0))
    have e : Real.exp (-(L * s)) = Real.exp (-(L / 4 * P)) * Real.exp (-(L / 4 * P)) := by rw [← Real.exp_add, sP]; congr 1; ring
    have e' : Real.exp (-(θ * P)) = Real.exp (-(θ / 2 * P)) * Real.exp (-(θ / 2 * P)) := by rw [← Real.exp_add]; congr 1; ring
    have sw : (sweeps R s : ℝ) ≤ P := by
      have h1 : sweeps R s ≤ s := Nat.div_le_self _ _
      have h2 : (sweeps R s : ℝ) ≤ s := by exact_mod_cast h1
      rw [sP] at h2; linarith
    have t2 : 4 * (4 * (P ^ 4 * sweeps R s) * Real.exp (-(θ * P))) ≤ 16 * P ^ 5 * Real.exp (-(θ / 2 * P)) * Real.exp (-(θ / 2 * P)) := by
      rw [e']
      have h1 : P ^ 4 * sweeps R s ≤ P ^ 4 * P := mul_le_mul_of_nonneg_left sw (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * (Real.exp (-(θ / 2 * P)) * Real.exp (-(θ / 2 * P))) by positivity)
      linarith
    have t1 := mul_le_mul_of_nonneg_right sm.1 (Real.exp_pos (-(L / 4 * P))).le
    have t3 := mul_le_mul_of_nonneg_right sm.2 (Real.exp_pos (-(θ / 2 * P))).le
    have eq : 4 * η = 4 * (2 * P ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * P ^ 4 * (M / B)) + 1) * Real.exp (-(L / 4 * P))) *
        Real.exp (-(L / 4 * P)) + 4 * (4 * (P ^ 4 * sweeps R s) * Real.exp (-(θ * P))) := by
      rw [hη]; unfold averagedError; rw [← hL, e, ← hP]; ring
    rw [eq]
    linarith
  have t := partition_le_of_near_product (l := side C N p) C.haar hβ hl (η := η) (by linarith) fun F mF hF => by
    rw [hm]
    exact two_slices_of_averaged hδ hc hc1 hB hφ hM0 small hR hN hs mF hF
  have rx : Real.exp (-(r * C.mesh N)) ^ ((C.period p * C.denominator N : ℕ+) : ℕ) = x := by
    rw [← Real.exp_nat_mul, hx, PNat.mul_coe]
    congr 1
    rw [show C.mesh N = ((C.denominator N : ℕ) : ℝ)⁻¹ from rfl]
    have : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
    push_cast; rw [← hP]; field_simp
  rw [rx]
  have Z0 : 0 ≤ partitionFunction g C.haar (C.beta N p) (fun _ => side C N p) :=
    (YangMills.partitionFunction_pos C.haar hβ _).le
  have q : 1 ≤ (1 + x) * (1 - η) ^ 2 := by nlinarith [mul_nonneg x0.le (sub_nonneg.2 x1), sq_nonneg η, mul_nonneg x0.le (sq_nonneg η)]
  calc partitionFunction g C.haar (C.beta N p) (fun _ => side C N p)
      ≤ (1 + x) * (1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => side C N p) := le_mul_of_one_le_left Z0 q
    _ = (1 + x) * ((1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => side C N p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-- **`LocalDecay` from the averaged criterion**, for one sector of a published family. The criterion is **open**. -/
theorem localDecay_of_averaged (real : Upstream.Realizes C) (h : AveragedCondition C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, c₀, B, φ₀, M, θ, hδ, hc, hc1, hB, hφ, hM, hθ, small, h⟩ := h
  have hm := averagedRate_pos R hδ hc1 hθ
  exact ⟨_, hm, localDecay_of_periodGap real hm (physicalPeriodGap_of_averaged (even_period real) hδ hc hc1 hB hφ hM hθ small h)⟩

/-- **SU(2)**, from the published existence theorem (not verified here) and one **open** clause, the averaged criterion. -/
theorem su2_massGapStrong_of_averaged (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      AveragedCondition C) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => localDecay_of_averaged hC.upstream (openBox B C hC)

/-! ## Special cases -/

/-- **It is enough that the exceptional set becomes improbable in the continuum limit** at each fixed large period, at any speed. -/
theorem averaged_of_vanishing {R : ℕ} {δ c₀ B φ₀ M : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (hM : 0 ≤ M) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (h : ∀ᶠ p : ℕ in atTop, ∀ q : ℝ, 0 < q → ∃ᶠ N : ℕ in atTop, AveragedOn C N p R δ c₀ B φ₀ M q) : AveragedCondition C :=
  ⟨R, δ, c₀, B, φ₀, M, 1, hδ, hc, hc1, hB, hφ, hM, one_pos, small, h.mono fun _ hp => hp _ (Real.exp_pos _)⟩

/-- The graded criterion is the case without exceptions. -/
theorem averaged_of_graded (h : GradedCondition C (whole C)) : AveragedCondition C := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨R, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  have u : 0 < 1 - c₀ := by linarith
  refine averaged_of_vanishing (M := B / (1 - c₀)) hδ hc hc1 hB hφ (by positivity) small ?_
  filter_upwards [h, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4)] with p hp hR q hq
  refine hp.mono fun N hN => ?_
  obtain ⟨r, rough, near, h1, h2⟩ := hN ()
  have ne : ∀ y : Site (C.period p), (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  refine ⟨r, Set.univ, rough, near, MeasurableSet.univ, fun y => ?_, by simpa using hq.le, ?_, ?_⟩
  · rw [← meanR_whole]
    exact h2.mean_le (w := (wholeSector C N p).weight) (fun i => (wholeSector C N p).splits i hR) (fun i => subset_thick _) rough hc1 ne y
  · obtain ⟨k, φ, k0, φ0, k1, k2⟩ := h1
    exact ⟨k, φ, k0, φ0, fun i U V _ _ => k1 i U V, k2⟩
  · obtain ⟨c, c0, c1, c2, c3⟩ := h2
    exact ⟨c, c0, c1, c2, fun y U _ => c3 y U⟩

/-- **No roughness and no healing.** Boxes contract between any two boundary conditions in `G`, with one bound for all of them. Then the
only price is the probability of `Gᶜ`. For the averaged criterion that probability has to be at most `exp (-θ P)`. -/
theorem averagedOn_of_contraction [MeasurableEq g.image] {R : ℕ} {δ q : ℝ} {G : Set (Configuration g (side C N p))} (hG : MeasurableSet G)
    (hq : (wilsonLaw g (side C N p) (C.beta N p) C.haar).real Gᶜ ≤ q)
    {k : Site (C.period p) → Site (C.period p) → Site (C.period p) → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : ∀ i, ∀ U ∈ G, ∀ V ∈ G, 0 < (wholeSector C N p).density U → 0 < (wholeSector C N p).density V → ∃ γ,
      Coupling C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density (ball i R) U V γ ∧
        ∀ z ∈ ball i R, ∫ q, dis (linkCell (C.period p) (C.denominator N)) z q.1 q.2 ∂γ ≤
          ∑ y, k i y z * dis (linkCell (C.period p) (C.denominator N)) y U V)
    (k2 : ∀ z, ∑ i with z ∈ ball i R, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ ball i R}) :
    AveragedOn C N p R δ 0 1 0 0 q := by
  refine ⟨fun _ _ => 0, G, fun _ => ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩, fun _ _ _ _ => rfl, hG, fun _ => by simp, hq,
    ⟨k, fun _ _ _ => 0, k0, fun _ _ _ => le_rfl, fun i U V hU hV wU wV _ => ?_, k2, fun z => by simp⟩,
    ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h, fun _ => by simp, fun y U _ _ => ?_⟩⟩
  · obtain ⟨γ, c, hγ⟩ := k1 i U hU V hV wU wV
    exact ⟨γ, c, fun z hz => (hγ z hz).trans (by simp)⟩
  · have e : ∀ i, heatR C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density (ball i R)
        (fun _ => 0) U = 0 := fun i => by unfold heatR heat; simp
    simp [e]

/-- **A union bound.** If `G` is given by one condition for each cell, the probability of `Gᶜ` is at most `P ^ 4` times the largest
probability that one of them fails. -/
theorem averaged_of_cells {ν : Measure (Configuration g (side C N p))} [IsFiniteMeasure ν]
    {A : Site (C.period p) → Set (Configuration g (side C N p))} {q : ℝ} (h : ∀ y, ν.real (A y)ᶜ ≤ q) :
    ν.real (⋂ y, A y)ᶜ ≤ ((C.period p : ℕ) : ℝ) ^ 4 * q := by
  rw [Set.compl_iInter]
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun y _ => h y).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul, cells_card]; push_cast; rfl

end YangMills.Ultra

#print axioms YangMills.LocalBox.joint_rare
#print axioms YangMills.Ultra.physicalPeriodGap_of_averaged
#print axioms YangMills.Ultra.localDecay_of_averaged
#print axioms YangMills.Ultra.su2_massGapStrong_of_averaged
#print axioms YangMills.Ultra.averaged_of_graded
#print axioms YangMills.Ultra.averaged_of_vanishing
#print axioms YangMills.Ultra.averagedOn_of_contraction
#print axioms YangMills.Ultra.averaged_of_cells
