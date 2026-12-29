import MassGap.ClusterSlab
import MassGap.GradedFluxMix
import MassGap.Graded

/-! # The graded criterion bounds joint observables of two far slabs

**The mass gap is not proved.** Decay of correlations usually speaks about products `A * B`. The graded criterion bounds the
iterated heat bath in sup norm at every configuration. So it gives more: a bounded function `H U V` of the two slabs **together** has
nearly the same mean under the joint law as under the product of the two marginals (`joint_mixing`). That is closeness in total
variation. Relaxation in mean square does not give this: independent rings relax, but have too many species.

* `Joint`: a bounded measurable function of two configurations;
* `diag_cone`: finite speed for `U ↦ (avg ^ k) (H U) U`;
* `joint_mixing`: the result on a torus. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

section Abstract
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' : ι → Finset Q}

/-- A measurable function of two configurations with values of norm at most `1`. -/
structure Joint (H : (T → X) → (T → X) → ℂ) : Prop where
  meas : Measurable fun q : (T → X) × (T → X) => H q.1 q.2
  le : ∀ U V, ‖H U V‖ ≤ 1

variable {H : (T → X) → (T → X) → ℂ}

/-- The second argument as an observable. -/
def Joint.obs (j : Joint H) (w : Weight T μ) (U : T → X) : Obs w :=
  ⟨H U, j.meas.comp measurable_prodMk_left, 1, j.le U⟩

theorem Joint.diag_mem (j : Joint H) : (fun U => H U U) ∈ bounded T X :=
  ⟨j.meas.comp (measurable_id.prodMk measurable_id), 1, fun U => j.le U U⟩

/-- Heat bath in the second argument. -/
theorem Joint.bath {D D' : Finset Q} {v : (T → X) → ℝ} (j : Joint H) (s : Split cell v D D') :
    Joint fun U => s.bath μ (H U) := by
  classical
  refine ⟨?_, fun U V => s.bath_le (j.le U) V⟩
  have m1 : Measurable fun q : ((T → X) × (T → X)) × (T → X) =>
      H q.1.1 (glue cell D q.1.2 q.2) * (s.inner (glue cell D q.1.2 q.2) : ℂ) := by
    have g : Measurable fun q : ((T → X) × (T → X)) × (T → X) => glue cell D q.1.2 q.2 :=
      (measurable_glue cell D).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (j.meas.comp ((measurable_fst.comp measurable_fst).prodMk g)).mul
      (Complex.measurable_ofReal.comp (s.inner_meas.comp g))
  have m2 : Measurable fun q : (T → X) × (T → X) => s.num μ (H q.1) q.2 :=
    (m1.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : T => μ)).measurable
  have m3 : Measurable fun q : (T → X) × (T → X) => s.Z μ q.2 := s.measurable_Z.comp measurable_snd
  unfold Split.bath
  exact Measurable.ite (m3 (measurableSet_singleton 0)) j.meas (m2.div (Complex.measurable_ofReal.comp m3))

/-- Resampling a block that the first argument does not read keeps the mean on the diagonal. -/
theorem Joint.diag_bath (j : Joint H) (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (i : ι)
    {A : Finset Q} (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V) (hd : Disjoint A (Λ i)) :
    (w.mean fun U => (s i).bath μ (H U) U) = w.mean fun U => H U U := by
  let g : Obs w := ⟨fun U => H U U, j.diag_mem⟩
  have e : ∀ U, (s i).bath μ (H U) U = (s i).map w g U := fun U => by
    show _ = (s i).bath μ (fun W => H W W) U
    unfold Split.bath
    split_ifs
    · rfl
    · congr 1
      unfold Split.num
      congr 1; funext V
      rw [hA U (glue cell (Λ i) U V) _ fun e he => by simp [glue, disjoint_left.1 hd he]]
  simp_rw [e]
  show w.mean ((s i).map w g) = w.mean g
  rw [← Obs.one_inner, ← Obs.one_inner, ← (s i).map_sym w rfl, bath_one s hsub]

/-- Iterated heat baths in the second argument. -/
theorem Joint.iter [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (k : ℕ) :
    ∀ {H : (T → X) → (T → X) → ℂ} (j : Joint H),
      Joint fun U V => ((avg fun i => (s i).map w) ^ k) (j.obs w U) V := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero => exact fun j => j
  | succ k ih =>
    intro H j
    have e : ∀ U V, ((avg fun i => (s i).map w) ^ (k + 1)) (j.obs w U) V =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, ((avg fun i => (s i).map w) ^ k) ((j.bath (s i)).obs w U) V := fun U V =>
      pow_avg_val s (j.obs w U) k V
    simp_rw [e]
    refine ⟨(Finset.measurable_sum _ fun i _ => (ih (j.bath (s i))).meas).const_mul _, fun U V => ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn, mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => (ih (j.bath (s i))).le U V).trans ?_)
    simp

theorem Weight.mean_sum (w : Weight T μ) {κ : Type*} (t : Finset κ) {F : κ → (T → X) → ℂ} (hF : ∀ i, F i ∈ bounded T X) :
    (w.mean fun U => ∑ i ∈ t, F i U) = ∑ i ∈ t, w.mean (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w.mean_const 0]
  | insert a t ha ih =>
    simp_rw [sum_insert ha]
    have h : (fun U => ∑ i ∈ t, F i U) ∈ bounded T X := by
      have e : (fun U => ∑ i ∈ t, F i U) = ∑ i ∈ t, F i := by funext U; rw [Finset.sum_apply]
      rw [e]; exact (bounded T X).sum_mem fun i _ => hF i
    rw [w.mean_add (hF a) h, ih]

/-- **Finite speed on the diagonal.** The first argument reads `A`, the second reads `Y`. -/
theorem diag_cone [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {ψ : Q → ℝ}
    (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L) (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z)
    {A : Finset Q} (h1 : ∀ z ∈ A, 1 ≤ ψ z) (k : ℕ) :
    ∀ (Y : Finset Q) {H : (T → X) → (T → X) → ℂ} (j : Joint H),
      (∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V) →
      (∀ U V V' : T → X, (∀ e, cell e ∈ Y → V e = V' e) → H U V = H U V') →
      ‖(w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) - w.mean fun U => H U U‖ ≤
        2 * (∑ z ∈ Y, ψ z) * ((1 + L / Fintype.card ι) ^ k - 1) := by
  classical
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  induction k with
  | zero =>
    intro Y H j _ _
    rw [show (w.mean fun U => ((avg fun i => (s i).map w) ^ 0) (j.obs w U) U) = w.mean fun U => H U U from rfl]
    simp
  | succ k ih =>
    intro Y H j hA hY
    set n : ℝ := (Fintype.card ι : ℝ) with hndef
    set c := (1 + L / n) ^ k - 1 with hc
    have hc0 : 0 ≤ c := by
      have : (1 : ℝ) ≤ (1 + L / n) ^ k := one_le_pow₀ (by linarith [div_nonneg hL hn.le])
      linarith
    set Φ := ∑ z ∈ Y, ψ z with hΦ
    have hΦ0 : 0 ≤ Φ := sum_nonneg fun z _ => hψ z
    let t : ι → ℝ := fun i => if Disjoint Y (Λ i) then 0 else ∑ z' ∈ Λ' i, ψ z'
    have ht : ∑ i, t i ≤ L * Φ := by
      calc ∑ i, t i ≤ ∑ i, ∑ z ∈ Y with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            refine sum_le_sum fun i _ => ?_
            by_cases hd : Disjoint Y (Λ i)
            · simp only [t, if_pos hd]
              exact sum_nonneg fun _ _ => sum_nonneg fun z _ => hψ z
            · simp only [t, if_neg hd]
              obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
              exact single_le_sum (f := fun _ => ∑ z' ∈ Λ' i, ψ z')
                (fun _ _ => sum_nonneg fun z _ => hψ z) (mem_filter.2 ⟨hz1, hz2⟩)
        _ = ∑ z ∈ Y, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            simp_rw [sum_filter]; exact sum_comm
        _ ≤ ∑ z ∈ Y, L * ψ z := sum_le_sum fun z _ => hstep z
        _ = _ := by rw [hΦ, mul_sum]
    let m0 := w.mean fun U => H U U
    let a : ι → ℂ := fun i => w.mean fun U => ((avg fun i => (s i).map w) ^ k) ((j.bath (μ := μ) (s i)).obs w U) U
    have term : ∀ i, ‖a i - m0‖ ≤ 2 * (Φ * c + t i * (c + 1)) := fun i => by
      by_cases hd : Disjoint Y (Λ i)
      · have e : ∀ U, (j.bath (s i)).obs w U = j.obs w U := fun U => by
          have f := loc.fix i Y (j.obs w U) (hY U) hd
          exact f
        have := ih Y j hA hY
        simp only [a, e, t, if_pos hd, zero_mul, add_zero]
        exact this.trans_eq (by ring)
      · have ht' : t i = ∑ z' ∈ Λ' i, ψ z' := by simp only [t, if_neg hd]
        have ht0 : 0 ≤ t i := by rw [ht']; exact sum_nonneg fun z _ => hψ z
        have rA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → (s i).bath μ (H U) V = (s i).bath μ (H U') V :=
          fun U U' V h => by rw [show H U = H U' from funext fun W => hA U U' W h]
        have a1 := ih (Y ∪ Λ' i) (j.bath (s i)) rA fun U => (loc.grow i Y (j.obs w U) (hY U) : ∀ V V' : T → X, _ → (s i).bath μ (H U) V = (s i).bath μ (H U) V')
        have a2 : ∑ z ∈ Y ∪ Λ' i, ψ z ≤ Φ + t i := by
          rw [ht', hΦ, ← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun z _ => hψ z)
        have a4 : ‖(w.mean fun U => (s i).bath μ (H U) U) - m0‖ ≤ 2 * t i := by
          by_cases hd' : Disjoint A (Λ i)
          · rw [j.diag_bath hsub s i hA hd', sub_self, norm_zero]; positivity
          · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd'
            have : 1 ≤ t i := by
              rw [ht']
              exact (h1 z hz1).trans (single_le_sum (fun z _ => hψ z) (hsub i hz2))
            have b1 : ‖w.mean fun U => (s i).bath μ (H U) U‖ ≤ 1 := w.norm_mean_le fun U _ => (j.bath (s i)).le U U
            have b2 : ‖m0‖ ≤ 1 := w.norm_mean_le fun U _ => j.le U U
            linarith [norm_sub_le (w.mean fun U => (s i).bath μ (H U) U) m0]
        have a3 := mul_le_mul_of_nonneg_right a2 hc0
        have := norm_sub_le_norm_sub_add_norm_sub (a i) (w.mean fun U => (s i).bath μ (H U) U) m0
        have a1' : ‖a i - w.mean fun U => (s i).bath μ (H U) U‖ ≤ 2 * (∑ z ∈ Y ∪ Λ' i, ψ z) * c := a1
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

end Abstract

section Torus
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- The error in `joint_mixing`. -/
def jointError (P R : ℕ) (δ c₀ : ℝ) (d : ℕ) : ℝ :=
  2 * (P : ℝ) ^ 4 * (Real.exp (healRate δ c₀) * (2 + 2 * (P : ℝ) ^ 4 / (1 - c₀)) + 1) *
    Real.exp (-(boxRate R (healRate δ c₀) * d))

/-- **Two far slabs are nearly independent in total variation**, from the graded criterion. The first argument of `H` reads the slab
at time `0`, the second the slab at time `t`. -/
theorem joint_mixing [MeasurableEq X] {w : Weight T μ} {h : Site P → (T → X) → ℝ} {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (g1 : GradedContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R))
      (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H) {a t d : ℕ} (ht : 2 * t ≤ (P : ℕ)) (hd : t = 2 * a + d)
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ timeSlab P 0 a → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ timeSlab P t a → V e = V' e) → H U V = H U V') :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤ jointError P R δ c₀ d := by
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
  -- the second part: every configuration is close to the mean
  set E := 2 * 1 * n * Real.exp (-(ε / n)) ^ k with hE
  have E0 : 0 ≤ E := by positivity
  let G : (T → X) → ℝ := fun U => ∑ y, h y U
  have rG : Rough G := by
    choose M hM using fun y => (rough y).bdd
    exact ⟨Finset.measurable_sum _ fun y _ => (rough y).meas, fun U => sum_nonneg fun y _ => (rough y).nonneg U,
      ∑ y, M y, fun U => sum_le_sum fun y _ => hM y U⟩
  have ptw : ∀ U, 0 < w.toFun U → ‖w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤
      E * (1 + G U / B + 1 / (1 - c₀)) := fun U hU =>
    graded_center hP s pos rough near hδ hc hc1 hB hφ small g1 g2 (j.obs w U) zero_le_one (j.le U) k hU (rG.nonneg U)
      fun y => single_le_sum (f := fun y => h y U) (fun y _ => (rough y).nonneg U) (mem_univ y)
  have mM : (fun U => w.mean (H U)) ∈ bounded T X := by
    refine ⟨?_, 1, fun U => w.norm_mean_le fun V _ => j.le U V⟩
    have : Measurable fun q : (T → X) × (T → X) => H q.1 q.2 * (w.toFun q.2 : ℂ) :=
      j.meas.mul (Complex.measurable_ofReal.comp (w.meas.comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : T => μ)).measurable.div_const _
  have u : 0 < 1 - c₀ := by linarith
  have intG : Integrable (fun U => G U * w.toFun U) (Measure.pi fun _ : T => μ) := by
    obtain ⟨M, hM⟩ := rG.abs_le; exact w.intR rG.meas hM
  have ne : ∀ y : Site P, (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  have meanG : w.meanR G ≤ n * (B / (1 - c₀)) := by
    have e : w.meanR G = ∑ y, w.meanR (h y) := by
      rw [w.meanR_eq]
      simp_rw [w.meanR_eq, G, sum_mul]
      rw [integral_finsetSum _ fun y _ => by obtain ⟨M, hM⟩ := (rough y).abs_le; exact w.intR (rough y).meas hM, sum_div]
    rw [e]
    refine (sum_le_sum fun y _ => g2.mean_le s (fun i => subset_thick _) rough hc1 ne y).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have q2 : ‖(w.mean fun U => w.mean (H U)) - w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U‖ ≤
      E * (2 + 2 * n / (1 - c₀)) := by
    have e : (w.mean fun U => w.mean (H U)) - (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) =
        w.mean fun U => w.mean (H U) - ((avg fun i => (s i).map w) ^ k) (j.obs w U) U := by
      have := w.mean_add mM ((bounded T X).smul_mem (-1) I.diag_mem)
      have h3 := w.mean_smul (-1) fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← h3]
      refine Eq.trans (Eq.trans ?_ this.symm) (by congr 1; funext U; ring)
      rfl
    rw [e]
    have iC : Integrable (fun U => E * (1 + 1 / (1 - c₀)) * w.toFun U) (Measure.pi fun _ : T => μ) :=
      w.integrable_self.const_mul _
    have split : ∀ U, E * (1 + G U / B + 1 / (1 - c₀)) * w.toFun U =
        E * (1 + 1 / (1 - c₀)) * w.toFun U + E / B * (G U * w.toFun U) := fun U => by field_simp; ring
    have iG : Integrable (fun U => E * (1 + G U / B + 1 / (1 - c₀)) * w.toFun U) (Measure.pi fun _ : T => μ) := by
      simp_rw [split]; exact iC.add (intG.const_mul _)
    refine (w.norm_mean_le_meanR iG ptw).trans ?_
    have v : w.meanR (fun U => E * (1 + G U / B + 1 / (1 - c₀))) = E * (1 + 1 / (1 - c₀)) + E / B * w.meanR G := by
      rw [w.meanR_eq, w.meanR_eq]
      simp_rw [split]
      rw [integral_add iC (intG.const_mul _), integral_const_mul, integral_const_mul, add_div, mul_div_assoc,
        div_self w.pos.ne', mul_one, mul_div_assoc]
    rw [v]
    have v1 : E / B * w.meanR G ≤ E / B * (n * (B / (1 - c₀))) := mul_le_mul_of_nonneg_left meanG (by positivity)
    have v2 : E / B * (n * (B / (1 - c₀))) = E * (n / (1 - c₀)) := by field_simp
    have n1 : (1 : ℝ) ≤ n := by
      rw [hndef]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Site P))
    have v3 : 1 / (1 - c₀) ≤ n / (1 - c₀) := by gcongr
    have v4 : E * (1 + 1 / (1 - c₀)) + E * (n / (1 - c₀)) ≤ E * (2 + 2 * n / (1 - c₀)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ E0
      rw [mul_div_assoc]; linarith
    linarith
  have hEb : E ≤ 2 * (P : ℝ) ^ 4 * (Real.exp ε * Real.exp (-(boxRate R ε * d))) := by
    rw [hE, e1, hcard, mul_one]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  have F0 : 0 ≤ 2 + 2 * n / (1 - c₀) := by positivity
  have q3 := mul_le_mul_of_nonneg_right hEb F0
  have fin := norm_sub_le_norm_sub_add_norm_sub (w.mean fun U => H U U)
    (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))
  rw [norm_sub_rev (w.mean fun U => H U U) (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U),
    norm_sub_rev (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) (w.mean fun U => w.mean (H U))] at fin
  refine fin.trans ((add_le_add q1' (q2.trans q3)).trans (le_of_eq ?_))
  unfold jointError
  rw [← hεdef, hcard]; ring

end Torus
end YangMills.LocalBox

#print axioms YangMills.LocalBox.joint_mixing
