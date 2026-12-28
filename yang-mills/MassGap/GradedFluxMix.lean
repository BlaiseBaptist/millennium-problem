import MassGap.GradedTorus
import MassGap.RefereeExcursion
import MassGap.FluxSectorsDecay
import MassGap.ClusterSlab

/-! # The graded criterion without the maximum of the roughness, and comparison of two sectors

`graded_relaxes` gives relaxation with a constant that contains the maximum of the roughness on the torus. For several sectors
one needs explicit constants. They come from two facts.

* `graded_osc`: the bound for a **pair** of configurations is linear in the roughness of the two, with explicit coefficients.
* `Heals.mean_le`: the mean of the roughness is at most `B / (1 - c₀)`.

So the iterated heat bath of a bounded observable, at **one** configuration `o` of moderate roughness, is close to the mean
(`graded_center`): average the second configuration over the sector. No core and no maximum appear.
`graded_means_agree`: hence local means agree between two sectors with the same local rule, if each has one configuration of
moderate roughness and these two agree on a large cube. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

section Abstract
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {h : Q → (T → X) → ℝ}
  {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} (e : Front Λ Λ' J touch reach)

/-- **The bound for a pair**, with explicit coefficients. The proof is that of `graded_relaxes`. -/
theorem graded_osc [MeasurableEq X] [Nonempty ι]
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    (rough : ∀ y, Rough (h y)) {B δ φ₀ c₀ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (blind : ∀ y i, i ∉ touch y → ∀ W W' : T → X, (∀ d, cell d ∉ Λ i → W d = W' d) → h y W = h y W')
    (h1 : GradedContracts μ cell w.toFun Λ Λ' J h δ φ₀) (h2 : Heals μ cell w.toFun Λ touch reach h B c₀)
    (cov : ∀ z, ∃ i, z ∈ Λ i) (ne : ∀ y, (touch y).Nonempty)
    (hσ : (1 - c₀) / 2 ≤ 1 - e.lift * e.κ * c₀ - e.ε) (hW : 0 < e.W) (hl : 1 ≤ e.lift)
    (small : 16 * (e.lift * e.κ * e.W) * B * φ₀ ≤ (1 - c₀) * δ) (f : Obs w) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hf : ∀ U, ‖f U‖ ≤ b₀) (m : ℕ) : ∃ a β : Q → ℝ, (∀ z, 0 ≤ a z) ∧ (∀ y, 0 ≤ β y) ∧
      (∀ U V, 0 < w.toFun U → 0 < w.toFun V →
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
          ∑ z, a z + ∑ y, β y * (h y U + h y V)) ∧
      ∑ z, a z ≤ 2 * b₀ * Fintype.card Q * Real.exp (-(healRate δ c₀ / Fintype.card ι)) ^ m ∧
      B * ∑ y, β y ≤ 2 * b₀ * Fintype.card Q * Real.exp (-(healRate δ c₀ / Fintype.card ι)) ^ m := by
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
        ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤ e.D cell h a b U V) ∧
      ∑ z, a z + lam * ∑ y, b y ≤ (∑ _z : Q, 2 * b₀) * Real.exp (-(ε / n)) ^ m := by
    induction m with
    | zero =>
      refine ⟨fun _ => 2 * b₀, fun _ => 0, fun _ => by positivity, fun _ => le_rfl, fun U V _ _ => ?_, by simp⟩
      unfold Front.D
      simp only [zero_mul, sum_const_zero, add_zero, pow_zero, Module.End.one_apply]
      by_cases hUV : U = V
      · rw [hUV, sub_self, norm_zero]
        exact sum_nonneg fun z _ => mul_nonneg (by positivity) dis_nonneg
      · obtain ⟨d, hd⟩ := Function.ne_iff.1 hUV
        have a1 := single_le_sum (f := fun z => 2 * b₀ * dis cell z U V)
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
  obtain ⟨a, b, a0, b0, osc, tot⟩ := key
  have eF : (∑ _z : Q, 2 * b₀) = 2 * b₀ * Fintype.card Q := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [eF] at tot
  have Sa0 : 0 ≤ ∑ z, a z := sum_nonneg fun z _ => a0 z
  have Sb0 : 0 ≤ ∑ z, b z := sum_nonneg fun z _ => b0 z
  have Fu : ∀ y, e.F y univ ≤ e.W := fun y => (e.sum_le y univ).trans (e.sum y)
  refine ⟨a, fun y => b y * e.W, a0, fun y => mul_nonneg (b0 y) hW.le, fun U V hU hV => (osc U V hU hV).trans ?_, ?_, ?_⟩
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

theorem Weight.norm_mean_le_meanR (w : Weight T μ) {F : (T → X) → ℂ} {G : (T → X) → ℝ}
    (hG : Integrable (fun U => G U * w.toFun U) (Measure.pi fun _ : T => μ))
    (h : ∀ U, 0 < w.toFun U → ‖F U‖ ≤ G U) : ‖w.mean F‖ ≤ w.meanR G := by
  rw [w.meanR_eq]
  unfold Weight.mean
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg w.pos.le]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall fun U => ?_)) w.pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg U)]
  rcases (w.nonneg U).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_right (h U h0) h0.le

/-- **The mean is close to the value at one configuration of moderate roughness.** -/
theorem center_of_osc [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    (rough : ∀ y, Rough (h y)) {B c₀ E L : ℝ} (hB : 0 < B) (hc1 : c₀ < 1) (ne : ∀ y, (touch y).Nonempty)
    (h2 : Heals μ cell w.toFun Λ touch reach h B c₀) (f : Obs w) (m : ℕ) {a β : Q → ℝ} (β0 : ∀ y, 0 ≤ β y)
    (osc : ∀ U V, 0 < w.toFun U → 0 < w.toFun V →
      ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
        ∑ z, a z + ∑ y, β y * (h y U + h y V)) (ha : ∑ z, a z ≤ E) (hb : B * ∑ y, β y ≤ E) {o : T → X}
    (ho : 0 < w.toFun o) (hL : 0 ≤ L) (calm : ∀ y, h y o ≤ L) :
    ‖w.mean f - ((avg fun i => (s i).map w) ^ m) f o‖ ≤ E * (1 + L / B + 1 / (1 - c₀)) := by
  have u : 0 < 1 - c₀ := by linarith
  set g := ((avg fun i => (s i).map w) ^ m) f with hg
  have int : ∀ y, Integrable (fun U => h y U * w.toFun U) (Measure.pi fun _ : T => μ) := fun y => by
    obtain ⟨H, hH⟩ := (rough y).abs_le; exact w.intR (rough y).meas hH
  have Sβ : 0 ≤ ∑ y, β y := sum_nonneg fun y _ => β0 y
  set c : ℝ := ∑ z, a z + ∑ y, β y * h y o with hc
  have ex : ∀ U, (c + ∑ y, β y * h y U) * w.toFun U = c * w.toFun U + ∑ y, β y * (h y U * w.toFun U) := fun U => by
    rw [add_mul, sum_mul]; congr 1; exact sum_congr rfl fun y _ => by ring
  have i1 : Integrable (fun U => (c + ∑ y, β y * h y U) * w.toFun U) (Measure.pi fun _ : T => μ) := by
    simp_rw [ex]
    exact (w.integrable_self.const_mul c).add (integrable_finsetSum _ fun y _ => (int y).const_mul _)
  have e1 : w.meanR (fun U => c + ∑ y, β y * h y U) = c + ∑ y, β y * w.meanR (h y) := by
    rw [w.meanR_eq]
    simp_rw [ex]
    rw [integral_add (w.integrable_self.const_mul c) (integrable_finsetSum _ fun y _ => (int y).const_mul _),
      integral_const_mul, integral_finsetSum _ fun y _ => (int y).const_mul _, add_div, mul_div_assoc,
      div_self w.pos.ne', mul_one, sum_div]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, w.meanR_eq, mul_div_assoc]
  rw [← (mean_pow_avg s hsub f m).2, ← w.mean_sub_const g.2]
  refine (w.norm_mean_le_meanR i1 fun U hU => (osc U o hU ho).trans (le_of_eq ?_)).trans ?_
  · rw [hc]
    simp only [mul_add, sum_add_distrib]
    ring
  · rw [e1, hc]
    have b1 : ∑ y, β y * h y o ≤ (∑ y, β y) * L := by
      rw [sum_mul]; exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (calm y) (β0 y)
    have b2 : ∑ y, β y * w.meanR (h y) ≤ (∑ y, β y) * (B / (1 - c₀)) := by
      rw [sum_mul]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h2.mean_le s hsub rough hc1 ne y) (β0 y)
    have b3 : ∑ y, β y ≤ E / B := by rw [le_div_iff₀ hB]; linarith
    have b4 := mul_le_mul_of_nonneg_right b3 (add_nonneg hL (div_nonneg hB.le u.le))
    have b5 : E / B * (L + B / (1 - c₀)) = E * (L / B + 1 / (1 - c₀)) := by field_simp
    rw [b5] at b4
    linarith

end Abstract

/-! ## On the torus -/

section Torus
variable {P : ℕ+} {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {cell : T → Site P}

/-- The constants of `front`, as `graded_osc` needs them. The computation is that of `graded_torus`. -/
theorem front_small {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ)) {B δ φ₀ c₀ : ℝ} (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ) :
    (1 - c₀) / 2 ≤ 1 - (front P R hP hc hc1).lift * (front P R hP hc hc1).κ * c₀ - (front P R hP hc hc1).ε ∧
      0 < (front P R hP hc hc1).W ∧ 1 ≤ (front P R hP hc hc1).lift ∧
      16 * ((front P R hP hc hc1).lift * (front P R hP hc hc1).κ * (front P R hP hc hc1).W) * B * φ₀ ≤ (1 - c₀) * δ := by
  have u : 0 < 1 - c₀ := by linarith
  have W0 := weights_pos R hc1
  have α0 := gentle_pos hc1
  have q0 := Real.exp_pos (1 : ℝ)
  have q2 := Real.exp_one_gt_d9
  let e := front P R hP hc hc1
  -- all the factors with the small power are close to one
  have loss : e.lift * e.κ * Real.exp 1 ^ gentle c₀ ≤ 1 + (1 - c₀) / 8 := by
    show (1 + 16 * Real.exp 1 ^ 2) ^ gentle c₀ * (Real.exp 1 ^ 2) ^ gentle c₀ * Real.exp 1 ^ gentle c₀ ≤ _
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) q0.le]
    have b1 : (1 + 16 * Real.exp 1 ^ 2) * Real.exp 1 ^ 2 * Real.exp 1 ≤ Real.exp 1 ^ 8 := by
      have c1 : (19 : ℝ) ≤ Real.exp 1 ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (a := (2.7 : ℝ)) (by norm_num) (by linarith) 3)
      have c2 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (a := (2.7 : ℝ)) (by norm_num) (by linarith) 2)
      have c3 : 1 + 16 * Real.exp 1 ^ 2 ≤ Real.exp 1 ^ 5 := by
        have : Real.exp 1 ^ 5 = Real.exp 1 ^ 3 * Real.exp 1 ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ Real.exp 1 ^ 2 by positivity)
        linarith
      calc _ ≤ Real.exp 1 ^ 5 * Real.exp 1 ^ 2 * Real.exp 1 := by gcongr
        _ = _ := by ring
    have b2 : Real.exp 1 ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    refine (Real.rpow_le_rpow (by positivity) b1 α0.le).trans ?_
    rw [b2, ← Real.exp_mul]
    have b3 : 8 * gentle c₀ ≤ (1 - c₀) / 16 := by
      unfold gentle
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have b4 := Real.abs_exp_sub_one_le (x := 8 * gentle c₀) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (show 0 < 8 * gentle c₀ by positivity)] at b4
    linarith [(abs_le.1 b4).2]
  have q1 : 1 ≤ Real.exp 1 ^ gentle c₀ := Real.one_le_rpow (Real.one_le_exp zero_le_one) α0.le
  have lk0 : 0 ≤ e.lift * e.κ := mul_nonneg e.lift_nonneg e.κ_nonneg
  have loss' : e.lift * e.κ ≤ 1 + (1 - c₀) / 8 := (le_mul_of_one_le_right lk0 q1).trans loss
  have eε : e.ε = (1 - c₀) / 4 := by
    show 16 * Real.exp 1 * gentle c₀ = _
    unfold gentle; field_simp; norm_num
  have eW : e.W = Real.exp 1 ^ gentle c₀ * weights R c₀ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (1 - c₀) / 2 ≤ 1 - e.lift * e.κ * c₀ - e.ε
    rw [eε]
    have := mul_le_mul_of_nonneg_right loss' hc
    nlinarith
  · show 0 < e.W
    rw [eW]; positivity
  · show 1 ≤ (1 + 16 * Real.exp 1 ^ 2) ^ gentle c₀
    exact Real.one_le_rpow (by nlinarith [sq_nonneg (Real.exp 1)]) α0.le
  · show 16 * (e.lift * e.κ * e.W) * B * φ₀ ≤ (1 - c₀) * δ
    have a1 : e.lift * e.κ * e.W ≤ 3 / 2 * weights R c₀ := by
      rw [eW, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (loss.trans (by linarith)) W0.le
    have a2 : 24 * weights R c₀ * B * φ₀ ≤ (1 - c₀) * δ := by
      have : amplify R c₀ * B * φ₀ = 24 * weights R c₀ * B * φ₀ / (1 - c₀) := by unfold amplify; ring
      rw [this, div_le_iff₀ u] at small
      linarith
    have a3 := mul_le_mul_of_nonneg_right a1 (mul_nonneg hB.le hφ)
    linarith

/-- **At one configuration of moderate roughness, the iterated heat bath is close to the mean**, on a torus. -/
theorem graded_center [MeasurableEq X] {w : Weight T μ} {h : Site P → (T → X) → ℝ} {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ L : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (h1 : GradedContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R))
      (fun i => ball i (R + 2)) h δ φ₀)
    (h2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    (f : Obs w) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hf : ∀ U, ‖f U‖ ≤ b₀) (m : ℕ) {o : T → X} (ho : 0 < w.toFun o) (hL : 0 ≤ L)
    (calm : ∀ y, h y o ≤ L) :
    ‖w.mean f - ((avg fun i => (s i).map w) ^ m) f o‖ ≤
      2 * b₀ * Fintype.card (Site P) * Real.exp (-(healRate δ c₀ / Fintype.card (Site P))) ^ m *
        (1 + L / B + 1 / (1 - c₀)) := by
  obtain ⟨c1, c2, c3, c4⟩ := front_small hP hc hc1 hB hφ small
  have ne : ∀ y : Site P, (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  obtain ⟨a, β, -, β0, osc, ha, hb⟩ := graded_osc (front P R hP hc hc1) s (fun i U hU => (s i).Z_pos (pos i U hU)) rough
    hB hδ hc hc1 (fun y i hi W W' hW => near y W W' fun d hd => hW d fun hd' => hi (mem_ball.2 fun a => by
      have := ball_near (mem_ball_comm.1 hd') (mem_ball_comm.1 hd) a
      omega)) h1 h2 (fun z => ⟨z, mem_ball.2 fun a => by simp [cdist]⟩) ne c1 c2 c3 c4 f hb₀ hf m
  exact center_of_osc (fun i => subset_thick _) s rough hB hc1 ne h2 f m β0 osc ha hb ho hL calm

/-- **Local means agree between two sectors**, from one configuration of moderate roughness in each. These two agree on `Z`. No
core and no path is used. -/
theorem graded_means_agree {w w' : Weight T μ} {R : ℕ}
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (s' : ∀ i : Site P, Split cell w'.toFun (ball i R) (thick (ball i R)))
    (hs : ∀ i, (s i).inner = (s' i).inner) {o o' : T → X} {q : ℕ} (hZo : ∀ e, cell e ∈ ball 0 q → o e = o' e)
    {H : (T → X) → ℂ} (hm : Measurable H) (hH : ∀ U, ‖H U‖ ≤ 1) {Y : Finset (Site P)}
    (hY : ∀ U V : T → X, (∀ e, cell e ∈ Y → U e = V e) → H U = H V) (m : ℕ) {E : ℝ}
    (c : ∀ f : Obs w, (∀ U, ‖f U‖ ≤ 1) →
      ‖w.mean f - ((avg fun i => (s i).map w) ^ (Fintype.card (Site P) * m)) f o‖ ≤ E)
    (c' : ∀ f : Obs w', (∀ U, ‖f U‖ ≤ 1) →
      ‖w'.mean f - ((avg fun i => (s' i).map w') ^ (Fintype.card (Site P) * m)) f o'‖ ≤ E) :
    ‖w.mean H - w'.mean H‖ ≤ 2 * E + 2 * (∑ z ∈ Y, ψfar q z) * Real.exp (growth R * m) := by
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  let f : Obs w := ⟨H, hm, 1, hH⟩
  let f' : Obs w' := ⟨H, hm, 1, hH⟩
  set k := Fintype.card (Site P) * m with hk
  have ψ0 : ∀ z : Site P, 0 ≤ ψfar q z := fun z => sum_nonneg fun _ _ => (Real.exp_pos _).le
  have a1 := c f hH
  have a2 := c' f' hH
  have a3 := cone_value (fun i => subset_thick (ball i R)) s hZo ψ0 (fun z hz => one_le_ψfar hz) (growth_pos R).le
    (step_of_slow ψ0 (ψfar_slow q)) zero_le_one k Y f hY hH
  rw [pow_avg_congr s s' hs k f f' (fun _ => rfl) o'] at a3
  have p1 : (1 + growth R / Fintype.card (Site P)) ^ k ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / Fintype.card (Site P)) ^ (Fintype.card (Site P) * m) := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / Fintype.card (Site P))]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hS : 0 ≤ ∑ z ∈ Y, ψfar q z := sum_nonneg fun z _ => ψ0 z
  have a4 : 2 * 1 * (∑ z ∈ Y, ψfar q z) * (1 + growth R / Fintype.card (Site P)) ^ k ≤
      2 * (∑ z ∈ Y, ψfar q z) * Real.exp (growth R * m) := by
    rw [mul_one]; gcongr
  set x := (avg (fun i => (s i).map w) ^ k) f o
  set x' := (avg (fun i => (s' i).map w') ^ k) f' o'
  calc ‖w.mean H - w'.mean H‖ = ‖(w.mean f - x) + (x - x') - (w'.mean f' - x')‖ := by
        congr 1; show w.mean H - w'.mean H = (w.mean H - x) + (x - x') - (w'.mean H - x'); ring
    _ ≤ ‖w.mean f - x‖ + ‖x - x'‖ + ‖w'.mean f' - x'‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

/-- **Decay between two balls of radius `a` at distance `d`**, from relaxation. The constant grows like the volume of a ball. -/
theorem ball_mixing {w : Weight T μ} {R : ℕ}
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R))) {δ : ℝ} (hδ : 0 < δ) (h : Relaxes w s δ)
    {A B : Obs w} {a t d : ℕ} (ht : 2 * t ≤ (P : ℕ)) (hd : t = 2 * a + d)
    (hA : A ∈ reads cell w (ball 0 a)) (hB : B ∈ reads cell w (ball (timeCell P t) a)) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp δ + (2 * a + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) := by
  have h1 : ∀ z ∈ ball (0 : Site P) a, 1 ≤ ψnear a z := fun z hz => Real.one_le_exp (by
    have h' : (cdist (z timeAxis) 0 : ℝ) ≤ a := by exact_mod_cast mem_ball.1 hz timeAxis
    linarith)
  have hψ : ∀ z : Site P, 0 ≤ ψnear a z := fun z => (Real.exp_pos _).le
  have hsum : ∑ z ∈ ball (timeCell P t) a, ψnear a z ≤ (2 * a + 1) ^ 4 * Real.exp (-d) := by
    have h2 : ∀ z ∈ ball (timeCell P t) a, ψnear a z ≤ Real.exp (-d) := fun z hz => Real.exp_le_exp.2 (by
      have h' : (t : ℝ) ≤ a + cdist (z timeAxis) 0 := by exact_mod_cast far_of_timeSlab ht (ball_timeSlab t a hz)
      have h'' : (t : ℝ) = 2 * a + d := by exact_mod_cast hd
      linarith)
    calc _ ≤ ∑ _z ∈ ball (timeCell P t) a, Real.exp (-(d : ℝ)) := sum_le_sum h2
      _ = #(ball (timeCell P t) a) * Real.exp (-(d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast card_ball (timeCell P t) a) (Real.exp_pos _).le
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card (Site P) : ℝ) with hndef
  set m := sweeps R d with hm
  have key := abstract_mixing (local_bath cell w _ _ (fun i => subset_thick _) s) (Obs.norm_one w)
    (bath_one s fun i => subset_thick _) (Real.exp_pos _) h hψ (growth_pos R).le
    (step_of_slow hψ (ψnear_slow a)) hA hB h1 (Fintype.card (Site P) * m)
  rw [Obs.inner_one, Obs.one_inner, Obs.inner_eq] at key
  obtain ⟨b1, b2⟩ := sweeps_bounds R d hδ
  have e1 : Real.exp (-(δ / n)) ^ (Fintype.card (Site P) * m) = Real.exp (-(δ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e2 : (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ (Fintype.card (Site P) * m) := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e3 : (∑ z ∈ ball (timeCell P t) a, ψnear a z) * (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤
      (2 * a + 1) ^ 4 * Real.exp (-(boxRate R δ * d)) := by
    calc _ ≤ (2 * a + 1) ^ 4 * Real.exp (-d) * Real.exp (growth R * m) :=
          mul_le_mul hsum e2 (by have := growth_pos R; positivity) (by positivity)
      _ = (2 * a + 1) ^ 4 * (Real.exp (-d) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e1, add_mul]
  exact add_le_add b1 e3

end Torus

/-! ## Mixtures -/

/-- `mixture_error` with a bound for the product of the two spreads. One small factor is enough. -/
theorem mixture_error_pair {J : Type*} (A : Finset J) {s mA mB : J → ℝ} {q a b : J → ℂ} {P x : ℂ}
    {e ζ θ B : ℝ} (hs : ∀ j ∈ A, 0 ≤ s j) (hsum : ∑ j ∈ A, s j = 1 - ζ) (h0 : 0 ≤ ζ) (h1 : ζ ≤ e)
    (he : e ≤ 1) (hθ : 0 ≤ θ) (hP : ‖P - ∑ j ∈ A, (s j : ℂ) * q j‖ ≤ e)
    (hxa : ‖x - ∑ j ∈ A, (s j : ℂ) * a j‖ ≤ e) (hxb : ‖x - ∑ j ∈ A, (s j : ℂ) * b j‖ ≤ e)
    (ha : ∀ j ∈ A, ‖a j‖ ^ 2 ≤ mA j) (hb : ∀ j ∈ A, ‖b j‖ ^ 2 ≤ mB j)
    (hab : ∀ i ∈ A, ∀ j ∈ A, ‖a i - a j‖ * ‖b i - b j‖ ≤ θ / 2 * (mA i + mA j + (mB i + mB j)))
    (hA : ∑ j ∈ A, s j * mA j ≤ B) (hB : ∑ j ∈ A, s j * mB j ≤ B) :
    ‖P - conj x * x‖ ≤ ∑ j ∈ A, s j * ‖q j - conj (a j) * b j‖ + e * (4 + 3 * B) + θ * B := by
  set ā := ∑ j ∈ A, (s j : ℂ) * a j with hā
  set b' := ∑ j ∈ A, (s j : ℂ) * b j with hb'
  have he0 : 0 ≤ e := h0.trans h1
  have hs1 : ∑ j ∈ A, s j ≤ 1 := by linarith
  have ns : ∀ j ∈ A, ‖(s j : ℂ)‖ = s j := fun j hj => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hs j hj)]
  have one : ∀ (c : J → ℂ) (m : J → ℝ), (∀ j ∈ A, ‖c j‖ ^ 2 ≤ m j) → ∑ j ∈ A, s j * m j ≤ B →
      ‖∑ j ∈ A, (s j : ℂ) * c j‖ ≤ (1 + B) / 2 := fun c m hc hm => by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ j ∈ A, ‖(s j : ℂ) * c j‖ ≤ (s j + s j * m j) / 2 := fun j hj => by
      rw [norm_mul, ns j hj]
      have h3 : ‖c j‖ ≤ (1 + m j) / 2 := by nlinarith [hc j hj, sq_nonneg (‖c j‖ - 1)]
      calc _ ≤ s j * ((1 + m j) / 2) := mul_le_mul_of_nonneg_left h3 (hs j hj)
        _ = _ := by ring
    refine (sum_le_sum h2).trans ?_
    rw [← sum_div, sum_add_distrib]
    linarith
  have na := one a mA ha hA
  have nb := one b mB hb hB
  have hB0 : 0 ≤ B := (sum_nonneg fun j hj => mul_nonneg (hs j hj)
    ((sq_nonneg _).trans (ha j hj))).trans hA
  have cs : ∀ j ∈ A, ‖conj (a j) * b j‖ ≤ (mA j + mB j) / 2 := fun j hj => by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [ha j hj, hb j hj, sq_nonneg (‖a j‖ - ‖b j‖)]
  -- the four pieces
  set m := ∑ j ∈ A, (s j : ℂ) * (conj (a j) * b j) with hm
  have hmn : ‖m‖ ≤ B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans
      (?_ : ∑ j ∈ A, (s j * mA j + s j * mB j) / 2 ≤ B))
    · rw [norm_mul, ns j hj]
      exact (mul_le_mul_of_nonneg_left (cs j hj) (hs j hj)).trans_eq (by ring)
    · rw [← sum_div, sum_add_distrib]; linarith
  have d2 : ‖∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j)‖ ≤
      ∑ j ∈ A, s j * ‖q j - conj (a j) * b j‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun j hj => by rw [norm_mul, ns j hj])
  have hac : conj ā = ∑ j ∈ A, (s j : ℂ) * conj (a j) := by
    rw [hā, map_sum]; exact sum_congr rfl fun j _ => by rw [map_mul, Complex.conj_ofReal]
  have d3 : ‖((1 - ζ : ℝ) : ℂ) * m - conj ā * b'‖ ≤ θ * B := by
    have id := cov_identity A (fun j => (s j : ℂ)) (fun j => conj (a j)) b
    rw [← hac, ← hm, ← hb', show ∑ j ∈ A, (s j : ℂ) = ((1 - ζ : ℝ) : ℂ) by
      rw [← hsum]; push_cast; rfl] at id
    have h2 : ‖∑ i ∈ A, ∑ j ∈ A, (s i : ℂ) * s j * ((conj (a i) - conj (a j)) * (b i - b j))‖ ≤
        2 * (θ * B) := by
      have t : ∀ i ∈ A, ∀ j ∈ A, ‖(s i : ℂ) * s j * ((conj (a i) - conj (a j)) * (b i - b j))‖ ≤
          θ / 2 * ((s i * mA i + s i * mB i) * s j + s i * (s j * mA j + s j * mB j)) :=
        fun i hi j hj => by
          rw [norm_mul, norm_mul, norm_mul, ns i hi, ns j hj, ← map_sub, RCLike.norm_conj]
          have h3 := hab i hi j hj
          exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg (hs i hi) (hs j hj))).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum (t i hi))).trans ?_)
      simp_rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib]
      have hS0 : 0 ≤ ∑ j ∈ A, s j := sum_nonneg hs
      have hAB0 : 0 ≤ ∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j := add_nonneg
        (sum_nonneg fun j hj => mul_nonneg (hs j hj) ((sq_nonneg _).trans (ha j hj)))
        (sum_nonneg fun j hj => mul_nonneg (hs j hj) ((sq_nonneg _).trans (hb j hj)))
      have h4 : (∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * ∑ j ∈ A, s j ≤ 2 * B := by
        calc _ ≤ (∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * 1 :=
              mul_le_mul_of_nonneg_left hs1 hAB0
          _ ≤ _ := by linarith
      calc _ = θ / 2 * (2 * ((∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * ∑ j ∈ A, s j)) := by ring
        _ ≤ θ / 2 * (2 * (2 * B)) := by gcongr
        _ = _ := by ring
    rw [id, norm_mul, Complex.norm_ofNat] at h2
    linarith
  have d4 : ‖conj ā * b' - conj x * x‖ ≤ e * (2 + B) := by
    have e1 : conj ā * b' - conj x * x = conj (ā - x) * b' + conj x * (b' - x) := by
      rw [map_sub]; ring
    have h2 : ‖ā - x‖ ≤ e := by rw [norm_sub_rev]; exact hxa
    have h3 : ‖b' - x‖ ≤ e := by rw [norm_sub_rev]; exact hxb
    have h4 : ‖x‖ ≤ e + (1 + B) / 2 := by
      calc ‖x‖ = ‖ā - (ā - x)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    calc _ ≤ e * ((1 + B) / 2) + (e + (1 + B) / 2) * e := by gcongr
      _ ≤ _ := by nlinarith
  have e1 : P - conj x * x = (P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) + (ζ : ℂ) * m +
        (((1 - ζ : ℝ) : ℂ) * m - conj ā * b') + (conj ā * b' - conj x * x) := by
    have : ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) = ∑ j ∈ A, (s j : ℂ) * q j - m := by
      rw [hm, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; push_cast; ring
  have d5 : ‖(ζ : ℂ) * m‖ ≤ e * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul h1 hmn (norm_nonneg _) he0
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have t1 := norm_add_le ((P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) + (ζ : ℂ) * m)
    (((1 - ζ : ℝ) : ℂ) * m - conj ā * b')
  have t2 := norm_add_le ((P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j)) ((ζ : ℂ) * m)
  have t3 := norm_add_le (P - ∑ j ∈ A, (s j : ℂ) * q j)
    (∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j))
  nlinarith


end YangMills.LocalBox

#print axioms YangMills.LocalBox.graded_center
#print axioms YangMills.LocalBox.graded_means_agree
#print axioms YangMills.LocalBox.ball_mixing
#print axioms YangMills.LocalBox.mixture_error_pair
