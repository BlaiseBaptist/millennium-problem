import MassGap.LocalBoxInfluence

/-! # Decay from a box condition when the law has no finite range

`weight_mixing` (`LocalBoxInfluence.lean`) needs a weight with a finite range. The law of a blocked field has only tails that
fall exponentially. Here the influences are weighted with the distance (`TiltBox`), and no range is needed.

* `tilt_decay`: the covariance of `F` and `B` is at most `2 K / (δ L)` times the weighted oscillation of `F` times the mean
  square norm of `B`. `L` is the least weight of a block that touches the cells of `B`.
* `TiltBox.near`: the condition is stable. If the logarithms of two densities differ by a constant and an error `η`, the
  condition passes from one to the other with a loss that tends to `0` with `η`. The constant does not enter. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.VacuumConstant
open MeasureTheory Finset YangMills.LocalBox
open scoped InnerProductSpace ComplexConjugate

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]

/-- The heat bath of block `i` has oscillations bounded through the influences `k`. -/
def Influence (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q) (k : ι → Q → Q → ℝ) : Prop :=
  ∀ i, ∀ f ∈ bounded T X, ∀ a : Q → ℝ, (∀ z, 0 ≤ a z) → Osc cell w f a →
    Osc cell w (heat μ cell w (Λ i) f) fun y => (if y ∈ Λ i then 0 else a y) + ∑ z ∈ Λ i, k i y z * a z

/-- **The box condition with weighted influences.** An influence over the distance `d y z` counts `exp (κ d y z)` times. Only
conditional laws in one block occur, so a constant factor in the density is invisible. -/
def TiltBox (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q) (d : Q → Q → ℝ) (κ δ : ℝ) : Prop :=
  ∃ k : ι → Q → Q → ℝ, (∀ i y z, 0 ≤ k i y z) ∧ Influence μ cell w Λ k ∧
    ∀ z, (∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z) * k i y z) + δ ≤ #{i | z ∈ Λ i}

variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ : ι → Finset Q}

/-- Every weight has the Markov property if the whole boundary may be read. -/
def triv (cell : T → Q) (w : Weight T μ) (D : Finset Q) : Split cell w.toFun D univ where
  inner := w.toFun
  outer _ := 1
  inner_meas := w.meas
  outer_meas := measurable_const
  inner_nonneg := w.nonneg
  outer_nonneg _ := zero_le_one
  inner_bdd := w.bdd
  outer_bdd := ⟨1, fun _ => le_rfl⟩
  eq _ := (mul_one _).symm
  inner_local U V h := by rw [show U = V from funext fun e => h e (mem_univ _)]
  outer_local _ _ _ := rfl

variable (cell w Λ) in
/-- The heat baths of the blocks. -/
def bathOf (i : ι) : Obs w →ₗ[ℂ] Obs w := (triv cell w (Λ i)).map w

theorem bathOf_apply (hw : ∀ U, 0 < w.toFun U) (i : ι) (F : Obs w) (U : T → X) :
    bathOf cell w Λ i F U = heat μ cell w.toFun (Λ i) F.1 U := ((triv cell w (Λ i)).heat_eq F.1 (hw U)).symm

theorem loc : Local (bathOf cell w Λ) (reads cell w) Λ fun _ => univ :=
  local_bath cell w Λ _ (fun _ => subset_univ _) fun i => triv cell w (Λ i)

/-- Changing the cells of `D` costs the oscillations in `D`. -/
theorem glue_osc {w : (T → X) → ℝ} (hw : ∀ U, 0 < w U) {f : (T → X) → ℂ} {a : Q → ℝ} (hf : Osc cell w f a) (D : Finset Q)
    (U V : T → X) : ‖f (glue cell D U V) - f U‖ ≤ ∑ z ∈ D, a z := by
  induction D using Finset.induction_on with
  | empty => rw [show glue cell ∅ U V = U from funext fun e => by simp [glue]]; simp
  | insert z D hz ih =>
    rw [sum_insert hz]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f (glue cell D U V)) _).trans (add_le_add ?_ ih)
    refine hf z _ _ (hw _) (hw _) fun e he => ?_
    simp only [glue, mem_insert, he, false_or]

theorem fiber_integrable (w : Weight T μ) (D : Finset Q) (U : T → X) :
    Integrable (fun V => w.toFun (glue cell D U V)) (Measure.pi fun _ : T => μ) := (triv cell w D).integrable_inner U

theorem fiber_ofReal (w : Weight T μ) (D : Finset Q) (U : T → X) (c : ℂ) :
    Integrable (fun V => c * (w.toFun (glue cell D U V) : ℂ)) (Measure.pi fun _ : T => μ) :=
  (fiber_integrable w D U).ofReal.const_mul c

theorem fiber_pos {w : Weight T μ} (hw : ∀ U, 0 < w.toFun U) (D : Finset Q) (U : T → X) :
    0 < ∫ V, w.toFun (glue cell D U V) ∂(Measure.pi fun _ : T => μ) := by
  rw [integral_pos_iff_support_of_nonneg (fun V => w.nonneg _) (fiber_integrable w D U)]
  rw [show Function.support (fun V => w.toFun (glue cell D U V)) = Set.univ from
    Set.eq_univ_of_forall fun V => (hw _).ne']
  simp

theorem fiber_num {f : (T → X) → ℂ} (hf : f ∈ bounded T X) (w : Weight T μ) (D : Finset Q) (U : T → X) :
    Integrable (fun V => f (glue cell D U V) * (w.toFun (glue cell D U V) : ℂ)) (Measure.pi fun _ : T => μ) :=
  (triv cell w D).integrable_num hf U

/-- The heat bath minus the value, as an integral of the differences. -/
theorem heat_sub (hw : ∀ U, 0 < w.toFun U) {f : (T → X) → ℂ} (hf : f ∈ bounded T X) (D : Finset Q) (U : T → X) :
    heat μ cell w.toFun D f U - f U =
      (∫ V, (f (glue cell D U V) - f U) * (w.toFun (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ)) /
        ((∫ V, w.toFun (glue cell D U V) ∂(Measure.pi fun _ : T => μ) : ℝ) : ℂ) := by
  have h0 := fiber_pos (cell := cell) hw D U
  unfold heat
  rw [if_neg h0.ne', eq_div_iff (Complex.ofReal_ne_zero.2 h0.ne'), sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]
  simp_rw [sub_mul]
  rw [integral_sub (fiber_num hf w D U) (fiber_ofReal w D U _), integral_const_mul,
    integral_complex_ofReal]

theorem heat_near (hw : ∀ U, 0 < w.toFun U) {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a : Q → ℝ}
    (ho : Osc cell w.toFun f a) (D : Finset Q) (U : T → X) : ‖heat μ cell w.toFun D f U - f U‖ ≤ ∑ z ∈ D, a z := by
  have h0 := fiber_pos (cell := cell) hw D U
  rw [heat_sub hw hf, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((fiber_integrable w D U).const_mul _) (Filter.Eventually.of_forall fun V => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg _)]
  exact mul_le_mul_of_nonneg_right (glue_osc hw ho D U V) (w.nonneg _)

/-! ## Decay -/

/-- One average of the heat baths lowers the weighted oscillation. -/
theorem step [Nonempty ι] (hw : ∀ U, 0 < w.toFun U) {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : Influence μ cell w.toFun Λ k) {ψ : Q → ℝ} {δ : ℝ}
    (k2 : ∀ z, (∑ i with z ∈ Λ i, ∑ y, ψ y * k i y z) + δ * ψ z ≤ #{i | z ∈ Λ i} * ψ z) (F : Obs w) {a : Q → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hF : Osc cell w.toFun F a) :
    ∃ a' : Q → ℝ, (∀ z, 0 ≤ a' z) ∧ Osc cell w.toFun (avg (bathOf cell w Λ) F) a' ∧
      ∑ z, ψ z * a' z ≤ (1 - δ / Fintype.card ι) * ∑ z, ψ z * a z := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  let b : ι → Q → ℝ := fun i y => (if y ∈ Λ i then 0 else a y) + ∑ z ∈ Λ i, k i y z * a z
  have b0 : ∀ i y, 0 ≤ b i y := fun i y => add_nonneg (by split_ifs; exacts [le_rfl, ha y])
    (sum_nonneg fun z _ => mul_nonneg (k0 i y z) (ha z))
  refine ⟨fun y => n⁻¹ * ∑ i, b i y, fun y => mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun i _ => b0 i y), ?_, ?_⟩
  · intro y U V hU hV hUV
    have e : ∀ W, avg (bathOf cell w Λ) F W = (Fintype.card ι : ℂ)⁻¹ * ∑ i, heat μ cell w.toFun (Λ i) F.1 W := fun W => by
      rw [avg_apply]
      have : ∀ t : Finset ι, (∑ i ∈ t, bathOf cell w Λ i F : Obs w) W = ∑ i ∈ t, heat μ cell w.toFun (Λ i) F.1 W := fun t => by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert i t hi ih => rw [sum_insert hi, sum_insert hi, ← ih, ← bathOf_apply hw]; rfl
      rw [← this]; rfl
    show ‖avg (bathOf cell w Λ) F U - avg (bathOf cell w Λ) F V‖ ≤ _
    rw [e U, e V, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => k1 i F.1 F.2 a ha hF y U V hU hV hUV)) (inv_nonneg.2 hn.le)
  · have e0 : ∑ y, ψ y * (n⁻¹ * ∑ i, b i y) = n⁻¹ * ∑ i, ∑ y, ψ y * b i y := by
      rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum]; ring
    have e1 : ∀ i, ∑ y, ψ y * b i y = ∑ z, ((if z ∈ Λ i then 0 else ψ z * a z) +
        if z ∈ Λ i then (∑ y, ψ y * k i y z) * a z else 0) := fun i => by
      simp only [b, mul_add, sum_add_distrib, mul_ite, mul_zero]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm, ← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun z _ => by rw [sum_mul]; exact sum_congr rfl fun y _ => by ring
    rw [e0, inv_mul_le_iff₀ hn]
    simp_rw [e1]
    rw [sum_comm, mul_left_comm, mul_sum, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have e2 : ∑ i, ((if z ∈ Λ i then 0 else ψ z * a z) + if z ∈ Λ i then (∑ y, ψ y * k i y z) * a z else 0) =
        ((n - #{i | z ∈ Λ i}) * ψ z + ∑ i with z ∈ Λ i, ∑ y, ψ y * k i y z) * a z := by
      have e3 : ∀ i, (if z ∈ Λ i then 0 else ψ z * a z) = ψ z * a z - if z ∈ Λ i then ψ z * a z else 0 := fun i => by
        split_ifs <;> simp
      rw [sum_add_distrib]
      simp_rw [e3]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, ← sum_filter,
        sum_const, nsmul_eq_mul, ← sum_mul]
      ring
    rw [e2]
    calc _ ≤ ((n - δ) * ψ z) * a z := mul_le_mul_of_nonneg_right (by linarith [k2 z]) (ha z)
      _ = _ := by field_simp

/-- **Decay of the covariance, without a finite range.** -/
theorem tilt_decay [Nonempty ι] [Nonempty Q] (hw : ∀ U, 0 < w.toFun U) {k : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z)
    (k1 : Influence μ cell w.toFun Λ k) {ψ : Q → ℝ} (hψ : ∀ z, 1 ≤ ψ z) {δ : ℝ} (hδ : 0 < δ)
    (k2 : ∀ z, (∑ i with z ∈ Λ i, ∑ y, ψ y * k i y z) + δ * ψ z ≤ #{i | z ∈ Λ i} * ψ z)
    {K L : ℝ} (hK : ∀ z, (#{i | z ∈ Λ i} : ℝ) ≤ K) (hL : 0 < L) {YB : Finset Q}
    (far : ∀ i, ¬ Disjoint (Λ i) YB → ∀ z ∈ Λ i, L ≤ ψ z) {F B : Obs w} (hB : B ∈ reads cell w YB) {a : Q → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hF : Osc cell w.toFun F a) :
    ‖⟪F, B⟫_ℂ - ⟪F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ‖ ≤ 2 * (K / (δ * L)) * (∑ z, ψ z * a z) * ‖B‖ := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have ψ0 : ∀ z, 0 < ψ z := fun z => one_pos.trans_le (hψ z)
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK (Classical.arbitrary Q))
  have hδn : δ ≤ n := by
    let z := Classical.arbitrary Q
    have h1 : 0 ≤ ∑ i with z ∈ Λ i, ∑ y, ψ y * k i y z :=
      sum_nonneg fun i _ => sum_nonneg fun y _ => mul_nonneg (ψ0 y).le (k0 i y z)
    have h2 : δ * ψ z ≤ #{i | z ∈ Λ i} * ψ z := by linarith [k2 z]
    refine (le_of_mul_le_mul_right h2 (ψ0 z)).trans ?_
    rw [hndef]; exact_mod_cast card_le_univ _
  set r : ℝ := 1 - δ / n with hr
  have r0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hn]; exact hδn
  have r1 : r < 1 := by rw [hr]; linarith [div_pos hδ hn]
  set B' : Obs w := B - ⟪Obs.one w, B⟫_ℂ • Obs.one w with hB'
  have nB : ‖B'‖ ≤ 2 * ‖B‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (Obs.one w) B
    rw [Obs.norm_one, one_mul] at h1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Obs.norm_one, mul_one]; linarith
  have perp : ⟪Obs.one w, B'⟫_ℂ = 0 := by
    rw [hB', inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Obs.norm_one]; simp
  have bath1 : ∀ i, bathOf cell w Λ i (Obs.one w) = Obs.one w := fun i =>
    loc.fix i ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)
  -- one sweep
  have sweep : ∀ (F : Obs w) (a : Q → ℝ), (∀ z, 0 ≤ a z) → Osc cell w.toFun F a →
      ‖⟪F, B'⟫_ℂ - ⟪avg (bathOf cell w Λ) F, B'⟫_ℂ‖ ≤ K / (n * L) * (∑ z, ψ z * a z) * ‖B'‖ := fun F a ha hF => by
    have t : ∀ i, ‖⟪F, B'⟫_ℂ - ⟪bathOf cell w Λ i F, B'⟫_ℂ‖ ≤ L⁻¹ * (∑ z ∈ Λ i, ψ z * a z) * ‖B'‖ := fun i => by
      have s0 : 0 ≤ ∑ z ∈ Λ i, ψ z * a z := sum_nonneg fun z _ => mul_nonneg (ψ0 z).le (ha z)
      by_cases hi : Disjoint (Λ i) YB
      · have : bathOf cell w Λ i B' = B' := by
          rw [hB', map_sub, map_smul, bath1, loc.fix i YB B hB hi.symm]
        rw [loc.sym, this, sub_self, norm_zero]; positivity
      · rw [← inner_sub_left]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine Obs.norm_le_of_support w (by positivity) fun U _ => ?_
        have e : (F - bathOf cell w Λ i F : Obs w) U = F U - heat μ cell w.toFun (Λ i) F.1 U := by
          rw [← bathOf_apply hw]; rfl
        rw [e, norm_sub_rev, mul_sum]
        refine (heat_near hw F.2 hF (Λ i) U).trans (sum_le_sum fun z hz => ?_)
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (ha z) ?_
        rw [inv_mul_eq_div, one_le_div hL]
        exact far i hi z hz
    have e : ⟪F, B'⟫_ℂ - ⟪avg (bathOf cell w Λ) F, B'⟫_ℂ =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, (⟪F, B'⟫_ℂ - ⟪bathOf cell w Λ i F, B'⟫_ℂ) := by
      have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [avg_apply, inner_smul_left, sum_inner, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hc, map_inv₀, Complex.conj_natCast]
    rw [e, norm_mul, norm_inv, Complex.norm_natCast]
    calc _ ≤ n⁻¹ * ∑ i, L⁻¹ * (∑ z ∈ Λ i, ψ z * a z) * ‖B'‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => t i)) (inv_nonneg.2 hn.le)
      _ = n⁻¹ * L⁻¹ * (∑ i, ∑ z ∈ Λ i, ψ z * a z) * ‖B'‖ := by rw [← sum_mul, ← mul_sum]; ring
      _ ≤ n⁻¹ * L⁻¹ * (K * ∑ z, ψ z * a z) * ‖B'‖ := by
          gcongr
          have : ∀ i, ∑ z ∈ Λ i, ψ z * a z = ∑ z, if z ∈ Λ i then ψ z * a z else 0 := fun i => by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          simp_rw [this]
          rw [sum_comm, mul_sum]
          refine sum_le_sum fun z _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hK z) (mul_nonneg (ψ0 z).le (ha z))
      _ = _ := by field_simp
  -- all sweeps
  have all : ∀ (m : ℕ) (F : Obs w) (a : Q → ℝ), (∀ z, 0 ≤ a z) → Osc cell w.toFun F a →
      ‖⟪F, B'⟫_ℂ‖ ≤ (K / (δ * L) + r ^ m) * (∑ z, ψ z * a z) * ‖B'‖ := fun m => by
    induction m with
    | zero =>
      intro F a ha hF
      haveI : Nonempty X := μ.nonempty_of_neZero
      let U0 : T → X := fun _ => Classical.arbitrary X
      have e : ⟪F, B'⟫_ℂ = ⟪F - F U0 • Obs.one w, B'⟫_ℂ := by rw [inner_sub_left, inner_smul_left, perp, mul_zero, sub_zero]
      have s0 : 0 ≤ ∑ z, ψ z * a z := sum_nonneg fun z _ => mul_nonneg (ψ0 z).le (ha z)
      rw [e]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : ‖F - F U0 • Obs.one w‖ ≤ ∑ z, ψ z * a z := by
        refine Obs.norm_le_of_support w s0 fun U _ => ?_
        have e1 : (F - F U0 • Obs.one w : Obs w) U = F (glue cell univ U0 U) - F U0 := by
          rw [show glue cell univ U0 U = U from funext fun e => by simp [glue]]
          show F U - F U0 * 1 = _
          rw [mul_one]
        rw [e1]
        exact (glue_osc hw hF univ U0 U).trans (sum_le_sum fun z _ => le_mul_of_one_le_left (ha z) (hψ z))
      refine this.trans (le_mul_of_one_le_left s0 ?_)
      rw [pow_zero]; linarith [show 0 ≤ K / (δ * L) by positivity]
    | succ m ih =>
      intro F a ha hF
      obtain ⟨a', a0', o', s'⟩ := step hw k0 k1 k2 F ha hF
      have h1 := sweep F a ha hF
      have h2 := ih _ a' a0' o'
      have h3 : ‖⟪F, B'⟫_ℂ‖ ≤ ‖⟪F, B'⟫_ℂ - ⟪avg (bathOf cell w Λ) F, B'⟫_ℂ‖ + ‖⟪avg (bathOf cell w Λ) F, B'⟫_ℂ‖ := by
        simpa using norm_add_le (⟪F, B'⟫_ℂ - ⟪avg (bathOf cell w Λ) F, B'⟫_ℂ) ⟪avg (bathOf cell w Λ) F, B'⟫_ℂ
      refine h3.trans ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left s' (by positivity)) (norm_nonneg _)))).trans (le_of_eq ?_))
      have : K / (n * L) = K / (δ * L) * (δ / n) := by field_simp
      rw [this, pow_succ, ← hndef, ← hr, show δ / n = 1 - r by rw [hr]; ring]
      ring
  have lim : ‖⟪F, B'⟫_ℂ‖ ≤ K / (δ * L) * (∑ z, ψ z * a z) * ‖B'‖ := by
    refine ge_of_tendsto' (f := fun m : ℕ => (K / (δ * L) + r ^ m) * (∑ z, ψ z * a z) * ‖B'‖) (x := Filter.atTop) ?_
      fun m => all m F a ha hF
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_add (K / (δ * L))).mul_const (∑ z, ψ z * a z)).mul_const ‖B'‖
    simpa using this
  have e : ⟪F, B⟫_ℂ - ⟪F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ = ⟪F, B'⟫_ℂ := by
    rw [hB', inner_sub_right, inner_smul_right]; ring
  have s0 : 0 ≤ ∑ z, ψ z * a z := sum_nonneg fun z _ => mul_nonneg (ψ0 z).le (ha z)
  rw [e]
  refine lim.trans ((mul_le_mul_of_nonneg_left nB (by positivity)).trans (le_of_eq (by ring)))

/-! ## Stability -/

/-- Two densities with logarithms that differ by a constant and an error `η`. **The constant is free.** -/
def LogNear (w w' : (T → X) → ℝ) (η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U, Real.exp (-η) * w' U ≤ c * w U ∧ c * w U ≤ Real.exp η * w' U

theorem heat_logNear {w w' : Weight T μ} (hw : ∀ U, 0 < w.toFun U) (hw' : ∀ U, 0 < w'.toFun U) {η : ℝ}
    (near : LogNear w.toFun w'.toFun η) {f : (T → X) → ℂ} (hf : f ∈ bounded T X) {a : Q → ℝ}
    (ho : Osc cell w'.toFun f a) (D : Finset Q) (U : T → X) :
    ‖heat μ cell w.toFun D f U - heat μ cell w'.toFun D f U‖ ≤ (Real.exp (2 * η) - 1) * ∑ z ∈ D, a z := by
  obtain ⟨c, hc, near⟩ := near
  set P := Measure.pi fun _ : T => μ
  have h0 := fiber_pos (cell := cell) hw D U
  have h0' := fiber_pos (cell := cell) hw' D U
  set Z := ∫ V, w.toFun (glue cell D U V) ∂P with hZ
  set Z' := ∫ V, w'.toFun (glue cell D U V) ∂P with hZ'
  have i := fiber_integrable (cell := cell) w D U
  have i' := fiber_integrable (cell := cell) w' D U
  have z1 : Real.exp (-η) * Z' ≤ c * Z := by
    rw [hZ, hZ', ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (i'.const_mul _) (i.const_mul _) fun V => (near _).1
  have z2 : c * Z ≤ Real.exp η * Z' := by
    rw [hZ, hZ', ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (i.const_mul _) (i'.const_mul _) fun V => (near _).2
  have hm := (measurable_glue cell D).comp (measurable_prodMk_left (x := U))
  -- the densities
  have dens : ∀ V, |w.toFun (glue cell D U V) / Z - w'.toFun (glue cell D U V) / Z'| ≤
      (Real.exp (2 * η) - 1) * (w'.toFun (glue cell D U V) / Z') := fun V => by
    set x := w.toFun (glue cell D U V)
    set y := w'.toFun (glue cell D U V)
    have hx : 0 < x := hw _
    have hy : 0 < y := hw' _
    obtain ⟨n1, n2⟩ : Real.exp (-η) * y ≤ c * x ∧ c * x ≤ Real.exp η * y := near _
    have e : x / Z = (c * x) / (c * Z) := by field_simp
    have ep := Real.exp_pos η
    have em := Real.exp_pos (-η)
    have ee : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [← Real.exp_add]; ring_nf
    have up : x / Z ≤ Real.exp (2 * η) * (y / Z') := by
      rw [e]
      calc _ ≤ (Real.exp η * y) / (Real.exp (-η) * Z') := by gcongr
        _ = Real.exp (2 * η) * (y / Z') * (1 / (Real.exp η * Real.exp (-η))) := by rw [e2]; field_simp
        _ = _ := by rw [ee]; ring
    have lo : Real.exp (-(2 * η)) * (y / Z') ≤ x / Z := by
      rw [e]
      have e3 : Real.exp (-(2 * η)) = Real.exp (-η) * Real.exp (-η) := by rw [← Real.exp_add]; ring_nf
      calc _ = (Real.exp (-η) * y) / (Real.exp η * Z') * (Real.exp η * Real.exp (-η)) := by rw [e3]; field_simp
        _ = (Real.exp (-η) * y) / (Real.exp η * Z') := by rw [ee, mul_one]
        _ ≤ _ := by gcongr
    have q0 : 0 < y / Z' := by positivity
    have e4 : Real.exp (2 * η) * Real.exp (-(2 * η)) = 1 := by rw [← Real.exp_add]; simp
    have am : 2 ≤ Real.exp (2 * η) + Real.exp (-(2 * η)) := by
      nlinarith [sq_nonneg (Real.exp (2 * η) - 1), Real.exp_pos (2 * η), Real.exp_pos (-(2 * η))]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have c1 : ∀ {v : Weight T μ} {S : ℝ}, 0 < S → Integrable (fun V => (f (glue cell D U V) - f U) *
      ((v.toFun (glue cell D U V) / S : ℝ) : ℂ)) P := fun {v S} hS => by
    have h := (((fiber_num (cell := cell) hf v D U).sub (fiber_ofReal (cell := cell) v D U (f U)))).div_const (S : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun V => ?_)
    simp only [Pi.sub_apply]; push_cast; ring
  have e1 : ∀ {v : Weight T μ}, (∀ U, 0 < v.toFun U) → heat μ cell v.toFun D f U - f U = ∫ V, (f (glue cell D U V) - f U) *
      ((v.toFun (glue cell D U V) / (∫ V, v.toFun (glue cell D U V) ∂P) : ℝ) : ℂ) ∂P := fun {v} hv => by
    rw [heat_sub hv hf, ← integral_div]
    congr 1; funext V; push_cast; ring
  have e2 : heat μ cell w.toFun D f U - heat μ cell w'.toFun D f U = ∫ V, (f (glue cell D U V) - f U) *
      ((w.toFun (glue cell D U V) / Z - w'.toFun (glue cell D U V) / Z' : ℝ) : ℂ) ∂P := by
    rw [← sub_sub_sub_cancel_right _ _ (f U), e1 hw, e1 hw', ← integral_sub (c1 h0) (c1 h0')]
    congr 1; funext V; push_cast; ring
  rw [e2]
  refine (norm_integral_le_of_norm_le ((i'.div_const Z').const_mul ((∑ z ∈ D, a z) * (Real.exp (2 * η) - 1)))
    (Filter.Eventually.of_forall fun V => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (glue_osc hw' ho D U V) (dens V) (abs_nonneg _) ((norm_nonneg _).trans (glue_osc hw' ho D U V))
  · rw [integral_const_mul, integral_div, div_self h0'.ne']; ring

/-- **The box condition passes from the limit density to near ones**, with half the margin. How near depends on the torus. -/
theorem TiltBox.near {w' : Weight T μ} (hw' : ∀ U, 0 < w'.toFun U) {d : Q → Q → ℝ} {κ δ : ℝ} (hδ : 0 < δ)
    (box : TiltBox μ cell w'.toFun Λ d κ δ) : ∃ η : ℝ, 0 < η ∧ ∀ w : Weight T μ, (∀ U, 0 < w.toFun U) →
      LogNear w.toFun w'.toFun η → TiltBox μ cell w.toFun Λ d κ (δ / 2) := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := box
  set S : ℝ := 1 + ∑ z : Q, ∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z) with hS
  have S1 : 1 ≤ S := le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have S0 : 0 < S := one_pos.trans_le S1
  have q0 : 0 < δ / (4 * S) := by positivity
  refine ⟨Real.log (1 + δ / (4 * S)) / 2, by have := Real.log_pos (show 1 < 1 + δ / (4 * S) by linarith); positivity,
    fun w hw near => ?_⟩
  set η := Real.log (1 + δ / (4 * S)) / 2 with hη
  have eη : Real.exp (2 * η) - 1 = δ / (4 * S) := by
    rw [hη, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (by linarith)]; ring
  refine ⟨fun i y z => k i y z + 2 * (δ / (4 * S)), fun i y z => add_nonneg (k0 i y z) (by positivity), ?_, fun z => ?_⟩
  · intro i f hf a ha ho y U V _ _ hUV
    have ho' : Osc cell w'.toFun f a := fun y U V _ _ h => ho y U V (hw U) (hw V) h
    have a1 := heat_logNear (cell := cell) hw hw' near hf ho' (Λ i) U
    have a2 := heat_logNear (cell := cell) hw hw' near hf ho' (Λ i) V
    have a3 := k1 i f hf a ha ho' y U V (hw' U) (hw' V) hUV
    rw [eη] at a1 a2
    simp only [add_mul, sum_add_distrib, ← mul_sum] at a3 ⊢
    set u := heat μ cell w.toFun (Λ i) f U
    set v := heat μ cell w.toFun (Λ i) f V
    set u' := heat μ cell w'.toFun (Λ i) f U
    set v' := heat μ cell w'.toFun (Λ i) f V
    have : ‖u - v‖ ≤ ‖u - u'‖ + ‖u' - v'‖ + ‖v - v'‖ := by
      calc ‖u - v‖ = ‖(u - u') + (u' - v') - (v - v')‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  · have e : ∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z) * (k i y z + 2 * (δ / (4 * S))) =
        ∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z) * k i y z +
          (∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z)) * (2 * (δ / (4 * S))) := by
      simp_rw [mul_add, sum_add_distrib, sum_mul]
    have h1 : ∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z) ≤ S := by
      refine (single_le_sum (f := fun z => ∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z))
        (fun z _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (mem_univ z)).trans ?_
      rw [hS]; linarith
    have h2 : (∑ i with z ∈ Λ i, ∑ y, Real.exp (κ * d y z)) * (2 * (δ / (4 * S))) ≤ δ / 2 := by
      calc _ ≤ S * (2 * (δ / (4 * S))) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp; ring
    rw [e]; linarith [k2 z]

/-! ## Sanity check -/

/-- For independent cells the condition holds with margin `1`, at every rate. -/
theorem tiltBox_free (hcov : ∀ z, ∃ i, z ∈ Λ i) (d : Q → Q → ℝ) (κ : ℝ) :
    TiltBox μ cell (fun _ : T → X => (1 : ℝ)) Λ d κ 1 := by
  obtain ⟨k, k0, k1, k2⟩ := blockContracts_free (μ := μ) (cell := cell) hcov
  refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, fun i f hf a ha ho y U V hU hV hUV => ?_, fun z => ?_⟩
  · have e : ∀ W : T → X, heat μ cell (fun _ => (1 : ℝ)) (Λ i) f W =
        ∫ V, f (glue cell (Λ i) W V) ∂(Measure.pi fun _ : T => μ) := fun W => by unfold heat; simp
    obtain ⟨hm, C, hC⟩ := hf
    have hint : ∀ W : T → X, Integrable (fun V => f (glue cell (Λ i) W V)) (Measure.pi fun _ : T => μ) := fun W =>
      Integrable.of_bound (hm.comp (Split.meas_glue W)).aestronglyMeasurable C (Filter.Eventually.of_forall fun V => hC _)
    rw [e, e, ← integral_sub (hint U) (hint V)]
    have hb : ∀ W, ‖f (glue cell (Λ i) U W) - f (glue cell (Λ i) V W)‖ ≤ if y ∈ Λ i then 0 else a y := fun W => by
      split_ifs with hy
      · have : glue cell (Λ i) U W = glue cell (Λ i) V W := by
          funext e; by_cases he : cell e ∈ Λ i
          · simp [glue, he]
          · simp only [glue, if_neg he]; exact hUV e fun h => he (h ▸ hy)
        rw [this, sub_self, norm_zero]
      · exact ho y _ _ one_pos one_pos fun e he => by
          by_cases h : cell e ∈ Λ i <;> simp [glue, h, hUV e he]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hb)).trans ?_
    simp
  · obtain ⟨i, hi⟩ := hcov z
    simp only [mul_zero, sum_const_zero, zero_add]
    exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩

end YangMills.VacuumConstant
