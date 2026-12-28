import YangMills.TrackSC.Ball

/-!
# Track SC (2): the single-link partition function and its logarithm

`Z(a) = ∫ e^{⟨a,u⟩} dσ(u)` equals `g 0 (|a|²)` with `g j t = Σ t^k / (4^k k! (k+j+1)!)` (a Bessel
series). The recurrence `g 0 = 2 g 1 + (t/4) g 2` gives `-1/192 ≤ (log g 0)'' ≤ 0` on `[0, 12]`.
Hence, as a function of `s ∈ S³`, `log Z(r + β s)` is linear up to an error in
`[-(2β|r|)²/384, 0]` (`zeta_split`).
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD

/-- Coefficients of the Bessel series. -/
def bc (j k : ℕ) : ℝ := 1 / (4 ^ k * k.factorial * (k + j + 1).factorial)

theorem bc_pos (j k : ℕ) : 0 < bc j k := by unfold bc; positivity

theorem bc_le (j k : ℕ) : bc j k ≤ 1 / k.factorial := by
  unfold bc
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (k + j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : (0 : ℝ) < k.factorial := by positivity
  nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

def g (j : ℕ) (t : ℝ) : ℝ := ∑' k, bc j k * t ^ k

theorem summable_g (j : ℕ) (t : ℝ) : Summable fun k => bc j k * t ^ k := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (bc_pos j k), div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (bc_le j k) (by positivity)

theorem bc_succ (j k : ℕ) : bc j (k + 1) * (k + 1) = bc (j + 1) k / 4 := by
  unfold bc
  rw [show k + 1 + j + 1 = k + (j + 1) + 1 by ring, Nat.factorial_succ k, pow_succ]
  push_cast; field_simp

theorem hasDerivAt_g (j : ℕ) (t : ℝ) : HasDerivAt (g j) (g (j + 1) t / 4) t := by
  have hu : Summable fun k : ℕ => bc j k * (k * (|t| + 1) ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_g (j + 1) (|t| + 1)).div_const 4).congr fun k => ?_
    have := bc_succ j k
    push_cast
    linear_combination -(|t| + 1) ^ k * this
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k t => bc j k * t ^ k)
    (g' := fun k t => bc j k * (k * t ^ (k - 1))) (t := Metric.ball 0 (|t| + 1)) (y₀ := 0) (y := t)
    hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun k y _ => (hasDerivAt_pow k y).const_mul _)
    (fun k y hy => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bc_pos j k), abs_pow, Nat.abs_cast]
      have := (bc_pos j k).le
      gcongr)
    (Metric.mem_ball_self (by positivity)) (summable_g j 0)
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  refine h.congr_deriv ?_
  rw [(hu.of_norm_bounded_eventually_nat (g := fun k => bc j k * (k * (|t| + 1) ^ (k - 1)))
    (f := fun k => bc j k * (k * t ^ (k - 1))) (Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bc_pos j k), abs_pow, Nat.abs_cast]
      have := (bc_pos j k).le
      gcongr; linarith)).tsum_eq_zero_add]
  unfold g
  rw [← tsum_div_const]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  congr 1; funext k
  have := bc_succ j k
  push_cast
  linear_combination t ^ k * this

theorem g_pos (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < g j t :=
  (summable_g j t).tsum_pos (fun k => mul_nonneg (bc_pos j k).le (pow_nonneg ht k)) 0
    (by simpa using bc_pos j 0)

/-- `g (j+1) ≤ g j / (j+2)`. -/
theorem g_succ_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : (j + 2) * g (j + 1) t ≤ g j t := by
  unfold g
  rw [← tsum_mul_left]
  refine ((summable_g (j + 1) t).mul_left _).tsum_le_tsum (fun k => ?_) (summable_g j t)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht k)
  unfold bc
  rw [show k + (j + 1) + 1 = k + j + 1 + 1 by ring, Nat.factorial_succ (k + j + 1)]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have : (0 : ℝ) < 4 ^ k * k.factorial * (k + j + 1).factorial := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg this.le hk]

/-- Bessel recurrence. -/
theorem g_rec (j : ℕ) (t : ℝ) : g j t = (j + 2) * g (j + 1) t + t / 4 * g (j + 2) t := by
  unfold g
  have h2 : ∑' k, bc (j + 1) k * (k * t ^ k) = t / 4 * ∑' k, bc (j + 2) k * t ^ k := by
    have hs : Summable fun k => bc (j + 1) k * (k * t ^ k) := by
      rw [← summable_nat_add_iff 1]
      refine (((summable_g (j + 2) t).mul_left (t / 4))).congr fun k => ?_
      have := bc_succ (j + 1) k
      push_cast; rw [pow_succ]
      linear_combination -t * t ^ k * this
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    congr 1; funext k
    have := bc_succ (j + 1) k
    push_cast; rw [pow_succ]
    linear_combination t * t ^ k * this
  have hs : Summable fun k => bc (j + 1) k * (k * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine (((summable_g (j + 2) t).mul_left (t / 4))).congr fun k => ?_
    have := bc_succ (j + 1) k
    push_cast; rw [pow_succ]
    linear_combination -t * t ^ k * this
  rw [← h2, ← tsum_mul_left, ← ((summable_g (j + 1) t).mul_left _).tsum_add hs]
  congr 1; funext k
  have : bc j k = (k + j + 2) * bc (j + 1) k := by
    unfold bc
    rw [show k + (j + 1) + 1 = k + j + 1 + 1 by ring, Nat.factorial_succ (k + j + 1)]
    push_cast; field_simp; ring
  rw [this]; ring

/-- `(log g 0)' `. -/
def lg (t : ℝ) : ℝ := g 1 t / (4 * g 0 t)

theorem lg_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lg t ∧ lg t ≤ 1 / 8 := by
  have h0 := g_pos 0 ht
  have h1 := g_pos 1 ht
  have h2 := g_succ_le 0 ht
  norm_num at h2
  unfold lg
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; linarith

theorem hasDerivAt_lg {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt lg ((g 2 t * g 0 t - g 1 t ^ 2) / (16 * g 0 t ^ 2)) t := by
  have h0 := g_pos 0 ht
  refine ((hasDerivAt_g 1 t).div ((hasDerivAt_g 0 t).const_mul 4) (by positivity)).congr_deriv ?_
  norm_num; field_simp; ring

theorem lg_deriv_bounds {t : ℝ} (ht : 0 ≤ t) (h12 : t ≤ 12) :
    -(1 / 192) ≤ (g 2 t * g 0 t - g 1 t ^ 2) / (16 * g 0 t ^ 2) ∧
      (g 2 t * g 0 t - g 1 t ^ 2) / (16 * g 0 t ^ 2) ≤ 0 := by
  have h0 := g_pos 0 ht
  have h1 := g_pos 1 ht
  have h2 := g_pos 2 ht
  have h3 := g_pos 3 ht
  have r0 := g_rec 0 t
  have r1 := g_rec 1 t
  have s1 := g_succ_le 1 ht
  have s2 := g_succ_le 2 ht
  norm_num at r0 r1 s1 s2
  have key : 16 * g 1 t ≤ (48 + t) * g 2 t := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity), r0]
    nlinarith [mul_nonneg ht h2.le, mul_nonneg ht h1.le, mul_nonneg (mul_nonneg ht h2.le) h1.le,
      mul_nonneg (mul_nonneg ht h2.le) h2.le, mul_nonneg (sub_nonneg.2 key) h1.le,
      mul_nonneg (mul_nonneg ht h2.le) (mul_nonneg ht h2.le)]
  · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [r0]
    nlinarith [mul_nonneg (sub_nonneg.2 s1) h2.le, mul_nonneg (sub_nonneg.2 s1) h1.le,
      mul_nonneg (sub_nonneg.2 h12) (mul_nonneg h2.le h2.le)]

theorem lg_antitone : AntitoneOn lg (Set.Icc 0 12) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht => (hasDerivAt_lg ht.1).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hasDerivAt_lg ht.1.le).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_lg ht.1.le).deriv]
  exact (lg_deriv_bounds ht.1.le ht.2.le).2

theorem lg_monotone : MonotoneOn (fun t => lg t + t / 192) (Set.Icc 0 12) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => lg t + t / 192)
      ((g 2 t * g 0 t - g 1 t ^ 2) / (16 * g 0 t ^ 2) + 1 / 192) t := fun t ht =>
    (hasDerivAt_lg ht).add ((hasDerivAt_id' t).div_const 192)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hd t ht.1.le).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t ht.1.le).deriv]
  have := (lg_deriv_bounds ht.1.le ht.2.le).1
  linarith

/-- A function whose derivative has the sign of `x - x₀` is minimal at `x₀`. -/
theorem min_at {f f' : ℝ → ℝ} {a b x₀ x : ℝ} (h0 : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hd : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y)
    (hs : ∀ y ∈ Set.Icc a b, 0 ≤ f' y * (y - x₀)) : f x₀ ≤ f x := by
  rcases lt_trichotomy x x₀ with h | rfl | h
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun y hy => (hd y ⟨hx.1.trans hy.1, hy.2.trans h0.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨hx.1.trans hy.1.le, hy.2.le.trans h0.2⟩)
    have h1 := hs c ⟨hx.1.trans hc.1.le, hc.2.le.trans h0.2⟩
    have h2 : f' c ≤ 0 := by nlinarith [hc.2]
    rw [e, div_nonpos_iff] at h2
    rcases h2 with h2 | h2 <;> linarith
  · exact le_rfl
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun y hy => (hd y ⟨h0.1.trans hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨h0.1.trans hy.1.le, hy.2.le.trans hx.2⟩)
    have h1 := hs c ⟨h0.1.trans hc.1.le, hc.2.le.trans hx.2⟩
    have h2 : 0 ≤ f' c := by nlinarith [hc.1]
    rw [e, div_nonneg_iff] at h2
    rcases h2 with h2 | h2 <;> linarith

theorem hasDerivAt_log_g {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => Real.log (g 0 t)) (lg t) t := by
  have h0 := g_pos 0 ht
  refine ((hasDerivAt_g 0 t).log h0.ne').congr_deriv ?_
  unfold lg; norm_num; field_simp

/-- **`log g 0` is linear up to a one-sided quadratic error.** -/
theorem log_g_bounds {t t₀ : ℝ} (h0 : t₀ ∈ Set.Icc (0 : ℝ) 12) (h : t ∈ Set.Icc (0 : ℝ) 12) :
    -((t - t₀) ^ 2 / 384) ≤ Real.log (g 0 t) - Real.log (g 0 t₀) - lg t₀ * (t - t₀) ∧
      Real.log (g 0 t) - Real.log (g 0 t₀) - lg t₀ * (t - t₀) ≤ 0 := by
  constructor
  · have := min_at (f := fun t => Real.log (g 0 t) - lg t₀ * (t - t₀) + (t - t₀) ^ 2 / 384)
      (f' := fun t => lg t - lg t₀ + (t - t₀) / 192) h0 h (fun y hy => by
        refine (((hasDerivAt_log_g hy.1).sub (((hasDerivAt_id' y).sub_const t₀).const_mul _)).add
          ((((hasDerivAt_id' y).sub_const t₀).pow 2).div_const 384)).congr_deriv ?_
        norm_num; ring) (fun y hy => by
        rcases le_total y t₀ with hy2 | hy2
        · have := lg_monotone hy h0 hy2
          simp only at this
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have := lg_monotone h0 hy hy2
          simp only at this
          exact mul_nonneg (by linarith) (by linarith))
    simp only [sub_self, mul_zero] at this
    norm_num at this
    linarith
  · have := min_at (f := fun t => lg t₀ * (t - t₀) - Real.log (g 0 t))
      (f' := fun t => lg t₀ - lg t) h0 h (fun y hy => by
        refine ((((hasDerivAt_id' y).sub_const t₀).const_mul _).sub
          (hasDerivAt_log_g hy.1)).congr_deriv ?_
        ring) (fun y hy => by
        rcases le_total y t₀ with hy2 | hy2
        · have := lg_antitone hy h0 hy2
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have := lg_antitone h0 hy hy2
          exact mul_nonneg (by linarith) (by linarith))
    simp only [sub_self, mul_zero] at this
    linarith

/-! ### The partition function -/

theorem mom_odd (a : ℍ[ℝ]) (k : ℕ) : mom 0 a 0 (2 * k + 1) = 0 := by
  induction k with
  | zero => have h := mom_rec 0 a 0 0; norm_num at h; simpa using h
  | succ k ih =>
    have h := mom_rec 0 a 0 (2 * k + 2)
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add] at h
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring]
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

theorem mom_even (a : ℍ[ℝ]) (k : ℕ) :
    mom 0 a 0 (2 * k) = (2 * k).factorial * (bc 0 k * (‖a‖ ^ 2) ^ k) := by
  induction k with
  | zero => rw [mul_zero, mom_zero]; simp [bc]
  | succ k ih =>
    have h := mom_rec 0 a 0 (2 * k + 1)
    rw [show 2 * k + 1 - 1 = 2 * k by omega, ih, real_inner_self_eq_norm_sq] at h
    have h2 := bc_succ 0 k
    have h3 : bc 0 k = (k + 2) * bc 1 k := by
      unfold bc
      rw [show k + 1 + 1 = k + 0 + 1 + 1 by ring, Nat.factorial_succ (k + 0 + 1)]
      push_cast; field_simp; ring
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hk2 : (0 : ℝ) < 2 * k + 4 := by positivity
    push_cast at h ⊢
    have h4 : bc 0 (k + 1) = bc 1 k / (4 * (k + 1)) := by
      rw [eq_div_iff (by positivity)]; norm_num at h2; linarith
    rw [h4]
    rw [h3] at h
    have h5 : mom 0 a 0 (2 * k + 1 + 1)
        = (2 * k + 1) * ‖a‖ ^ 2 * ((2 * k).factorial * ((k + 2) * bc 1 k * (‖a‖ ^ 2) ^ k))
          / (2 * k + 4) := by
      rw [eq_div_iff hk2.ne']; linarith
    rw [h5]; field_simp; ring

/-- `Z(a) = g 0 (|a|²)`. -/
theorem vN_eq_g (a : ℍ[ℝ]) : vN a (fun _ => 1) = g 0 (‖a‖ ^ 2) := by
  have cq := continuous_qt
  have h1 : vN a (fun _ => 1) = ∫ U, Real.cosh ⟪a, qt U⟫_ℝ ∂sig := by
    unfold vN
    rw [integral_even (H := fun u => 1 * Real.exp ⟪a, u⟫_ℝ) (by fun_prop)]
    congr 1; funext U
    rw [Real.cosh_eq]; simp only [inner_neg_right, one_mul]
  have hi : ∀ n : ℕ, Integrable (fun U : S2 => ⟪a, qt U⟫_ℝ ^ (2 * n) / ((2 * n).factorial : ℝ)) sig :=
    fun n => intg (by fun_prop)
  have hm : ∀ n : ℕ, ∫ U : S2, ⟪a, qt U⟫_ℝ ^ (2 * n) / ((2 * n).factorial : ℝ) ∂sig
      = bc 0 n * (‖a‖ ^ 2) ^ n := by
    intro n
    have h := mom_even a n
    simp only [mom, pow_zero, one_mul] at h
    rw [integral_div, h]; field_simp
  have hs := hasSum_integral_of_summable_integral_norm hi (by
    refine (summable_g 0 (‖a‖ ^ 2)).congr fun n => ?_
    rw [← hm n]; congr 1; funext U
    rw [Real.norm_of_nonneg]; rw [pow_mul]; positivity)
  simp only [hm] at hs
  rw [h1]
  unfold g
  rw [hs.tsum_eq]
  congr 1; funext U
  exact (Real.hasSum_cosh _).tsum_eq.symm

theorem continuous_vN_one : Continuous fun a : ℍ[ℝ] => vN a fun _ => 1 := by
  simp only [vN_eq_g]
  have : ContinuousOn (g 0) (Set.Ici 0) := fun t _ =>
    (hasDerivAt_g 0 t).continuousAt.continuousWithinAt
  exact this.comp_continuous (by fun_prop) fun a => by simp

/-- **Splitting of `log Z(r + β s)`** into a constant, a linear part and a small one-sided error. -/
theorem zeta_split {r : ℍ[ℝ]} {β : ℝ} (hβ : 0 ≤ β) (h : (‖r‖ + β) ^ 2 ≤ 12) :
    ∃ (c : ℝ) (v : ℍ[ℝ]) (q : S2 → ℝ), Continuous q ∧ ‖v‖ ≤ β / 4 * ‖r‖ ∧
      (∀ s, -((2 * β * ‖r‖) ^ 2 / 384) ≤ q s ∧ q s ≤ 0) ∧
      ∀ s, vN (r + β • qt s) (fun _ => 1) = Real.exp (c + ⟪v, qt s⟫_ℝ + q s) := by
  have cq := continuous_qt
  have hr := norm_nonneg r
  set t₀ := ‖r‖ ^ 2 + β ^ 2 with ht0
  have h0 : t₀ ∈ Set.Icc (0 : ℝ) 12 := ⟨by positivity, by nlinarith [mul_nonneg hr hβ]⟩
  have ht : ∀ s, ‖r + β • qt s‖ ^ 2 = t₀ + 2 * β * ⟪r, qt s⟫_ℝ := by
    intro s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_qt, Real.norm_of_nonneg hβ]; ring
  have hm : ∀ s, ‖r + β • qt s‖ ^ 2 ∈ Set.Icc (0 : ℝ) 12 := by
    intro s
    refine ⟨by positivity, le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_qt, Real.norm_of_nonneg hβ, mul_one]
  have hb := lg_bounds h0.1
  let q : S2 → ℝ := fun s => Real.log (vN (r + β • qt s) fun _ => 1) - Real.log (g 0 t₀)
    - ⟪(2 * β * lg t₀) • r, qt s⟫_ℝ
  have eq : ∀ s, q s = Real.log (g 0 (‖r + β • qt s‖ ^ 2)) - Real.log (g 0 t₀)
      - lg t₀ * (‖r + β • qt s‖ ^ 2 - t₀) := by
    intro s
    simp only [q, vN_eq_g, inner_smul_left, ht s]
    simp; ring
  refine ⟨Real.log (g 0 t₀), (2 * β * lg t₀) • r, q, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · have c1 : Continuous fun s : S2 => vN (r + β • qt s) fun _ => 1 :=
      continuous_vN_one.comp (by fun_prop)
    exact ((c1.log fun s => (Z_pos _).ne').sub continuous_const).sub (by fun_prop)
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) hb.1)]
    apply mul_le_mul_of_nonneg_right _ hr
    nlinarith [hb.2]
  · rw [eq]
    have h1 := log_g_bounds h0 (hm s)
    refine ⟨le_trans ?_ h1.1, h1.2⟩
    rw [ht s]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_inner_qt_le r s) 2
    rw [sq_abs] at h2
    have h3 : (t₀ + 2 * β * ⟪r, qt s⟫_ℝ - t₀) ^ 2 ≤ (2 * β * ‖r‖) ^ 2 := by
      rw [show (t₀ + 2 * β * ⟪r, qt s⟫_ℝ - t₀) ^ 2 = (2 * β) ^ 2 * ⟪r, qt s⟫_ℝ ^ 2 by ring,
        show (2 * β * ‖r‖) ^ 2 = (2 * β) ^ 2 * ‖r‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · rw [show Real.log (g 0 t₀) + ⟪(2 * β * lg t₀) • r, qt s⟫_ℝ + q s
      = Real.log (vN (r + β • qt s) fun _ => 1) by simp only [q]; ring]
    exact (Real.exp_log (Z_pos _)).symm

end YangMills.TrackSC
