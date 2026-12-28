import YangMills.TrackWC.Flux

/-!
# Track WC, part 9: the Gaussian integral over the link variables

`AN N = ∫ exp (-½ Q0 z) dz`, finite and positive. `qd_int`: with the constant modes `h` fixed,
`∫ exp (-(t/2) Qd h y) dy = exp (-(t/2) Wh h) t^(-3m/2) AN`, exactly, `m` the number of links in `Off`.
`qd_tail`: the part with a link variable of size `s` is exponentially small.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- Number of free links. -/
def nO : ℕ := Fintype.card (Off N)

variable (N) in
/-- The Gaussian constant of the box. -/
def AN : ℝ≥0∞ := ∫⁻ z : Off N → V3, ex (-(1 / 2 * Q0 z))

theorem cfg_smul (t : ℝ) (y : Off N → V3) : cfg 0 0 (t • y) = t • cfg 0 0 y := by
  funext ℓ
  rw [Pi.smul_apply]
  unfold cfg
  split_ifs <;> simp

theorem Q0_smul (t : ℝ) (y : Off N → V3) : Q0 (t • y) = t ^ 2 * Q0 y := by
  unfold Q0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← nsq_smul, cfg_smul]
  congr 1
  simp only [dY, Pi.smul_apply, smul_sub, smul_add]

theorem measurable_cfg0 : Measurable fun y : Off N → V3 => cfg (0 : V3) 0 y :=
  (measurable_cfg (N := N) (0 : V3)).comp measurable_prodMk_left

theorem measurable_Q0 : Measurable (Q0 : (Off N → V3) → ℝ) := by
  unfold Q0 dY
  have h := fun ℓ : Link (QTorus N) => (measurable_pi_apply ℓ).comp (measurable_cfg0 (N := N))
  exact Finset.measurable_fun_sum _ fun p _ => continuous_nsq.measurable.comp
    ((((h (la p)).add (h (lb p))).sub (h (lc p))).sub (h (ld p)))

theorem measurable_Qd : Measurable fun p : (Fin 4 → V3) × (Off N → V3) => Qd p.1 p.2 := by
  have e : (fun p : (Fin 4 → V3) × (Off N → V3) => Qd p.1 p.2) = fun p =>
      Q0 (p.2 - fun ℓ => flx p.1 ℓ.1) + Wh N p.1 := by
    funext p
    have := Qd_shift p.1 (p.2 - fun ℓ => flx p.1 ℓ.1)
    rwa [sub_add_cancel] at this
  rw [e]
  have hf : Measurable fun h : Fin 4 → V3 => fun ℓ : Off N => flx h ℓ.1 := by
    refine measurable_pi_lambda _ fun ℓ => ?_
    have hc : ∀ μ ν, Continuous fun h : Fin 4 → V3 => cv (h μ) (h ν) := fun μ ν =>
      continuous_cv.comp (f := fun h : Fin 4 → V3 => (h μ, h ν))
        ((continuous_apply _).prodMk (continuous_apply _))
    have : Continuous fun h : Fin 4 → V3 => flx h ℓ.1 := by
      unfold flx
      refine Continuous.sub (continuous_finsetSum _ fun μ _ => ?_) ?_
      · split_ifs
        · exact Continuous.smul (M := ℝ) continuous_const (hc μ ℓ.1.dir)
        · exact continuous_const
      · split_ifs
        · refine continuous_finsetSum _ fun ν _ => ?_
          split_ifs
          · exact Continuous.smul (M := ℝ) continuous_const (hc ℓ.1.dir ν)
          · exact continuous_const
        · exact continuous_const
    exact this.measurable
  exact (measurable_Q0.comp (measurable_snd.sub (hf.comp measurable_fst))).add
    (continuous_Wh.measurable.comp measurable_fst)

/-- Every link variable is controlled by the form. -/
theorem nsq_le_Qd (h : Fin 4 → V3) (y : Off N → V3) (ℓ : Off N) :
    nsq (y ℓ) ≤ KS N ^ 2 * Qd h y := by
  have h1 := linear_link h y ℓ.1
  rw [cfg_off] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [norm_im_sq, mul_pow, Real.sq_sqrt (Qd_nonneg h y)] at h2

theorem Qd_zero (y : Off N → V3) : Qd 0 y = Q0 y := by
  have h := Qd_shift (N := N) 0 y
  have e : (fun ℓ : Off N => flx (0 : Fin 4 → V3) ℓ.1) = 0 := by
    funext ℓ
    have hc : ∀ a : V3, cv 0 a = 0 := fun a => by funext i; fin_cases i <;> simp [cv]
    simp [flx, hc]
  have w : Wh N 0 = 0 := by
    have hc : cv (0 : V3) 0 = 0 := by funext i; fin_cases i <;> simp [cv]
    simp [Wh, hc, nsq_eq_zero.2]
  rwa [e, add_zero, w, add_zero] at h

/-- The form dominates a multiple of the sum of squares. -/
theorem sum_le_Qd (h : Fin 4 → V3) (y : Off N → V3) :
    (((nO N + 1 : ℕ) : ℝ) * KS N ^ 2)⁻¹ * ∑ ℓ, nsq (y ℓ) ≤ Qd h y := by
  have hK : 0 < KS N ^ 2 := pow_pos (zero_lt_one.trans_le (KS_ge_one N)) 2
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun ℓ _ => nsq_le_Qd h y ℓ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := Qd_nonneg h y
  have hn : ((nO N : ℕ) : ℝ) ≤ ((nO N + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc _ = (nO N : ℝ) * (KS N ^ 2 * Qd h y) := rfl
    _ ≤ ((nO N + 1 : ℕ) : ℝ) * (KS N ^ 2 * Qd h y) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

theorem gauss_links {b : ℝ} (hb : 0 < b) :
    ∫⁻ y : Off N → V3, ex (-(b * ∑ ℓ, nsq (y ℓ))) = ENNReal.ofReal √(Real.pi / b) ^ (3 * nO N) := by
  have hm : Measurable fun x : V3 => ex (-(b * nsq x)) :=
    measurable_ex.comp (continuous_nsq.measurable.const_mul b).neg
  have h := lintegral_pi_prod (ι := Off N) (volume : Measure V3) (f := fun _ x => ex (-(b * nsq x)))
    fun _ => hm
  have h1 : ∫⁻ x : V3, ex (-(b * nsq x)) = ENNReal.ofReal √(Real.pi / b) ^ 3 := by
    have := gauss_pi (ι := Fin 3) hb
    rwa [Fintype.card_fin] at this
  simp only [h1, Finset.prod_const, Finset.card_univ] at h
  rw [pow_mul, nO, ← h]
  refine lintegral_congr fun y => ?_
  rw [← ex_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem AN_ne_top : AN N ≠ ∞ := by
  have hK : 0 < KS N ^ 2 := pow_pos (zero_lt_one.trans_le (KS_ge_one N)) 2
  set b := 1 / 2 * (((nO N + 1 : ℕ) : ℝ) * KS N ^ 2)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z => ex_mono (y := -(b * ∑ ℓ, nsq (z ℓ))) ?_)
  · rw [gauss_links hb0]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · have := sum_le_Qd 0 z
    rw [Qd_zero] at this
    rw [hb]; linarith

theorem AN_ne_zero : AN N ≠ 0 := by
  have hm : Measurable fun z : Off N → V3 => ex (-(1 / 2 * Q0 z)) :=
    measurable_ex.comp (measurable_Q0.const_mul _).neg
  intro h
  rw [AN, lintegral_eq_zero_iff hm] at h
  have h2 : ∀ᵐ z : Off N → V3, False := by
    filter_upwards [h] with z hz using (ex_pos _).ne' hz
  rw [ae_iff] at h2
  simp only [not_false_eq_true, Set.setOf_true] at h2
  exact (NeZero.ne (volume (Set.univ : Set (Off N → V3)))) h2

/-- Gaussian scaling. -/
theorem q0_int {t : ℝ} (ht : 0 < t) : ∫⁻ z : Off N → V3, ex (-(t / 2 * Q0 z)) =
    ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * AN N := by
  have hm : Measurable fun z : Off N → V3 => ex (-(1 / 2 * Q0 z)) :=
    measurable_ex.comp (measurable_Q0.const_mul _).neg
  have h := lintegral_scale (volume : Measure (Off N → V3)) hm (Real.sqrt_pos.2 ht)
  have hf : Module.finrank ℝ (Off N → V3) = 3 * nO N := by
    rw [Module.finrank_pi_fintype]; simp [nO, mul_comm]
  rw [hf] at h
  rw [AN, ← h]
  refine lintegral_congr fun z => ?_
  rw [Q0_smul, Real.sq_sqrt ht.le]; congr 1; ring

/-- **The integral over the link variables at fixed constant modes.** -/
theorem qd_int {t : ℝ} (ht : 0 < t) (h : Fin 4 → V3) :
    ∫⁻ y : Off N → V3, ex (-(t / 2 * Qd h y)) =
      ex (-(t / 2 * Wh N h)) * (ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * AN N) := by
  rw [← q0_int ht, ← lintegral_const_mul' _ _ (ex_ne_top _),
    ← lintegral_add_right_eq_self (fun y : Off N → V3 => ex (-(t / 2 * Qd h y))) fun ℓ => flx h ℓ.1]
  refine lintegral_congr fun z => ?_
  rw [Qd_shift, ← ex_add]; congr 1; ring

/-- Link variables below `s`. -/
def Sm (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (s : ℝ) : Set (Off N → V3) := {y | ∀ ℓ, nsq (y ℓ) < s ^ 2}

theorem measurableSet_Sm (s : ℝ) : MeasurableSet (Sm N s) := by
  have : Sm N s = ⋂ ℓ, {y : Off N → V3 | nsq (y ℓ) < s ^ 2} := by ext; simp [Sm]
  rw [this]
  exact MeasurableSet.iInter fun ℓ => (isOpen_lt (continuous_nsq.comp (continuous_apply ℓ))
    continuous_const).measurableSet

/-- **Exponentially small tail.** -/
theorem qd_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t s : ℝ) (h : Fin 4 → V3), 0 < t →
    ∫⁻ y in (Sm N s)ᶜ, ex (-(t / 2 * Qd h y)) ≤
      ENNReal.ofReal (Real.exp (-(c * t * s ^ 2)) * (C * (√t ^ (3 * nO N))⁻¹)) := by
  have hK : 0 < KS N ^ 2 := pow_pos (zero_lt_one.trans_le (KS_ge_one N)) 2
  set b := (((nO N + 1 : ℕ) : ℝ) * KS N ^ 2)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  refine ⟨(4 * KS N ^ 2)⁻¹, √(Real.pi / (b / 4)) ^ (3 * nO N), by positivity, by positivity,
    fun t s h ht => ?_⟩
  have key : ∀ y ∈ (Sm N s)ᶜ, ex (-(t / 2 * Qd h y)) ≤
      ex (-((4 * KS N ^ 2)⁻¹ * t * s ^ 2)) * ex (-(t * (b / 4) * ∑ ℓ, nsq (y ℓ))) := fun y hy => by
    rw [← ex_add]
    refine ex_mono ?_
    simp only [Sm, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt] at hy
    obtain ⟨ℓ, hℓ⟩ := hy
    have h1 := hℓ.trans (nsq_le_Qd h y ℓ)
    have h2 := sum_le_Qd h y
    rw [← hb] at h2
    have h3 : (4 * KS N ^ 2)⁻¹ * s ^ 2 ≤ Qd h y / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le, mul_le_mul_of_nonneg_left h2 ht.le]
  refine (setLIntegral_mono' (measurableSet_Sm s).compl key).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_const_mul' _ _ (ex_ne_top _), gauss_links (by positivity), ex,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  congr 1
  rw [← div_eq_mul_inv, ← div_pow, ← Real.sqrt_div' _ ht.le]
  congr 2
  field_simp

end YangMills.TrackWC
