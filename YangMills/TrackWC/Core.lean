import YangMills.TrackWC.Center
import YangMills.TrackWC.Near
import YangMills.TrackWC.Gauss
import YangMills.TrackWC.Diverge

/-!
# Track WC, part 12: the region near the trivial flat connection

`Ic β s ρ`: the part with `h μ` in `Bn s` and all other links in `Bn ρ`. `core_upper`, `core_lower`: two-sided
bounds by the Gaussian integral with coupling `(1 ∓ CL ρ) β`, the constant modes kept exactly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- The part of the integral near the trivial flat connection. -/
def Ic (β s ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Set.univ.pi fun _ => Bn s, ∫⁻ v in Set.univ.pi fun _ : Off N => Bn ρ,
    ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig) ∂(Measure.pi fun _ => sig)

theorem cfg_ug (h : Fin 4 → V3) (q : Off N → V3) :
    cfg 1 (fun μ => ug (h μ)) (fun ℓ => ug (q ℓ)) = fun ℓ => ug (cfg 0 h q ℓ) := by
  funext ℓ
  unfold cfg
  split_ifs
  · exact ug_zero.symm
  · rfl
  · rfl

/-- The integrand in the chart. -/
def Ph (β : ℝ) (h : Fin 4 → V3) (q : Off N → V3) : ℝ≥0∞ :=
  ex (-(β / 2 * En (cfg 1 (fun μ => ug (h μ)) fun ℓ => ug (q ℓ))))

theorem Ic_eq (β s ρ : ℝ) : Ic N β s ρ =
    cH ^ 4 * ∫⁻ h in Set.univ.pi fun _ => Bl s, (∏ μ, dens (h μ)) *
      (cH ^ nO N * ∫⁻ q in Set.univ.pi fun _ : Off N => Bl ρ, (∏ ℓ, dens (q ℓ)) * Ph β h q) := by
  have hm : Measurable fun h : Fin 4 → S2 => ∫⁻ v in Set.univ.pi fun _ : Off N => Bn ρ,
      ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig) :=
    Measurable.lintegral_prod_right' (measurable_exEn' β)
  have h1 := lintegral_near (ι := Fin 4) s hm
  rw [Fintype.card_fin] at h1
  refine h1.trans ?_
  congr 1
  refine lintegral_congr fun h => ?_
  congr 1
  exact lintegral_near (ι := Off N) ρ (measurable_exEn_right β fun μ => ug (h μ))

/-- `q` around the reference. -/
theorem Ph_eq (β : ℝ) (h : Fin 4 → V3) (q : Off N → V3) :
    Ph β h q = ex (-(β / 2 * En fun ℓ => ug (Pc h (q - fun ℓ => rf 0 h ℓ.1) ℓ))) := by
  unfold Ph
  rw [cfg_ug, Pc_eq]
  congr 6
  funext ℓ
  simp

theorem nsq_cfg_le {r : ℝ} {h : Fin 4 → V3} {q : Off N → V3} (hh : ∀ μ, nsq (h μ) ≤ r ^ 2)
    (hq : ∀ ℓ, nsq (q ℓ) ≤ r ^ 2) (ℓ : Link (QTorus N)) : nsq (cfg 0 h q ℓ) ≤ r ^ 2 := by
  unfold cfg
  split_ifs
  · rw [nsq_eq_zero.2 rfl]; positivity
  · exact hh _
  · exact hq _

theorem local_q {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {h : Fin 4 → V3} {q : Off N → V3}
    (hh : ∀ μ, nsq (h μ) ≤ r ^ 2) (hq : ∀ ℓ, nsq (q ℓ) ≤ r ^ 2) :
    |En (fun ℓ => ug (Pc h (q - fun ℓ => rf 0 h ℓ.1) ℓ)) - Qd h (q - fun ℓ => rf 0 h ℓ.1)| ≤
      CL N * r * Qd h (q - fun ℓ => rf 0 h ℓ.1) := by
  refine local_action hr hr1 hh fun ℓ => ?_
  have e : (fun ℓ : Off N => (q - fun ℓ : Off N => rf 0 h ℓ.1) ℓ + rf 0 h ℓ.1) = q := by funext ℓ; simp
  rw [Pc_eq, e]
  exact nsq_cfg_le hh hq ℓ

theorem Rg_eq_pi (s : ℝ) : Rg s = Set.univ.pi fun _ : Fin 4 => Bl s := by
  ext h; simp [Rg, Bl]

variable (N) in
/-- The Gaussian factor. -/
def gN (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * AN N

theorem gN_ne_top (t : ℝ) : gN N t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top AN_ne_top

theorem prod_dens_le {ι : Type*} [Fintype ι] (q : ι → V3) : ∏ i, dens (q i) ≤ 1 :=
  Finset.prod_le_one' fun i _ => dens_le_one (q i)

/-- The inner integral. -/
theorem inner_upper {β s ρ : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (hsρ : s ≤ ρ) (hρ : ρ ≤ 1) (hC : CL N * ρ < 1)
    {h : Fin 4 → V3} (hh : h ∈ Rg s) :
    ∫⁻ q in Set.univ.pi fun _ : Off N => Bl ρ, (∏ ℓ, dens (q ℓ)) * Ph β h q ≤
      gN N ((1 - CL N * ρ) * β) * ex (-((1 - CL N * ρ) * β / 2 * Wh N h)) := by
  have hρ0 : 0 ≤ ρ := hs.trans hsρ
  set t := (1 - CL N * ρ) * β with ht
  have ht0 : 0 < t := mul_pos (by linarith) hβ
  have hB : MeasurableSet (Set.univ.pi fun _ : Off N => Bl ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Bl ρ
  let g : Off N → V3 := fun ℓ => rf 0 h ℓ.1
  let F : (Off N → V3) → ℝ≥0∞ := fun y => ex (-(t / 2 * Qd h y))
  have h1 : ∫⁻ q in Set.univ.pi fun _ : Off N => Bl ρ, (∏ ℓ, dens (q ℓ)) * Ph β h q ≤
      ∫⁻ q in Set.univ.pi fun _ : Off N => Bl ρ, F (q - g) := by
    refine setLIntegral_mono' hB fun q hq => ?_
    refine (mul_le_of_le_one_left' (prod_dens_le q)).trans ?_
    rw [Ph_eq]
    refine ex_mono (neg_le_neg ?_)
    have h1 := local_q (N := N) hρ0 hρ (h := h) (q := q)
      (fun μ => (hh μ).le.trans (pow_le_pow_left₀ hs hsρ 2)) fun ℓ => (hq ℓ trivial).le
    have h2 := (abs_le.1 h1).1
    have h3 : (1 - CL N * ρ) * Qd h (q - g) ≤ En fun ℓ => ug (Pc h (q - g) ℓ) := by
      have : (1 - CL N * ρ) * Qd h (q - g) = -(CL N * ρ * Qd h (q - g)) + Qd h (q - g) := by ring
      rw [this]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ β / 2)
    calc _ = β / 2 * ((1 - CL N * ρ) * Qd h (q - g)) := by rw [ht]; ring
      _ ≤ _ := h4
  have h2 : ∫⁻ q, F (q - g) = ∫⁻ y, F y := lintegral_sub_right_eq_self F g
  refine h1.trans ((setLIntegral_le_lintegral _ _).trans (h2.trans ?_).le)
  exact (qd_int ht0 h).trans (mul_comm _ _)

/-- **Upper bound.** -/
theorem core_upper {β s ρ : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (hsρ : s ≤ ρ) (hρ : ρ ≤ 1) (hC : CL N * ρ < 1) :
    Ic N β s ρ ≤ cH ^ 4 * (cH ^ nO N * (gN N ((1 - CL N * ρ) * β) * Jc N ((1 - CL N * ρ) * β) s)) := by
  rw [Ic_eq]
  refine mul_le_mul_right ?_ _
  unfold Jc
  rw [← lintegral_const_mul' _ _ (gN_ne_top _), ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top),
    ← Rg_eq_pi]
  refine setLIntegral_mono' (measurableSet_Rg s) fun h hh => ?_
  exact (mul_le_of_le_one_left' (prod_dens_le h)).trans (mul_le_mul_right (inner_upper hβ hs hsρ hρ hC hh) _)

theorem nsq_add_le {a b : V3} {r : ℝ} (hr : 0 ≤ r) (ha : nsq a < (r / 2) ^ 2) (hb : nsq b ≤ (r / 2) ^ 2) :
    nsq (a + b) < r ^ 2 := by
  have h1 : ‖im a‖ < r / 2 := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [norm_im_sq]; exact ha)
  have h2 : ‖im b‖ ≤ r / 2 := norm_im_le (by linarith) hb
  have h3 := norm_add_le (im a) (im b)
  rw [← map_add] at h3
  rw [← norm_im_sq]
  exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero

/-- Lower bound for the density. -/
def dn (ρ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((1 + ρ ^ 2) ^ 2)⁻¹)

theorem dn_le {ρ : ℝ} {q : V3} (h : q ∈ Bl ρ) : dn ρ ≤ dens q := by
  refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by have := nsq_nonneg q; positivity) ?_)
  exact pow_le_pow_left₀ (by linarith [nsq_nonneg q]) (by have : nsq q < ρ ^ 2 := h; linarith) 2

theorem dn_pow_le {ι : Type*} [Fintype ι] {ρ : ℝ} {q : ι → V3} (h : ∀ i, q i ∈ Bl ρ) :
    dn ρ ^ Fintype.card ι ≤ ∏ i, dens (q i) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun i _ => dn_le (h i)

/-- **Lower bound.** -/
theorem core_lower {β s ρ : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (hsρ : s ≤ ρ / 2) (hρ : ρ ≤ 1) :
    dn ρ ^ 4 * (dn ρ ^ nO N * (cH ^ 4 * (cH ^ nO N * ∫⁻ h in Rg s, ∫⁻ y in Sm N (ρ / 2),
      ex (-((1 + CL N * ρ) * β / 2 * Qd h y))))) ≤ Ic N β s ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hd : dn ρ ≠ ∞ := ENNReal.ofReal_ne_top
  set t := (1 + CL N * ρ) * β with ht
  rw [Ic_eq, ← Rg_eq_pi]
  have hB : MeasurableSet (Set.univ.pi fun _ : Off N => Bl ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Bl ρ
  have key : ∀ h ∈ Rg s, dn ρ ^ 4 * (dn ρ ^ nO N * (cH ^ nO N * ∫⁻ y in Sm N (ρ / 2), ex (-(t / 2 * Qd h y)))) ≤
      (∏ μ, dens (h μ)) *
        (cH ^ nO N * ∫⁻ q in Set.univ.pi fun _ : Off N => Bl ρ, (∏ ℓ, dens (q ℓ)) * Ph β h q) := fun h hh => by
    have hsρ' : ∀ μ, nsq (h μ) ≤ (ρ / 2) ^ 2 := fun μ => (hh μ).le.trans (pow_le_pow_left₀ hs hsρ 2)
    have h4 : dn ρ ^ 4 ≤ ∏ μ, dens (h μ) := by
      have := dn_pow_le (ι := Fin 4) (ρ := ρ) (q := h) fun μ =>
        (hh μ).trans_le (pow_le_pow_left₀ hs (by linarith) 2)
      rwa [Fintype.card_fin] at this
    refine mul_le_mul' h4 ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hd), ← lintegral_indicator (measurableSet_Sm _),
      ← lintegral_sub_right_eq_self (fun y : Off N → V3 => (Sm N (ρ / 2)).indicator (fun y => dn ρ ^ nO N *
        ex (-(t / 2 * Qd h y))) y) fun ℓ => rf 0 h ℓ.1, ← lintegral_indicator hB]
    refine lintegral_mono fun q => ?_
    by_cases hq : (q - fun ℓ : Off N => rf 0 h ℓ.1) ∈ Sm N (ρ / 2)
    · have hq2 : ∀ ℓ, q ℓ ∈ Bl ρ := fun ℓ => by
        have h1 := nsq_add_le (b := rf 0 h ℓ.1) hρ0 (hq ℓ) (by
          unfold rf; split_ifs
          · exact hsρ' _
          · rw [nsq_eq_zero.2 rfl]; positivity)
        rwa [Pi.sub_apply, sub_add_cancel] at h1
      dsimp only
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ Set.univ.pi fun _ : Off N => Bl ρ from
        fun ℓ _ => hq2 ℓ)]
      refine mul_le_mul' (dn_pow_le hq2) ?_
      rw [Ph_eq]
      refine ex_mono (neg_le_neg ?_)
      have h1 := local_q (N := N) hρ0 hρ (h := h) (q := q)
        (fun μ => (hh μ).le.trans (pow_le_pow_left₀ hs (by linarith) 2)) fun ℓ => (hq2 ℓ).le
      have h2 := (abs_le.1 h1).2
      rw [ht]
      nlinarith
    · dsimp only
      rw [Set.indicator_of_notMem hq]; exact zero_le
  calc _ = cH ^ 4 * ∫⁻ h in Rg s, dn ρ ^ 4 * (dn ρ ^ nO N * (cH ^ nO N *
        ∫⁻ y in Sm N (ρ / 2), ex (-(t / 2 * Qd h y)))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hd), lintegral_const_mul' _ _ (ENNReal.pow_ne_top hd),
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top)]
        ring
    _ ≤ _ := mul_le_mul_right (setLIntegral_mono' (measurableSet_Rg s) key) _

end YangMills.TrackWC
