import YangMills.TrackWC.Domin
import YangMills.TrackWC.JcLog
import YangMills.TrackWC.Asymp

/-!
# Track WC, part 29: the error terms with explicit dependence on the box

`Bq Q N`: the number `Q` bounds the number of links and plaquettes and the constants of the Stokes estimate and of the
local expansion; for a box of side `L` it is a constant times `L^8`. `far_q`: the region with some `h μ` away from the
centre, bounded by the integral at `h = 1` through `G0_le_one`. `ex_le_Gf`: exponentially small terms against the
Gaussian term. `tail_q`: the Gaussian tail.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

/-- Bounds that depend on the shape of the box only. -/
structure Sh (c₀ C₀ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Prop where
  lo : ∀ β : ℝ, Real.exp 16 ≤ β → ENNReal.ofReal (c₀ * Real.log β / β ^ 3) ≤ Jc N β 1
  far : ∀ ρ β : ℝ, 0 < ρ → 0 < β → ∫⁻ h in Rg 1 \ Rg ρ, ex (-(β / 2 * Wh N h)) ≤ ENNReal.ofReal (C₀ / (ρ ^ 6 * β ^ 3))
  even : ∀ μ, ∃ h, 1 ≤ h ∧ N μ = 2 * h

/-- One number that bounds everything that grows with the box. -/
structure Bq (Q : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Prop where
  one : 1 ≤ Q
  links : (nO N : ℝ) + 1 ≤ Q
  ks : KS N ≤ Q
  cl : CL N + 1 ≤ Q
  plaq : (Fintype.card (Plaquette (QTorus N)) : ℝ) + 1 ≤ Q

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- The Gaussian term without the constant modes. -/
def Gf (β : ℝ) : ℝ≥0∞ := cH ^ nO N * gN N β

theorem Wm_Gf (β : ℝ) : Wm N β = cH ^ 4 * (Gf N β * Jc N β 1) := by rw [Wm, Gf, mul_assoc]

/-! ## The far region -/

theorem comm_le (h : Fin 4 → S2) (v : Off N → S2) :
    (150 * KS N ^ 2)⁻¹ * ∑ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2 ≤ En (cfg 1 h v) := by
  have hK := KS_ge_one N
  have hE := En_nonneg (cfg 1 h v)
  rw [inv_mul_le_iff₀ (by positivity)]
  have h2 : ∀ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2 ≤ 25 * KS N ^ 2 * En (cfg 1 h v) := fun q => by
    have := pow_le_pow_left₀ (norm_nonneg _) (global_comm h v q.2) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hE] at this
    linarith
  have h4 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h2 q
  have hc : Fintype.card Pr = 6 := by decide
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-- **The far region.** -/
theorem far_q : ∃ C : ℝ, 0 < C ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ, ∃ h, 1 ≤ h ∧ N μ = 2 * h) →
    ∀ β s θ : ℝ, 0 < β → 0 < s → 0 < θ → θ < 1 →
      ∫⁻ h in Fr s, G0 N β h ∂(Measure.pi fun _ => sig) ≤
        ENNReal.ofReal (C / (θ * β / (300 * KS N ^ 2) * s) ^ 3) * G0 N ((1 - θ) * β) 1 := by
  obtain ⟨C, hC, hg⟩ := far_group
  refine ⟨C, hC, fun N _ hN β s θ hβ hs hθ hθ1 => ?_⟩
  have hK := KS_ge_one N
  set b := θ * β / (300 * KS N ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have h1 : ∀ h : Fin 4 → S2, G0 N β h ≤ ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2) *
      G0 N ((1 - θ) * β) 1 := fun h => by
    refine le_trans ?_ (mul_le_mul_right (G0_le_one hN _ h) _)
    unfold G0
    rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine lintegral_mono fun v => ?_
    dsimp only
    rw [← ex_add]
    refine ex_mono ?_
    rw [← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left (comm_le (N := N) h v) (by positivity : 0 ≤ θ * β / 2)
    have e : b * ∑ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2 =
        θ * β / 2 * ((150 * KS N ^ 2)⁻¹ * ∑ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2) := by
      rw [hb]; field_simp; ring
    rw [e]
    linarith
  rw [← lintegral_indicator (measurableSet_Fr s)]
  have hfin : G0 N ((1 - θ) * β) 1 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun v => ex_le_one ?_).trans ?_)
    · have := mul_nonneg (by nlinarith : 0 ≤ (1 - θ) * β / 2) (En_nonneg (N := N) (cfg 1 1 v)); linarith
    · rw [lintegral_one, measure_univ]
  calc _ ≤ ∫⁻ h, (Fr s).indicator (fun h => ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2)) h *
        G0 N ((1 - θ) * β) 1 ∂(Measure.pi fun _ => sig) := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ Fr s
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]; exact h1 h
        · rw [Set.indicator_of_notMem hh]; exact zero_le
    _ = (∫⁻ h, (Fr s).indicator (fun h => ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2)) h
          ∂(Measure.pi fun _ => sig)) * G0 N ((1 - θ) * β) 1 := lintegral_mul_const' _ _ hfin
    _ ≤ _ := mul_le_mul_left (hg b s hb0 hs) _

/-- **The integral at trivial constant modes.** -/
theorem G0_one_le {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : CL N * ρ < 1) :
    G0 N β 1 ≤ Gf N ((1 - CL N * ρ) * β) + ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) := by
  have h1 : (1 : Fin 4 → S2) = fun _ => ug 0 := funext fun _ => ug_zero.symm
  have hmem : (1 : Fin 4 → S2) ∈ Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8) := fun μ _ => by
    rw [h1]
    refine ug_mem_Bn.2 ?_
    show nsq 0 < (ρ / 8) ^ 2
    rw [nsq_eq_zero.2 rfl]; positivity
  have hS2 : MeasurableSet (Set.univ.pi fun _ : Off N => Bn ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Bn ρ
  rw [G0, ← lintegral_add_compl _ hS2]
  refine add_le_add ?_ (exp_part hρ hρ1 hβ.le hmem)
  have h2 := lintegral_near (ι := Off N) ρ (measurable_exEn_right (N := N) β 1)
  refine h2.le.trans ?_
  refine mul_le_mul_right ?_ _
  have h0 : (0 : Fin 4 → V3) ∈ Rg (ρ / 8) := fun μ => by
    show nsq 0 < (ρ / 8) ^ 2
    rw [nsq_eq_zero.2 rfl]; positivity
  have h3 := inner_upper (N := N) hβ (by positivity : 0 ≤ ρ / 8) (by linarith) hρ1 hC h0
  refine le_trans (le_of_eq ?_) (h3.trans (mul_le_of_le_one_right' (ex_le_one ?_)))
  · refine lintegral_congr fun q => ?_
    rw [Ph, h1]; rfl
  · have := mul_nonneg (by have := sub_pos.2 hC; positivity : 0 ≤ (1 - CL N * ρ) * β / 2) (Wh_nonneg (N := N) 0)
    linarith

/-! ## The Gaussian factor -/

theorem inv_pow_le {n : ℕ} {u : ℝ} (h : n * u < 1) (hu1 : u < 1) : ((1 - u) ^ n)⁻¹ ≤ (1 - n * u)⁻¹ := by
  refine inv_anti₀ (by linarith) ?_
  have := one_add_mul_le_pow (a := -u) (by linarith) n
  calc _ = 1 + n * -u := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem pow_le_inv {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (h : n * u < 1) (hu1 : u < 1) : (1 + u) ^ n ≤ (1 - n * u)⁻¹ := by
  refine le_trans ?_ (inv_pow_le h hu1)
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by linarith) ?_ n
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem gN_near {t β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (h : 6 * ((nO N : ℝ) + 1) * (1 - t) ≤ 1) :
    gN N (t * β) ≤ ENNReal.ofReal 2 * gN N β := by
  rw [gN_mul ht]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 := one_add_mul_le_pow (a := t - 1) (by linarith) (3 * nO N)
  have h3 : (1 : ℝ) / 2 ≤ √t ^ (3 * nO N) := by
    calc (1 : ℝ) / 2 ≤ 1 + (3 * nO N : ℕ) * (t - 1) := by push_cast; nlinarith
      _ ≤ (1 + (t - 1)) ^ (3 * nO N) := h2
      _ = t ^ (3 * nO N) := by ring
      _ ≤ _ := pow_le_pow_left₀ ht.le h1 _
  calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ = 2 := by norm_num

theorem gN_half (β : ℝ) : gN N (β / 2) ≤ ENNReal.ofReal (8 ^ nO N) * gN N β := by
  rw [show β / 2 = 1 / 2 * β by ring, gN_mul (by norm_num)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : (1 : ℝ) / 2 ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  calc _ ≤ ((1 / 2 : ℝ) ^ (3 * nO N))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1 _)
    _ = _ := by rw [pow_mul, ← inv_pow]; norm_num

theorem gN_anti {β β' : ℝ} (hβ : 0 < β) (h : β ≤ β') : gN N β' ≤ gN N β := by
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have := Real.sqrt_pos.2 hβ
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ this.le (Real.sqrt_le_sqrt h) _)

/-- **Gaussian tail**, uniform in the constant modes. -/
theorem tail_q {t s : ℝ} (ht : 0 < t) (h : Fin 4 → V3) :
    ∫⁻ y in (Sm N s)ᶜ, ex (-(t / 2 * Qd h y)) ≤ ex (-(t * s ^ 2 / (4 * KS N ^ 2))) * gN N (t / 2) := by
  have hK := KS_ge_one N
  have key : ∀ y ∈ (Sm N s)ᶜ, ex (-(t / 2 * Qd h y)) ≤
      ex (-(t * s ^ 2 / (4 * KS N ^ 2))) * ex (-(t / 2 / 2 * Qd h y)) := fun y hy => by
    rw [← ex_add]
    refine ex_mono ?_
    simp only [Sm, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt] at hy
    obtain ⟨ℓ, hℓ⟩ := hy
    have h1 := hℓ.trans (nsq_le_Qd h y ℓ)
    have h3 : t * s ^ 2 / (4 * KS N ^ 2) ≤ t / 4 * Qd h y := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
    linarith
  refine (setLIntegral_mono' (measurableSet_Sm s).compl key).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_const_mul' _ _ (ex_ne_top _), qd_int (by positivity)]
  refine mul_le_mul_right (mul_le_of_le_one_left' (ex_le_one ?_)) _
  have := mul_nonneg (by positivity : 0 ≤ t / 2 / 2) (Wh_nonneg (N := N) h); linarith

/-! ## Lower bound for the Gaussian constant -/

theorem nsq4 (a b c d : V3) : nsq (a + b - c - d) ≤ 4 * (nsq a + nsq b + nsq c + nsq d) := by
  unfold nsq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i + c i), sq_nonneg (a i + d i), sq_nonneg (b i + c i),
    sq_nonneg (b i + d i), sq_nonneg (c i - d i)]

theorem Q0_le (z : Off N → V3) :
    Q0 z ≤ 16 * (Fintype.card (Plaquette (QTorus N)) : ℝ) * ∑ ℓ, nsq (z ℓ) := by
  have h1 : ∀ ℓ : Link (QTorus N), nsq (cfg 0 0 z ℓ) ≤ ∑ ℓ, nsq (z ℓ) := fun ℓ => by
    have h0 : 0 ≤ ∑ ℓ, nsq (z ℓ) := Finset.sum_nonneg fun _ _ => nsq_nonneg _
    unfold cfg
    split_ifs with ht hs
    · rw [nsq_eq_zero.2 rfl]; exact h0
    · rw [Pi.zero_apply, nsq_eq_zero.2 rfl]; exact h0
    · exact Finset.single_le_sum (f := fun ℓ => nsq (z ℓ)) (fun _ _ => nsq_nonneg _) (Finset.mem_univ _)
  unfold Q0
  refine (Finset.sum_le_sum fun p _ => ?_ : _ ≤ ∑ _p : Plaquette (QTorus N), 16 * ∑ ℓ, nsq (z ℓ)).trans (le_of_eq ?_)
  · refine (nsq4 _ _ _ _).trans ?_
    linarith [h1 (la p), h1 (lb p), h1 (lc p), h1 (ld p)]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem AN_ge {Q : ℝ} (hQ : Bq Q N) : ENNReal.ofReal (((8 * Q)⁻¹) ^ (3 * nO N)) ≤ AN N := by
  have h1 := hQ.one
  have h2 := hQ.plaq
  have h3 := gauss_links (N := N) (b := 8 * Q) (by linarith)
  have h4 : ∫⁻ y : Off N → V3, ex (-(8 * Q * ∑ ℓ, nsq (y ℓ))) ≤ AN N := by
    refine lintegral_mono fun z => ex_mono (neg_le_neg ?_)
    have h5 := Q0_le z
    have h0 : 0 ≤ ∑ ℓ, nsq (z ℓ) := Finset.sum_nonneg fun _ _ => nsq_nonneg _
    nlinarith
  refine le_trans ?_ h4
  rw [h3, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (Real.le_sqrt_of_sq_le ?_) _)
  rw [sq, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith [Real.pi_gt_three])

/-- **Exponentially small terms** against the Gaussian term. -/
theorem ex_le_Gf : ∃ k : ℝ, 1 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β e : ℝ), Bq Q N → 0 < β →
    1 ≤ Real.log β → k * Q ^ 2 * Real.log β ≤ e → ex (-e) ≤ ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β := by
  set κ := min 1 cH.toReal with hκ
  have hκ0 : 0 < κ := lt_min one_pos (ENNReal.toReal_pos cH_pos cH_ne_top)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκc : ENNReal.ofReal κ ≤ cH := by
    rw [← ENNReal.ofReal_toReal cH_ne_top]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  set l := -Real.log κ with hl
  have hl0 : 0 ≤ l := neg_nonneg.2 (Real.log_nonpos hκ0.le hκ1)
  refine ⟨l + 30, by linarith, fun N _ Q β e hQ hβ hy he => ?_⟩
  set y := Real.log β with hyd
  have h1 := hQ.one
  have hm := hQ.links
  have hm0 : (0 : ℝ) ≤ nO N := Nat.cast_nonneg _
  have h8 : 0 < 8 * Q := by linarith
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have g1 : ENNReal.ofReal (κ ^ nO N * ((√β ^ (3 * nO N))⁻¹ * ((8 * Q)⁻¹) ^ (3 * nO N))) ≤ Gf N β := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hκ0.le]
    unfold Gf gN
    exact mul_le_mul' (pow_le_pow_left' hκc _) (mul_le_mul_right (AN_ge hQ) _)
  refine le_trans ?_ (mul_le_mul_right g1 _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.log ((β ^ 3)⁻¹ * (κ ^ nO N * ((√β ^ (3 * nO N))⁻¹ * ((8 * Q)⁻¹) ^ (3 * nO N)))) =
      -(3 * y) + (-(nO N * l) + (-(3 * nO N * (y / 2)) + -(3 * nO N * Real.log (8 * Q)))) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_sqrt hβ.le, hl]
    push_cast; ring
  rw [← Real.le_log_iff_exp_le (by positivity), e1]
  have h2 : Real.log (8 * Q) ≤ 8 * Q := by have := Real.log_le_sub_one_of_pos h8; linarith
  have hmQ : (nO N : ℝ) ≤ Q := by linarith
  have hQy : Q ≤ Q ^ 2 * y := by nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg Q)]
  have hQ1 : 1 ≤ Q ^ 2 := one_le_pow₀ h1
  have a1 : 3 * y ≤ 3 * (Q ^ 2 * y) := by nlinarith
  have a2 : nO N * l ≤ l * (Q ^ 2 * y) := by nlinarith [mul_le_mul_of_nonneg_right (hmQ.trans hQy) hl0]
  have a3 : 3 * nO N * (y / 2) ≤ 3 / 2 * (Q ^ 2 * y) := by
    have : (nO N : ℝ) * y ≤ Q ^ 2 * y := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    linarith
  have a4 : 3 * nO N * Real.log (8 * Q) ≤ 24 * (Q ^ 2 * y) := by
    have b1 : (nO N : ℝ) * Real.log (8 * Q) ≤ Q * (8 * Q) :=
      mul_le_mul hmQ h2 (Real.log_nonneg (by linarith)) (by linarith)
    have b2 : Q ^ 2 ≤ Q ^ 2 * y := le_mul_of_one_le_right (sq_nonneg _) hy
    nlinarith
  have a5 : 0 ≤ Q ^ 2 * y := by positivity
  nlinarith

end YangMills.TrackWC
