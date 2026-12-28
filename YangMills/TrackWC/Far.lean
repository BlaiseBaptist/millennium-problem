import YangMills.TrackWC.Core

/-!
# Track WC, part 13: the region away from the trivial flat connection

`Zup_split`: `Zup` is at most `Ic` plus two remainders, one of order `β^(-3m/2-3)` (some `h μ` away from the
centre: the other three then must nearly commute with it) and one exponentially small.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Pairs of directions. -/
abbrev Pr := {q : Fin 4 × Fin 4 // q.1 < q.2}

/-- The action controls everything. -/
theorem En_ge : ∃ κ : ℝ, 0 < κ ∧ ∀ (h : Fin 4 → S2) (v : Off N → S2),
    κ * (∑ ℓ, ‖qt (v ℓ) - qt (rf 1 h ℓ.1)‖ ^ 2 + ∑ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2) ≤
      En (cfg 1 h v) := by
  have hK := KS_ge_one N
  have hK0 : 0 < KS N := by linarith
  set n : ℝ := ((nO N + Fintype.card Pr + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by positivity
  refine ⟨(n * (25 * KS N ^ 2))⁻¹, by positivity, fun h v => ?_⟩
  have hE := En_nonneg (cfg 1 h v)
  rw [inv_mul_le_iff₀ (by positivity)]
  have h1 : ∀ ℓ : Off N, ‖qt (v ℓ) - qt (rf 1 h ℓ.1)‖ ^ 2 ≤ 25 * KS N ^ 2 * En (cfg 1 h v) := fun ℓ => by
    have := pow_le_pow_left₀ (norm_nonneg _) (global_link h v ℓ.1) 2
    rw [cfg_off, mul_pow, Real.sq_sqrt hE] at this
    nlinarith [mul_nonneg (sq_nonneg (KS N)) hE]
  have h2 : ∀ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2 ≤ 25 * KS N ^ 2 * En (cfg 1 h v) := fun q => by
    have := pow_le_pow_left₀ (norm_nonneg _) (global_comm h v q.2) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hE] at this
    linarith
  have h3 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => h1 ℓ
  have h4 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h2 q
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3 h4
  have h5 : n = (nO N : ℝ) + (Fintype.card Pr : ℝ) + 1 := by rw [hn]; push_cast; ring
  have h6 : (0 : ℝ) ≤ 25 * KS N ^ 2 * En (cfg 1 h v) := by positivity
  rw [h5]
  have h7 : ((Fintype.card (Off N) : ℕ) : ℝ) = (nO N : ℝ) := rfl
  rw [h7] at h3
  nlinarith

theorem single_shift (b : ℝ) (g : S2) :
    ∫⁻ u, ex (-(b * ‖qt u - qt g‖ ^ 2)) ∂sig = ∫⁻ u, ex (-(b * ‖qt u - 1‖ ^ 2)) ∂sig := by
  rw [← lintegral_mul_left_eq_self (μ := sig) (fun u => ex (-(b * ‖qt u - 1‖ ^ 2))) g⁻¹]
  refine lintegral_congr fun u => ?_
  have e : qt (g⁻¹ * u) - 1 = qt g⁻¹ * (qt u - qt g) := by
    rw [mul_sub, ← qt_mul, ← qt_mul, inv_mul_cancel, qt_one]
  rw [e, norm_qt_mul]

/-- Gaussian factor of the free links, one `h`. -/
theorem G0_le {b β κ : ℝ} (hβ : 0 ≤ β) (hb : b = β * κ / 2)
    (hκ : ∀ (h : Fin 4 → S2) (v : Off N → S2),
      κ * (∑ ℓ, ‖qt (v ℓ) - qt (rf 1 h ℓ.1)‖ ^ 2 + ∑ q : Pr, ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2) ≤
        En (cfg 1 h v)) (h : Fin 4 → S2) :
    G0 N β h ≤ ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2) *
      (∫⁻ u, ex (-(b * ‖qt u - 1‖ ^ 2)) ∂sig) ^ nO N := by
  have hm : ∀ ℓ : Off N, Measurable fun u : S2 => ex (-(b * ‖qt u - qt (rf 1 h ℓ.1)‖ ^ 2)) := fun ℓ =>
    measurable_ex.comp ((((continuous_qt.sub continuous_const).norm.pow 2).measurable.const_mul b).neg)
  have h1 := lintegral_pi_prod (ι := Off N) sig hm
  simp only [single_shift, Finset.prod_const, Finset.card_univ] at h1
  rw [nO, ← h1, ← lintegral_const_mul' _ _ (ex_ne_top _)]
  refine lintegral_mono fun v => ?_
  dsimp only
  rw [← ex_sum, ← ex_add]
  refine ex_mono ?_
  have h2 := mul_le_mul_of_nonneg_left (hκ h v) (by linarith : 0 ≤ β / 2)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb]
  linarith

/-- Some `h μ` away from the centre. -/
def Fr (s : ℝ) : Set (Fin 4 → S2) := {h | ∃ μ, s ≤ nsq (c4 (h μ)).2}

theorem measurableSet_Fr (s : ℝ) : MeasurableSet (Fr s) := by
  have : Fr s = ⋃ μ, {h : Fin 4 → S2 | s ≤ nsq (c4 (h μ)).2} := by ext; simp [Fr]
  rw [this]
  exact MeasurableSet.iUnion fun μ => (isClosed_le continuous_const
    (continuous_nsq.comp (continuous_snd.comp (continuous_c4.comp (continuous_apply μ))))).measurableSet

/-- The order of the remainders. -/
def Pw (m : ℕ) (β : ℝ) : ℝ := (√β ^ (3 * m))⁻¹ * (β ^ 3)⁻¹

theorem far_part {s : ℝ} (hs : 0 < s) : ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∫⁻ h in Fr s, G0 N β h ∂(Measure.pi fun _ => sig) ≤ ENNReal.ofReal (C * Pw (nO N) β) := by
  obtain ⟨κ, hκ, h1⟩ := En_ge (N := N)
  obtain ⟨C1, hC1, h2⟩ := far_group
  obtain ⟨C2, hC2, h3⟩ := single_le
  refine ⟨C1 / ((κ / 2 * s) ^ 3) * (C2 ^ nO N * (√(κ / 2) ^ (3 * nO N))⁻¹), 2 / κ, by positivity, by positivity,
    fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  set b := β * κ / 2 with hb
  have hb1 : 1 ≤ b := by rw [div_le_iff₀ hκ] at hβ; rw [hb]; linarith
  have h4 := h3 b hb1
  rw [← lintegral_indicator (measurableSet_Fr s)]
  calc _ ≤ ∫⁻ h, (Fr s).indicator (fun h => ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2)) h *
        ENNReal.ofReal (C2 * (√b ^ 3)⁻¹) ^ nO N ∂(Measure.pi fun _ => sig) := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ Fr s
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
          exact (G0_le hβ0.le hb h1 h).trans (mul_le_mul_right (pow_le_pow_left' h4 _) _)
        · rw [Set.indicator_of_notMem hh]; exact zero_le
    _ = (∫⁻ h, (Fr s).indicator (fun h => ex (-∑ q : Pr, b * ‖cq (qt (h q.1.1)) (qt (h q.1.2))‖ ^ 2)) h
          ∂(Measure.pi fun _ => sig)) * ENNReal.ofReal (C2 * (√b ^ 3)⁻¹) ^ nO N :=
        lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (C1 / (b * s) ^ 3) * ENNReal.ofReal (C2 * (√b ^ 3)⁻¹) ^ nO N :=
        mul_le_mul_left (h2 b s (by linarith) hs) _
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : √b = √β * √(κ / 2) := by rw [← Real.sqrt_mul hβ0.le, hb]; congr 1; ring
        have hq : 0 < √β := Real.sqrt_pos.2 hβ0
        have hq2 : 0 < √(κ / 2) := Real.sqrt_pos.2 (by positivity)
        rw [Pw, e1, hb, mul_pow C2, inv_pow, ← pow_mul, mul_pow (√β)]
        field_simp

theorem not_mem_Bn {u : S2} (hu : u ∈ Up) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h : u ∉ Bn s) :
    s ^ 2 / 2 ≤ nsq (c4 u).2 := by
  have h1 : ¬ nsq (c4 u).2 < s ^ 2 * (c4 u).1 ^ 2 := fun h' => h ⟨hu, h'⟩
  have h2 := c4_norm u
  have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have h4 := nsq_nonneg (c4 u).2
  nlinarith [sq_nonneg (c4 u).1]

theorem exp_part {ρ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : 0 ≤ β) {h : Fin 4 → S2}
    (hh : h ∈ Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8)) :
    ∫⁻ v in (Set.univ.pi fun _ : Off N => Bn ρ)ᶜ, ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig) ≤
      ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) := by
  have hK := KS_ge_one N
  have hK0 : 0 < KS N := by linarith
  have hS : MeasurableSet (Set.univ.pi fun _ : Off N => Bn ρ)ᶜ :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Bn ρ).compl
  refine (setLIntegral_mono' (g := fun _ => ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β))) hS fun v hv => ?_).trans ?_
  · refine ex_mono (neg_le_neg ?_)
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hv
    obtain ⟨ℓ, hℓ⟩ := hv
    have h1 : ρ / 2 ≤ ‖qt (v ℓ) - 1‖ := by
      by_contra hc; exact hℓ (mem_Bn_of_dist hρ hρ1 (not_le.1 hc))
    have h2 : ‖qt (rf 1 h ℓ.1) - 1‖ ≤ ρ / 4 := by
      unfold rf; split_ifs
      · have := dist_of_mem_Bn (by linarith) (hh ℓ.1.dir trivial); linarith
      · rw [qt_one, sub_self, norm_zero]; linarith
    have h3 := global_link h v ℓ.1
    rw [cfg_off] at h3
    have h4 := norm_add_le (qt (v ℓ) - qt (rf 1 h ℓ.1)) (qt (rf 1 h ℓ.1) - 1)
    rw [sub_add_sub_cancel] at h4
    have h5 : ρ / 4 ≤ KS N * √(En (cfg 1 h v)) := by linarith
    have h6 := pow_le_pow_left₀ (by linarith) h5 2
    rw [mul_pow, Real.sq_sqrt (En_nonneg _)] at h6
    have h7 : ρ ^ 2 / (32 * KS N ^ 2) ≤ En (cfg 1 h v) / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ En (cfg 1 h v) / 2 * β := mul_le_mul_of_nonneg_right h7 hβ
      _ = _ := by ring
  · rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one

/-- **Splitting.** -/
theorem Zup_split {ρ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : 0 ≤ β) :
    Zup N β ≤ Ic N β (ρ / 8) ρ + (ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) +
      ∫⁻ h in Fr ((ρ / 8) ^ 2 / 2), G0 N β h ∂(Measure.pi fun _ => sig)) := by
  have hsub : (Set.univ.pi fun _ : Fin 4 => Up) ⊆
      (Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8)) ∪ Fr ((ρ / 8) ^ 2 / 2) := fun h hh => by
    by_cases hc : h ∈ Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8)
    · exact Or.inl hc
    · simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hc
      obtain ⟨μ, hμ⟩ := hc
      exact Or.inr ⟨μ, not_mem_Bn (hh μ trivial) (by linarith) (by linarith) hμ⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have hS : MeasurableSet (Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Bn _
  have hS2 : MeasurableSet (Set.univ.pi fun _ : Off N => Bn ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Bn ρ
  have h1 : ∀ h ∈ Set.univ.pi fun _ : Fin 4 => Bn (ρ / 8), G0 N β h ≤
      ∫⁻ v in Set.univ.pi fun _ : Off N => Bn ρ, ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig) +
        ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) := fun h hh => by
    rw [G0, ← lintegral_add_compl _ hS2]
    exact add_le_add le_rfl (exp_part hρ hρ1 hβ hh)
  refine (setLIntegral_mono' hS h1).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  exact add_le_add le_rfl (mul_le_of_le_one_right' prob_le_one)

theorem Ic_le_Zup (β s ρ : ℝ) : Ic N β s ρ ≤ Zup N β := by
  refine (setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Bn s) fun h _ =>
    setLIntegral_le_lintegral _ _).trans (lintegral_mono_set (Set.pi_mono fun _ _ _ hu => hu.1))

end YangMills.TrackWC
