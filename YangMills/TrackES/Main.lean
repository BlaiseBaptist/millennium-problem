import YangMills.TrackES.Narrow
import YangMills.TrackTD.Main

/-!
# Track ES, part 3: the tuned flow may stop at width `1/50`

`stop G T k₀ M w β`: the first step at which the weight ITSELF (not its target) has width at most `w`.
`TunedStepAbove`: Track TD's step inequality for the steps before `stop` only, in boxes that start at `L₁`. **OPEN for SU(2).**

* `wide_of_lt_stop`: so it is asked only for weights of width above `w`.
* `su2ScalingSeed_of_tunedStepAbove`: with `w ≤ 1/50` and `L₁ ≥ 1024` it gives T3, nothing else assumed.
* `above_of_tunedStep`: Track TD's `TunedStep` implies it, with the same `k₀, M, δ`; `above_of_tunedStep_eight`: from `L₀ = 8`,
  for every `M ≥ 1/3`.
* `stepAt_of_narrow`: for a weight of width at most `1/50` the step inequality is a theorem, for `δ ≥ 10⁻⁷`, boxes `L ≥ 512`.
* `u1_not_tunedStepAbove`: it is false for U(1) if U(1) has no seed at arbitrarily large `β`.

Nothing here concerns the crossover or weak coupling.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackF
  YangMills.TrackME YangMills.TrackTD

namespace YangMills.TrackES

variable {d : ℕ}

/-- The first step at which the tuned weight has width at most `w`. -/
def stop (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M w β : ℝ) : ℕ :=
  sInf {n | Curv T (orbit G T k₀ M β n) w}

/-- **OPEN for SU(2).** The one-step inequality, only as long as the weight is wider than `w`, in boxes from `L₁` on. -/
def TunedStepAbove (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M δ w : ℝ) (L₁ : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, n + m + 1 ≤ stop G T k₀ M w β →
    StepAt G T δ (orbit G T k₀ M β n) (width k₀ M β (n + 1)) (2 ^ m * L₁)

/-- The step at which the TARGET width has fallen to `w`. -/
def stepsTo (k₀ : ℕ) (M w β : ℝ) : ℕ := k₀ + ⌈(Pot M β β - Pot M β w) / Real.log 2⌉₊

theorem steps_eq (k₀ : ℕ) (M : ℝ) (L₀ : ℕ) (β : ℝ) : steps k₀ M L₀ β = stepsTo k₀ M (endWidth L₀) β := rfl

variable {G : UGroup d} {T : MaxTorus G.carrier} {k₀ : ℕ} {M w β : ℝ}

/-- **Every step that is asked for starts from a weight of width above `w`.** -/
theorem wide_of_lt_stop {n : ℕ} (h : n < stop G T k₀ M w β) : ¬ Curv T (orbit G T k₀ M β n) w :=
  fun hc => Nat.notMem_of_lt_sInf h hc

theorem width_stepsTo (hM : 0 < M) (hβ : 0 < β) (hw : 0 < w) :
    width k₀ M β (stepsTo k₀ M w β) ≤ w := by
  refine le_of_Pot_le hM.le hβ.le hw ?_
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [(width_spec hM hβ _).2.2, level, stepsTo, Nat.add_sub_cancel_left]
  have := Nat.le_ceil ((Pot M β β - Pot M β w) / Real.log 2)
  rw [div_le_iff₀ hl] at this
  linarith

theorem stepsTo_mem (hM : 0 < M) (hβ : 0 < β) (hw : 0 < w) (hT : Curv T (wilsonW G β) β) :
    stepsTo k₀ M w β ∈ {n | Curv T (orbit G T k₀ M β n) w} :=
  (orbit_curv hM hβ hT _).mono (width_stepsTo hM hβ hw)

theorem stop_curv (hM : 0 < M) (hβ : 0 < β) (hw : 0 < w) (hT : Curv T (wilsonW G β) β) :
    Curv T (orbit G T k₀ M β (stop G T k₀ M w β)) w :=
  Nat.sInf_mem ⟨_, stepsTo_mem hM hβ hw hT⟩

theorem stop_le (hM : 0 < M) (hβ : 0 < β) (hw : 0 < w) (hT : Curv T (wilsonW G β) β) :
    stop G T k₀ M w β ≤ stepsTo k₀ M w β := Nat.sInf_le (stepsTo_mem hM hβ hw hT)

/-- `2 ^ stepsTo` is at most a constant times the two-loop length. (Track TD's `two_pow_steps_le` for any final width.) -/
theorem two_pow_stepsTo_le (hM : 0 < M) (hβ : 1 ≤ β) (hw : 0 < w) (hw1 : w < 1) :
    (2 : ℝ) ^ stepsTo k₀ M w β ≤ 2 ^ (k₀ + 1) * (2 * c₀) ^ (51 / 121 : ℝ) *
      Real.exp (3 * M - Psi w - M * Real.log (w / (1 + w))) * twoLoopLength β := by
  have h0 : 0 < β := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP : 0 ≤ (Pot M β β - Pot M β w) / Real.log 2 :=
    div_nonneg (sub_nonneg.2 (Pot_lt hM.le h0.le hw (hw1.trans_le hβ)).le) hl.le
  have h1 := (Nat.ceil_lt_add_one hP).le
  have h2 : (2 : ℝ) ^ ⌈(Pot M β β - Pot M β w) / Real.log 2⌉₊ ≤ 2 * Real.exp (Pot M β β - Pot M β w) := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (le_of_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ hl.ne', mul_comm]
  have h3 : Pot M β β - Pot M β w ≤ Psi β + (3 * M - Psi w - M * Real.log (w / (1 + w))) := by
    have a1 := (Slk_le_two h0 le_rfl).trans (add_le_add_left (log_ratio_nonpos h0) 2)
    have a2 := le_Slk h0.le hw
    have a3 := mul_le_mul_of_nonneg_left (sub_le_sub a1 a2) hM.le
    unfold Pot; linarith
  have h4 := exp_Psi_le h0
  have h5 := Real.exp_le_exp.2 h3
  rw [Real.exp_add] at h5
  set E := Real.exp (3 * M - Psi w - M * Real.log (w / (1 + w)))
  have hE : 0 < E := Real.exp_pos _
  calc (2 : ℝ) ^ stepsTo k₀ M w β = 2 ^ k₀ * 2 ^ ⌈(Pot M β β - Pot M β w) / Real.log 2⌉₊ := by
        unfold stepsTo; rw [pow_add]
    _ ≤ 2 ^ k₀ * (2 * ((2 * c₀) ^ (51 / 121 : ℝ) * twoLoopLength β * E)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left (h5.trans (by gcongr)) (by norm_num))
    _ = _ := by rw [pow_succ]; ring

/-- **A seed from the steps above width `w ≤ 1/50`**, for every group with a covering torus. -/
theorem scaling_of_tunedStepAbove (hT : ∀ β, 0 ≤ β → Curv T (wilsonW G β) β) {L₁ : ℕ} {δ : ℝ} (hM : 0 < M)
    (hw : 0 < w) (hw1 : w ≤ 1 / 50) (hL₁ : 1024 ≤ L₁) (hδ : δ ≤ 0.0385)
    (h : TunedStepAbove G T k₀ M δ w L₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β in atTop, ∃ L : ℕ, SeedAt G β L ∧ (L : ℝ) ≤ K * twoLoopLength β := by
  have hL : (0 : ℝ) < L₁ := by exact_mod_cast (by omega : 0 < L₁)
  have hc := c₀_pos
  refine ⟨32 * L₁ * (2 ^ (k₀ + 1) * (2 * c₀) ^ (51 / 121 : ℝ) *
      Real.exp (3 * M - Psi w - M * Real.log (w / (1 + w)))), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
  have h0 : 0 < β := by linarith
  set N := stop G T k₀ M w β
  have hcp := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) N
  have hend : defectW G (orbit G T k₀ M β N) L₁ ≤ 0.0385 :=
    (narrow_defect hcp.1 hcp.2 hw1 (stop_curv hM h0 hw (hT β h0.le)) hL₁).trans (by norm_num)
  have hd := defect_of_steps (f := orbit G T k₀ M β) rfl hend h1
  refine ⟨32 * (2 ^ N * L₁), seedAt_of_8 h0.le
    ((show 8 ≤ L₁ by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    (hd.trans (max_le le_rfl hδ)), ?_⟩
  have h2 : (2 : ℝ) ^ N ≤ 2 ^ stepsTo k₀ M w β :=
    pow_le_pow_right₀ (by norm_num) (stop_le hM h0 hw (hT β h0.le))
  have := mul_le_mul_of_nonneg_left (h2.trans (two_pow_stepsTo_le (k₀ := k₀) hM hβ hw (by linarith)))
    (show (0 : ℝ) ≤ 32 * L₁ by positivity)
  push_cast
  calc _ = 32 * L₁ * (2 : ℝ) ^ N := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **T3 from the step inequality for weights wider than `w`, `w ≤ 1/50`.** `TunedStepAbove` is open. -/
theorem su2ScalingSeed_of_tunedStepAbove {L₁ : ℕ} {δ : ℝ} (hM : 0 < M) (hw : 0 < w) (hw1 : w ≤ 1 / 50)
    (hL₁ : 1024 ≤ L₁) (hδ : δ ≤ 0.0385) (h : TunedStepAbove UGroup.su2 torusSU2 k₀ M δ w L₁) :
    SU2ScalingSeed := by
  obtain ⟨K, hK, H⟩ := scaling_of_tunedStepAbove (fun β hβ => curv_wilson_su2 hβ) hM hw hw1 hL₁ hδ h
  obtain ⟨b, hb⟩ := eventually_atTop.1 H
  exact ⟨K, max b 1, hK, by positivity, fun β hβ => hb β ((le_max_left _ _).trans hβ)⟩

/-! ## The new hypothesis is weaker -/

/-- Steps saved: `j` doublings of the box fit between the widths `w` and `s`. -/
theorem stepsTo_add_le {s : ℝ} {j : ℕ} (hM : 0 < M) (hwβ : w ≤ β) (hs : 0 < s) (hsw : s ≤ w)
    (hj : j * Real.log 2 ≤ M * (Real.log (w / (1 + w)) - Real.log (s / (1 + s)))) :
    stepsTo k₀ M w β + j ≤ stepsTo k₀ M s β := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 < w := hs.trans_le hsw
  have hβ : 0 < β := hw.trans_le hwβ
  have h1 : 0 ≤ Psi w - Psi s := by
    have := le_Psi_diff' hs.le hsw
    have h2 := sub_nonneg.2 hsw
    nlinarith
  have h2 : Real.log (w / (1 + w)) - Real.log (s / (1 + s)) ≤ Slk β w - Slk β s := by
    have a1 : 1 / Real.log (3 + w) ≤ 1 / Real.log (3 + s) :=
      one_div_le_one_div_of_le (by linarith [one_le_log hs.le]) (Real.log_le_log (by linarith) (by linarith))
    have a2 : Real.log (1 + s) / Real.log (3 + β) ≤ Real.log (1 + w) / Real.log (3 + β) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (by linarith [one_le_log hβ.le])
    have a3 : s / (1 + β) ≤ w / (1 + β) := div_le_div_of_nonneg_right hsw (by linarith)
    unfold Slk; linarith
  have h3 : (j : ℝ) * Real.log 2 ≤ Pot M β w - Pot M β s := by
    have := mul_le_mul_of_nonneg_left h2 hM.le
    unfold Pot; linarith
  unfold stepsTo
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ _
  have h0 : 0 ≤ (Pot M β β - Pot M β w) / Real.log 2 := by
    refine div_nonneg (sub_nonneg.2 ?_) hl.le
    rcases hwβ.eq_or_lt with h | h
    · rw [h]
    · exact (Pot_lt hM.le hβ.le hw h).le
  rw [← Nat.ceil_add_natCast h0]
  refine Nat.ceil_mono ?_
  rw [div_add' _ _ _ hl.ne']
  exact div_le_div_of_nonneg_right (by linarith) hl.le

/-- **`TunedStep` implies `TunedStepAbove`**, same constants, box `2 ^ j L₀`, if `j` doublings fit between the widths. -/
theorem above_of_tunedStep (hT : ∀ β, 0 ≤ β → Curv T (wilsonW G β) β) {L₀ j : ℕ} {δ : ℝ} (hM : 0 < M)
    (hsw : endWidth L₀ ≤ w)
    (hj : j * Real.log 2 ≤ M * (Real.log (w / (1 + w)) - Real.log (endWidth L₀ / (1 + endWidth L₀))))
    (h : TunedStep G T k₀ M δ L₀) : TunedStepAbove G T k₀ M δ w (2 ^ j * L₀) := by
  filter_upwards [h, eventually_ge_atTop (max 1 w)] with β h1 hβ n m hnm
  have h0 : 0 < β := by linarith [(le_max_left _ _).trans hβ]
  have hs := endWidth_pos L₀
  have h2 := stop_le (k₀ := k₀) (G := G) hM h0 (hs.trans_le hsw) (hT β h0.le)
  have h3 := stepsTo_add_le (k₀ := k₀) hM ((le_max_right _ _).trans hβ) hs hsw hj
  rw [← steps_eq] at h3
  have := h1 n (m + j) (by omega)
  rwa [pow_add, mul_assoc] at this

/-- **From Track TD's box 8**, for every slack `M ≥ 1/3`. -/
theorem above_of_tunedStep_eight {δ : ℝ} (hM : 1 / 3 ≤ M) (h : TunedStep UGroup.su2 torusSU2 k₀ M δ 8) :
    TunedStepAbove UGroup.su2 torusSU2 k₀ M δ (1 / 50) 1024 := by
  have hs := endWidth_pos 8
  have hpl : plaq 8 = 786432 := by
    unfold plaq nP; simp [Fin.prod_univ_four]; norm_num
  have hs1 : endWidth 8 ≤ 1 / (51 * 2 ^ 21) := by
    unfold endWidth
    rw [hpl, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_d2]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (21 : ℝ) * Real.log 2 ≤ Real.log (1 / 50 / (1 + 1 / 50)) - Real.log (endWidth 8 / (1 + endWidth 8)) := by
    have a : Real.log (endWidth 8 / (1 + endWidth 8)) ≤ Real.log (1 / (51 * 2 ^ 21)) :=
      Real.log_le_log (by positivity) ((div_le_self hs.le (by linarith)).trans hs1)
    have b : Real.log (1 / 50 / (1 + 1 / 50)) - Real.log (1 / (51 * 2 ^ 21)) = 21 * Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show ((1 : ℝ) / 50 / (1 + 1 / 50) / (1 / (51 * 2 ^ 21))) = 2 ^ 21 by norm_num, Real.log_pow]
      norm_num
    linarith
  have := above_of_tunedStep (j := 7) (w := 1 / 50) (fun β hβ => curv_wilson_su2 hβ) (by linarith)
    (hs1.trans (by norm_num)) (by
      have := mul_le_mul hM h1 (by positivity) (by linarith)
      push_cast; linarith) h
  simpa using this

/-! ## The strong-coupling end, and a control -/

/-- **The step inequality is a theorem for narrow weights**, whatever the next weight is. -/
theorem stepAt_of_narrow {g : G.carrier → ℝ} (hc : Continuous g) (hg : ∀ x, 0 < g x) (hT : Curv T g (1 / 50))
    {δ : ℝ} (hδ : 1 / 10 ^ 7 ≤ δ) (κ' : ℝ) {L : ℕ} (hL : 512 ≤ L) : StepAt G T δ g κ' L :=
  ((narrow_defect hc hg le_rfl hT (by omega)).trans hδ).trans (le_max_right _ _)

/-- **U(1).** Without a seed at arbitrarily large `β` (Coulomb phase; hypothesis here) the new inequality is false too. -/
theorem u1_not_tunedStepAbove (hC : ∃ᶠ β in atTop, ∀ L, ¬ SeedAt u1 β L) {L₁ : ℕ} {δ : ℝ} (hM : 0 < M)
    (hw : 0 < w) (hw1 : w ≤ 1 / 50) (hL₁ : 1024 ≤ L₁) (hδ : δ ≤ 0.0385) :
    ¬ TunedStepAbove u1 torusU1 k₀ M δ w L₁ := fun h => by
  obtain ⟨K, -, H⟩ := scaling_of_tunedStepAbove (fun β hβ => curv_wilson_u1 hβ) hM hw hw1 hL₁ hδ h
  obtain ⟨β, h1, L, h2, -⟩ := (hC.and_eventually H).exists
  exact h1 L h2

end YangMills.TrackES

#print axioms YangMills.TrackES.su2ScalingSeed_of_tunedStepAbove
#print axioms YangMills.TrackES.above_of_tunedStep_eight
#print axioms YangMills.TrackES.stepAt_of_narrow
#print axioms YangMills.TrackES.u1_not_tunedStepAbove
