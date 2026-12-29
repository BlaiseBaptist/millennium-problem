import YangMills.TrackHK.Main
import YangMills.TrackHE.Hk

/-!
# Track HE, part 4: the reduction of Track HK with another end time

Track HK's schedule stops at `t = 2.7`. Here the end is a parameter `T ≥ 1`, and `hk_end2` allows `T = 2`.

* `StepTo F T M δ L₀` (**OPEN** for the heat kernel): Track HK's step, asked for `t < T` only, with `remT M T t` the steps left before `T`.
* `FirstStepTo` (**OPEN**): Track HK's `FirstStep` with the same change.
* `su2ScalingSeed_of_heatStepTo`: the two with `T = 2`, `L₀ ≥ 4096` give T3.
* `heatStepTo_of_heatStep`: Track HK's `HeatStep` implies the new step on the same boxes.
* `seed_iff_firstStepTo`: given the new step, T3 is equivalent to the new first step for some `j`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackF YangMills.TrackME YangMills.TrackTD YangMills.TrackHK

namespace YangMills.TrackHE

/-- Steps left before time `T`. -/
def remT (M T t : ℝ) : ℕ := ⌈(Lam M t⁻¹ - Lam M T⁻¹) / Real.log 2⌉₊

variable {D : ℝ → ℕ → ℝ} {M δ T t c β : ℝ} {L₀ : ℕ}

theorem remT_sch (hM : 0 < M) (ht : 0 < t) : remT M T (sch M t) = remT M T t - 1 := by
  unfold remT sch
  rw [inv_inv, (next_spec hM (inv_pos.2 ht)).2, ← Nat.ceil_sub_one]
  congr 1
  field_simp [log2.ne']
  ring

theorem remT_pos (hM : 0 < M) (hT : 0 < T) (ht : 0 < t) (h : t < T) : 0 < remT M T t :=
  Nat.ceil_pos.2 (div_pos (sub_pos.2 (Lam_lt hM.le (inv_pos.2 hT) (inv_strictAnti₀ ht h))) log2)

theorem remT_zero (hM : 0 < M) (hT : 0 < T) (h : T ≤ t) : remT M T t = 0 := by
  have ht : 0 < t := hT.trans_le h
  have : Lam M t⁻¹ ≤ Lam M T⁻¹ := by
    rcases (inv_anti₀ hT h).eq_or_lt with h | h
    · rw [h]
    · exact (Lam_lt hM.le (inv_pos.2 ht) h).le
  exact Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) log2.le)

/-- A later end needs more steps. -/
theorem remT_mono {T' : ℝ} (hM : 0 < M) (hT : 0 < T) (h : T ≤ T') : remT M T t ≤ remT M T' t := by
  have : Lam M T'⁻¹ ≤ Lam M T⁻¹ := by
    rcases (inv_anti₀ hT h).eq_or_lt with h | h'
    · rw [h]
    · exact (Lam_lt hM.le (inv_pos.2 (hT.trans_le h)) h').le
  exact Nat.ceil_le_ceil (div_le_div_of_nonneg_right (by linarith) log2.le)

theorem remT_hk : remT M 2.7 t = rem M t := rfl

/-- The step for `t < T` only. -/
def StepTo (D : ℝ → ℕ → ℝ) (T M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ t, 0 < t → t < T → ∀ m, m + 1 ≤ remT M T t → D t (2 * (2 ^ m * L₀)) ≤ max (D (sch M t) (2 ^ m * L₀)) δ

/-- **OPEN.** The step inside the heat-kernel family, for times below `T`. -/
def HeatStepTo (T M δ : ℝ) (L₀ : ℕ) : Prop := StepTo F T M δ L₀

/-- **OPEN.** Wilson at `β` against the heat kernel at `1/(β + c)`, on the last box, after `j` free doublings. -/
def FirstStepTo (T c : ℝ) (j : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defect UGroup.su2 β (2 ^ j * (2 ^ remT M T (β + c)⁻¹ * L₀)) ≤
    max (F (β + c)⁻¹ (2 ^ remT M T (β + c)⁻¹ * L₀)) δ

/-- An earlier end asks for less. -/
theorem stepTo_mono {T' : ℝ} (hM : 0 < M) (hT : 0 < T) (h : T ≤ T') (H : StepTo D T' M δ L₀) : StepTo D T M δ L₀ :=
  fun t ht htT m hm => H t ht (htT.trans_le h) m (hm.trans (remT_mono hM hT h))

/-- **Track HK's step implies the new one**, with the same constants and boxes. -/
theorem heatStepTo_of_heatStep (hM : 0 < M) (H : HeatStep M δ L₀) : HeatStepTo 2 M δ L₀ :=
  stepTo_mono (T' := 2.7) hM (by norm_num) (by norm_num) H

theorem passesTo_of_step (hM : 0 < M) (hT : 0 < T) (hend : ∀ t, T ≤ t → D t L₀ ≤ δ) (h : StepTo D T M δ L₀) (t : ℝ)
    (ht : 0 < t) : D t (2 ^ remT M T t * L₀) ≤ δ := by
  have key : ∀ r t, 0 < t → remT M T t = r → D t (2 ^ r * L₀) ≤ δ := by
    intro r
    induction r with
    | zero =>
      intro t ht hr
      have : T ≤ t := by
        by_contra! hc
        exact absurd hr (remT_pos hM hT ht hc).ne'
      simpa using hend t this
    | succ r ih =>
      intro t ht hr
      rw [show 2 ^ (r + 1) * L₀ = 2 * (2 ^ r * L₀) by ring]
      by_cases hc : t < T
      · exact (h t ht hc r hr.ge).trans (max_le (ih _ (sch_pos hM ht) (by rw [remT_sch hM ht, hr]; rfl)) le_rfl)
      · rw [remT_zero hM hT (not_lt.1 hc)] at hr; omega
  exact key _ t ht rfl

theorem Lam_le {k k' : ℝ} (hM : 0 < M) (h' : 0 < k') (h : k' ≤ k) : Lam M k' ≤ Lam M k := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (Lam_lt hM.le h' h).le

/-- **The number of steps**: `2^rem` is at most a constant times the two-loop length. -/
theorem two_pow_remT_le (hM : 0 < M) (hT : 1 ≤ T) (hc : 0 ≤ c) (hβ : 1 ≤ β) :
    (2 : ℝ) ^ remT M T (β + c)⁻¹ ≤ 2 * (2 * c₀) ^ (51 / 121 : ℝ) * Real.exp (c₀ * c - Lam M T⁻¹) *
      twoLoopLength β := by
  have h0 : 0 < β := by linarith
  have hk : 0 < β + c := by linarith
  have hP : 0 ≤ (Lam M (β + c) - Lam M T⁻¹) / Real.log 2 := by
    refine div_nonneg (sub_nonneg.2 (Lam_le hM ?_ ?_)) log2.le
    · positivity
    · exact (inv_le_one_of_one_le₀ hT).trans (by linarith)
  have h2 : (2 : ℝ) ^ remT M T (β + c)⁻¹ ≤ 2 * Real.exp (Lam M (β + c) - Lam M T⁻¹) := by
    unfold remT
    rw [inv_inv, ← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hP).le).trans (le_of_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ log2.ne',
      mul_comm]
  have h3 : Lam M (β + c) ≤ Psi β + c₀ * c := by
    have a1 := Psi_diff_le h0.le (show β ≤ β + c by linarith)
    have a2 := mul_nonneg hM.le (neg_nonneg.2 (log_ratio_nonpos hk))
    unfold Lam; rw [add_sub_cancel_left] at a1; linarith
  have h4 := exp_Psi_le h0
  calc (2 : ℝ) ^ remT M T (β + c)⁻¹ ≤ 2 * Real.exp (Lam M (β + c) - Lam M T⁻¹) := h2
    _ ≤ 2 * Real.exp (Psi β + (c₀ * c - Lam M T⁻¹)) := by gcongr; linarith
    _ = 2 * (Real.exp (Psi β) * Real.exp (c₀ * c - Lam M T⁻¹)) := by rw [Real.exp_add]
    _ ≤ 2 * ((2 * c₀) ^ (51 / 121 : ℝ) * twoLoopLength β * Real.exp (c₀ * c - Lam M T⁻¹)) := by gcongr
    _ = _ := by ring

/-- **T3 from the two open statements with end time `T`**, if every heat kernel from `T` on passes at `L₀`. -/
theorem su2ScalingSeed_of_stepTo {j : ℕ} (hM : 0 < M) (hT : 1 ≤ T) (hc : 0 ≤ c) (hL₀ : 8 ≤ L₀) (hend : ∀ t, T ≤ t → F t L₀ ≤ δ)
    (hδ : δ ≤ 0.0385) (h : HeatStepTo T M δ L₀) (h1 : FirstStepTo T c j M δ L₀) : SU2ScalingSeed := by
  have hp := passesTo_of_step hM (by linarith) hend h
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hc0 := c₀_pos
  refine TrackTS.su2ScalingSeed_of_eventually (K := 2 ^ j * (2 * (2 * c₀) ^ (51 / 121 : ℝ) *
    Real.exp (c₀ * c - Lam M T⁻¹)) * L₀) (by positivity) ?_
  filter_upwards [h1, eventually_ge_atTop 1] with β hβ1 hβ
  have hk : 0 < (β + c)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨_, ?_, ?_, hβ1.trans (max_le ((hp _ hk).trans hδ) hδ)⟩
  · exact hL₀.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  · have := mul_le_mul_of_nonneg_left (two_pow_remT_le hM hT hc hβ) (show (0 : ℝ) ≤ 2 ^ j * L₀ by positivity)
    push_cast
    calc _ = 2 ^ j * L₀ * (2 : ℝ) ^ remT M T (β + c)⁻¹ := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- `2^rem` is at least a constant times the two-loop length. -/
theorem le_two_pow_remT (hM : 0 < M) (hc : 0 ≤ c) (hβ : 1 ≤ β) :
    Real.exp (-(M * Real.log 2) - Lam M T⁻¹) * twoLoopLength β ≤ (2 : ℝ) ^ remT M T (β + c)⁻¹ := by
  have h0 : 0 < β := by linarith
  have hk : 0 < β + c := by linarith
  have h1 := Nat.le_ceil ((Lam M (β + c) - Lam M T⁻¹) / Real.log 2)
  rw [div_le_iff₀ log2] at h1
  have h2 := log_twoLoop_le hβ
  have h3 : Psi β - M * Real.log 2 ≤ Lam M (β + c) := by
    have a1 := le_Psi_diff' h0.le (show β ≤ β + c by linarith)
    have a2 : -Real.log 2 ≤ Real.log ((β + c) / (1 + (β + c))) := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (by linarith)]; norm_num; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hM.le
    unfold Lam; linarith
  calc Real.exp (-(M * Real.log 2) - Lam M T⁻¹) * twoLoopLength β
      = Real.exp (-(M * Real.log 2) - Lam M T⁻¹ + Real.log (twoLoopLength β)) := by
        rw [Real.exp_add, Real.exp_log (twoLoopLength_pos h0)]
    _ ≤ Real.exp (remT M T (β + c)⁻¹ * Real.log 2) := by
        refine Real.exp_le_exp.2 ?_
        unfold remT; rw [inv_inv]; linarith
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- **T3 gives the first step**, for some number of free doublings. -/
theorem firstStepTo_of_seed (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 0 < L₀) (hδ0 : 0 < δ)
    (H : SU2ScalingSeed) : ∃ j, FirstStepTo T c j M δ L₀ := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
  obtain ⟨K, β₀, hK, hβ₀, H⟩ := H
  set a := Real.exp (-(M * Real.log 2) - Lam M T⁻¹) * L₀ with hadef
  have ha0 : 0 < a := by positivity
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (K * (1 + 100 * |Real.log (2 / δ)|) / a) (one_lt_two (α := ℝ))
  refine ⟨j, ?_⟩
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop 1] with β h1 hβ
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨L, hs, hLK⟩ := H β h1
  have hξ := twoLoopLength_pos (show 0 < β by linarith)
  have h2 := le_two_pow_remT (T := T) hM hc hβ
  set S := 2 ^ j * (2 ^ remT M T (β + c)⁻¹ * L₀) with hS
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by have := hs.1; omega : 0 < L)
  have h3 : (1 + 100 * |Real.log (2 / δ)|) * L ≤ (S : ℝ) := by
    rw [div_lt_iff₀ ha0] at hj
    calc _ ≤ (1 + 100 * |Real.log (2 / δ)|) * (K * twoLoopLength β) := by gcongr
      _ = K * (1 + 100 * |Real.log (2 / δ)|) * twoLoopLength β := by ring
      _ ≤ 2 ^ j * a * twoLoopLength β := by gcongr
      _ = 2 ^ j * (Real.exp (-(M * Real.log 2) - Lam M T⁻¹) * twoLoopLength β * L₀) := by rw [hadef]; ring
      _ ≤ 2 ^ j * (2 ^ remT M T (β + c)⁻¹ * L₀) := by gcongr
      _ = _ := by rw [hS]; push_cast; ring
  have hab := abs_nonneg (Real.log (2 / δ))
  have hLS : L ≤ S := by
    have : (L : ℝ) ≤ S := le_trans (by nlinarith) h3
    exact_mod_cast this
  refine (TrackA.defect_decay (by linarith) hs hLS).trans ?_
  have h4 : Real.log (2 / δ) ≤ (S : ℝ) / (100 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_abs_self (Real.log (2 / δ))) hLpos.le
    nlinarith
  have h5 := Real.exp_le_exp.2 (neg_le_neg h4)
  rw [Real.exp_neg (Real.log (2 / δ)), Real.exp_log (by positivity)] at h5
  calc _ ≤ 2 * (2 / δ)⁻¹ := by gcongr
    _ = δ := by field_simp

theorem F_end2 (hL₀ : 4096 ≤ L₀) (hδ : 1 / 1000 ≤ δ) : ∀ t, 2 ≤ t → F t L₀ ≤ δ := fun _ ht => (hk_end2 ht hL₀).trans hδ

/-- **T3 from the step inside the heat-kernel family at times `t < 2` and the first step.** Both are open. -/
theorem su2ScalingSeed_of_heatStepTo {j : ℕ} (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 4096 ≤ L₀) (hδ0 : 1 / 1000 ≤ δ)
    (hδ : δ ≤ 0.0385) (h : HeatStepTo 2 M δ L₀) (h1 : FirstStepTo 2 c j M δ L₀) : SU2ScalingSeed :=
  su2ScalingSeed_of_stepTo hM (by norm_num) hc (by omega) (F_end2 hL₀ hδ0) hδ h h1

/-- The same for every `δ > 0`, on boxes from some `L₁(δ)` on. -/
theorem exists_box_heatStepTo (hδ0 : 0 < δ) (hδ : δ ≤ 0.0385) : ∃ L₁ : ℕ, ∀ L₀, L₁ ≤ L₀ → ∀ M, 0 < M → ∀ c, 0 ≤ c → ∀ j,
    HeatStepTo 2 M δ L₀ → FirstStepTo 2 c j M δ L₀ → SU2ScalingSeed := by
  obtain ⟨L₁, h⟩ := hk_end2_small hδ0
  exact ⟨max L₁ 8, fun L₀ hL M hM c hc j h1 h2 => su2ScalingSeed_of_stepTo hM (by norm_num) hc ((le_max_right _ _).trans hL)
    (fun t ht => (le_abs_self _).trans (h t ht L₀ ((le_max_left _ _).trans hL))) hδ h1 h2⟩

/-- **Given the step for `t < 2`, T3 is equivalent to the first step.** -/
theorem seed_iff_firstStepTo (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 4096 ≤ L₀) (hδ0 : 1 / 1000 ≤ δ) (hδ : δ ≤ 0.0385)
    (h : HeatStepTo 2 M δ L₀) : SU2ScalingSeed ↔ ∃ j, FirstStepTo 2 c j M δ L₀ :=
  ⟨firstStepTo_of_seed hM hc (by omega) (by linarith), fun ⟨_, h1⟩ => su2ScalingSeed_of_heatStepTo hM hc hL₀ hδ0 hδ h h1⟩

end YangMills.TrackHE

#print axioms YangMills.TrackHE.su2ScalingSeed_of_heatStepTo
#print axioms YangMills.TrackHE.seed_iff_firstStepTo
#print axioms YangMills.TrackHE.exists_box_heatStepTo
#print axioms YangMills.TrackHE.heatStepTo_of_heatStep
